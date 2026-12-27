import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1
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
private def s30938 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473693) (lf 57349) (lf 57349)) (node (lf 125906229502117) (lf 1135023662652096579) (lf 125906229502117) (lf 125906229502117)) (node (lf 94905178124558540946620442) (lf 1062934733338279944) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1827019) (lf 6494001589552452780046) (lf 1827019) (lf 1827019))) (node (node (lf 4899282953) (lf 3391821) (lf 4899282953) (lf 4899282953)) (node (lf 128105521160329) (lf 98966650126366) (lf 128105521160329) (lf 128105521160329)) (node (lf 106115490054320) (lf 114359611818016) (lf 106115490054320) (lf 106115490054320)) (node (lf 1990851) (lf 1062939679260966944) (lf 1990851) (lf 1990851))) (node (node (lf 5435924489) (lf 85767142006812) (lf 5435924489) (lf 5435924489)) (node (lf 105015240155303) (lf 105564659515436) (lf 105015240155303) (lf 105015240155303)) (node (lf 15638012041) (lf 6493884492663606050824) (lf 15638012041) (lf 15638012041)) (node (lf 59930564993069) (lf 7674728330355460833316) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 101165137297544) (lf 864786796906020910) (lf 101165137297544) (lf 101165137297544)) (node (lf 9002857885867424759972) (lf 12214452278) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5839167571) (lf 9003074032256896827400) (lf 5839167571) (lf 5839167571)) (node (lf 7986913385) (lf 9003056050843736145988) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 1597579) (lf 3211559) (lf 1597579) (lf 1597579)) (node (lf 127005875314855) (lf 7084306414808068325404) (lf 127005875314855) (lf 127005875314855)) (node (lf 4094074925) (lf 1044920335097200652) (lf 4094074925) (lf 4094074925)) (node (lf 8389369885) (lf 9002893891570336563214) (lf 8389369885) (lf 8389369885))) (node (node (lf 7453250302387237781643) (lf 3359067) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8633859947400709554314) (lf 10603839518) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 125907840344261) (lf 1062939682415673380) (lf 125907840344261) (lf 125907840344261)) (node (lf 15638241477) (lf 1098975073886666784) (lf 15638241477) (lf 15638241477))) (node (node (lf 12013723795) (lf 783715955963707422) (lf 12013723795) (lf 12013723795)) (node (lf 1450033) (lf 100067235512366) (lf 1450033) (lf 1450033)) (node (lf 100344237589254090412032012) (lf 828737101985218568) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1135037413930401964) (lf 7305739406784581795878) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 103914386137229) (lf 12080930868) (lf 103914386137229) (lf 103914386137229)) (node (lf 135802102669491) (lf 1135012667535769664) (lf 135802102669491) (lf 135802102669491)) (node (lf 16443416787) (lf 936825693675978764) (lf 16443416787) (lf 16443416787)) (lf 139104664527037))) (node (node (node (lf 11074084997) (lf 3391797) (lf 11074084997) (lf 11074084997)) (node (lf 31338833174537) (lf 864776895597117468) (lf 31338833174537) (lf 31338833174537)) (node (lf 9298023808193998979228) (lf 891797947900542990) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 6376054815) (lf 882786895388737556) (lf 6376054815) (lf 6376054815))) (node (node (lf 918828891447050372) (lf 3342697) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 130304007577771) (lf 6715425583125804515368) (lf 130304007577771) (lf 130304007577771)) (node (lf 8486466154191170060422) (lf 1071953478740197424) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7449927719) (lf 936857579513495584) (lf 7449927719) (lf 7449927719))) (node (node (lf 14295474325) (lf 10940039198) (lf 14295474325) (lf 14295474325)) (node (lf 105564995944616) (lf 117659421818926) (lf 105564995944616) (lf 105564995944616)) (node (lf 8707854109071898132676) (lf 6789149491433807593480) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16443662515) (lf 9002839867066505691184) (lf 16443662515) (lf 16443662515))) (node (node (lf 999886538786652302) (lf 1008913531800387648) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1515577) (lf 8265096220299510841420) (lf 1515577) (lf 1515577)) (node (lf 12618104422856248672278) (lf 9002947933666353479692) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 794689))) (node (node (node (lf 4764917767) (lf 3440961) (lf 4764917767) (lf 4764917767)) (node (lf 128104447402149) (lf 6346436652957855711262) (lf 128104447402149) (lf 128104447402149)) (node (lf 1564847) (lf 85222217744406) (lf 1564847) (lf 1564847)) (node (lf 876645) (lf 882787994900365334) (lf 876645) (lf 876645))) (node (node (lf 95667109314694) (lf 3473789) (lf 95667109314694) (lf 95667109314694)) (node (lf 8707709974640019669132) (lf 116559507521576) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 110514274869385) (lf 1044943975603830854) (lf 110514274869385) (lf 110514274869385)) (node (lf 13282128667113555558440) (lf 1108019656671526944) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 14429708439) (lf 878297596391964716) (lf 14429708439) (lf 14429708439)) (node (lf 64325255864341) (lf 1008905279020580916) (lf 64325255864341) (lf 64325255864341)) (node (lf 100949364644899552838074382) (lf 8781478916191355863048) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 139104664330421) (lf 8560181064089500958776) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 352291) (lf 1008918473160097859) (lf 352291) (lf 352291)) (node (lf 12953526455) (lf 85221681618958) (lf 12953526455) (lf 12953526455)) (node (lf 1843415) (lf 891790796242812942) (lf 1843415) (lf 1843415)) (lf 3391755)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408159) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8412526037914533249156) (lf 15033172035) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1548443) (lf 1107970729612066824) (lf 1548443) (lf 1548443)) (node (lf 1663131) (lf 6789194530728616263694) (lf 1663131) (lf 1663131))) (node (node (lf 11342520453) (lf 3408207) (lf 11342520453) (lf 11342520453)) (node (lf 8560118005452542083208) (lf 8264961087021922041886) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 680003) (lf 134148203479067) (lf 680003) (lf 680003)) (node (lf 7315726437) (lf 828753594659684384) (lf 7315726437) (lf 7315726437))) (node (node (lf 3288604681) (lf 963859940924637212) (lf 3288604681) (lf 3288604681)) (node (lf 131403519221903) (lf 8265060173910305767468) (lf 131403519221903) (lf 131403519221903)) (node (lf 5302214667) (lf 8707493781512778776584) (lf 5302214667) (lf 5302214667)) (node (lf 13429720636300764741676) (lf 8707800041680603316260) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 221203) (lf 1008913530592428078) (lf 221203) (lf 221203)) (node (lf 9002857885867424645268) (lf 9298167919530025418806) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16309215443) (lf 6493893502061884063756) (lf 16309215443) (lf 16309215443)) (node (lf 7986815033) (lf 9002947965552190685254) (lf 7986815033) (lf 7986815033)))) (node (node (node (lf 872488965) (lf 3326247) (lf 872488965) (lf 872488965)) (node (lf 8486322024707362447522) (lf 7527046286976412385308) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 8389107757) (lf 1098963530625744908) (lf 8389107757) (lf 8389107757)) (node (lf 15101304989) (lf 9076689875064563744782) (lf 15101304989) (lf 15101304989))) (node (node (lf 5167620109) (lf 3490139) (lf 5167620109) (lf 5167620109)) (node (lf 59926403964965) (lf 117658348077086) (lf 59926403964965) (lf 59926403964965)) (node (lf 7822338331541218279556) (lf 882796796832153638) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906676901) (lf 936849882931986464) (lf 15906676901) (lf 15906676901))) (node (node (lf 1220629) (lf 864777994370547742) (lf 1220629) (lf 1220629)) (node (lf 3288703017) (lf 9298023799943902789678) (lf 3288703017) (lf 3288703017)) (node (lf 130306155323595) (lf 1044909887320227848) (lf 130306155323595) (lf 130306155323595)) (node (lf 61030076637231) (lf 7674737338654227218470) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 990895282651873428) (lf 954863182198366262) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 135802102669479) (lf 117660629778496) (lf 135802102669479) (lf 135802102669479)) (node (lf 14832803989) (lf 1107962482066194444) (lf 14832803989) (lf 14832803989)) (lf 139104060407996))) (node (node (node (lf 13221601413) (lf 3424567) (lf 13221601413) (lf 13221601413)) (node (lf 26940786647049) (lf 9298023790048298139676) (lf 26940786647049) (lf 26940786647049)) (node (lf 4362592287) (lf 1071941932995690510) (lf 4362592287) (lf 4362592287)) (node (lf 15101321375) (lf 1098959680723746836) (lf 15101321375) (lf 15101321375))) (node (node (lf 1171471) (lf 3162479) (lf 1171471) (lf 1171471)) (node (lf 103915728511141) (lf 9297969753449839362088) (lf 103915728511141) (lf 103915728511141)) (node (lf 57729259987013) (lf 1044936279022436408) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040927463) (lf 1107994367903711264) (lf 16040927463) (lf 16040927463))) (node (node (lf 7822230220957683957892) (lf 774711505823563816) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12148170899) (lf 8264961099116549947444) (lf 12148170899) (lf 12148170899)) (node (lf 8707854109071898083468) (lf 6789194527430081380360) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2007157) (lf 7674737344151785357360) (lf 2007157) (lf 2007157))) (node (node (lf 2214846493) (lf 1135012670153392192) (lf 2214846493) (lf 2214846493)) (node (lf 35737953558569) (lf 138552156323916) (lf 35737953558569) (lf 35737953558569)) (node (lf 16577650899) (lf 9076861010750892507148) (lf 16577650899) (lf 16577650899)) (lf 3219847))) (node (node (node (lf 11208302727) (lf 3195205) (lf 11208302727) (lf 11208302727)) (node (lf 101716168335497) (lf 92369580261406) (lf 101716168335497) (lf 101716168335497)) (node (lf 35737953509409) (lf 1062934734277804054) (lf 35737953509409) (lf 35737953509409)) (node (lf 1892581) (lf 6493992586751244533782) (lf 1892581) (lf 1892581))) (node (node (lf 1006739465) (lf 756694358065217564) (lf 1006739465) (lf 1006739465)) (node (lf 61026184060967) (lf 9298167911833444024360) (lf 61026184060967) (lf 61026184060967)) (node (lf 15638012103) (lf 1044949473161969744) (lf 15638012103) (lf 15638012103)) (node (lf 1049465172316979368) (lf 8560036937906308562980) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 118209782210711) (lf 900814494413422636) (lf 118209782210711) (lf 118209782210711)) (node (lf 93091568025198314593337364) (lf 8265105214304626065460) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5436465229) (lf 8560172030501967134728) (lf 5436465229) (lf 5436465229)) (node (lf 1103514964915290292) (lf 8707800052675719594040) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1466531) (lf 1135019264605519939) (lf 1466531) (lf 1466531)) (node (lf 12416622761) (lf 698136016694919176) (lf 12416622761) (lf 12416622761)) (node (lf 1843401) (lf 1098956382188863502) (lf 1843401) (lf 1843401)) (lf 3457297)))) (node (node (node (node (lf 1335429) (lf 3244321) (lf 1335429) (lf 1335429)) (node (lf 56628540203047) (lf 16912769148) (lf 56628540203047) (lf 56628540203047)) (node (lf 1466539) (lf 85221546655756) (lf 1466539) (lf 1466539)) (node (lf 6510321741) (lf 8560081961807954444302) (lf 6510321741) (lf 6510321741))) (node (node (lf 1138699) (lf 3391829) (lf 1138699) (lf 1138699)) (node (lf 3154485291) (lf 8265006123018195828766) (lf 3154485291) (lf 3154485291)) (node (lf 1728707) (lf 135248185573408) (lf 1728707) (lf 1728707)) (node (lf 7852630117) (lf 1098969576328445984) (lf 7852630117) (lf 7852630117))) (node (node (lf 10035244966473235529736) (lf 10940022812) (lf 10035244966473235529736) (lf 10035244966473235529736)) (node (lf 105015105872015) (lf 116559775957036) (lf 105015105872015) (lf 105015105872015)) (node (lf 1679437) (lf 9002650693891923230728) (lf 1679437) (lf 1679437)) (node (lf 130307900154029) (lf 8707908128071660404772) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1269899) (lf 864790095440904244) (lf 1269899) (lf 1269899)) (node (lf 65424767508519) (lf 9298059838636526469184) (lf 65424767508519) (lf 65424767508519)) (node (lf 46734814781461) (lf 7231790286609372577804) (lf 46734814781461) (lf 46734814781461)) (node (lf 860217) (lf 8707908152260916215888) (lf 860217) (lf 860217)))) (node (node (node (lf 1409392645) (lf 3457325) (lf 1409392645) (lf 1409392645)) (node (lf 1384489) (lf 95667980976156) (lf 1384489) (lf 1384489)) (node (lf 12953559197) (lf 85221680873486) (lf 12953559197) (lf 12953559197)) (node (lf 16980353229) (lf 9002947934765865107470) (lf 16980353229) (lf 16980353229))) (node (node (lf 112710479093899) (lf 3473761) (lf 112710479093899) (lf 112710479093899)) (node (lf 59926672416781) (lf 6420241649148895789096) (lf 59926672416781) (lf 59926672416781)) (node (lf 1630279) (lf 1062940781927301158) (lf 1630279) (lf 1630279)) (node (lf 9003074085041038983332) (lf 1098979471933243424) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 10182836931262867980292) (lf 918821190502998046) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 97318524526761) (lf 8265060175009817395246) (lf 97318524526761) (lf 97318524526761)) (node (lf 121510062301381) (lf 6125057697579801018376) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040943791) (lf 9002947947960004640806) (lf 16040943791) (lf 16040943791))) (node (node (lf 18144022421519) (lf 1135007169977540662) (lf 18144022421519) (lf 18144022421519)) (node (lf 135801968418967) (lf 954873077803106376) (lf 135801968418967) (lf 135801968418967)) (node (lf 134704470204565) (lf 6789194529629104635916) (lf 134704470204565) (lf 134704470204565)) (lf 16510730462))) (node (node (node (lf 1105927) (lf 3359035) (lf 1105927) (lf 1105927)) (node (lf 57727112224777) (lf 112160655638556) (lf 57727112224777) (lf 57727112224777)) (node (lf 12953575607) (lf 882790749048438804) (lf 12953575607) (lf 12953575607)) (node (lf 1843297) (lf 7674584206371291693076) (lf 1843297) (lf 1843297))) (node (node (lf 3154370575) (lf 3482023) (lf 3154370575) (lf 3154370575)) (node (lf 130304007577741) (lf 8265006128515753967656) (lf 130304007577741) (lf 130304007577741)) (node (lf 57729259986953) (lf 936856485035114564) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577847527) (lf 1107999865461932064) (lf 16577847527) (lf 16577847527))) (node (node (lf 10256632915856606773254) (lf 864783498371137576) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 8929043885775664726162) (lf 8265006135112823734324) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 61028197556295) (lf 8560081958509419560968) (lf 61028197556295) (lf 61028197556295)) (node (lf 8389566549) (lf 9002947953457562779696) (lf 8389566549) (lf 8389566549))) (node (node (lf 6509830175) (lf 109964249645128) (lf 6509830175) (lf 6509830175)) (node (lf 4362543157) (lf 16912449614) (lf 4362543157) (lf 4362543157)) (node (lf 14430036119) (lf 7674512145478718750734) (lf 14430036119) (lf 14430036119)) (lf 3449251))) (node (node (node (lf 13355835527) (lf 3342661) (lf 13355835527) (lf 13355835527)) (node (lf 97318121808009) (lf 7895990176750040891422) (lf 97318121808009) (lf 97318121808009)) (node (lf 96716463925156082222497824) (lf 96767425511456) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 1876131) (lf 9076861016248450646038) (lf 1876131) (lf 1876131))) (node (node (lf 2214715401) (lf 878297595318222876) (lf 2214715401) (lf 2214715401)) (node (lf 91276186993368266130636814) (lf 95669054717996) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 128107132035269) (lf 1062977065811017832) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449976939) (lf 7231916400593078714404) (lf 7449976939) (lf 7449976939))) (node (node (lf 1237141) (lf 107213927071788) (lf 1237141) (lf 1237141)) (node (lf 134702322573461) (lf 7379562420672666271798) (lf 134702322573461) (lf 134702322573461)) (node (lf 6510223437) (lf 8560181037701221892104) (lf 6510223437) (lf 6510223437)) (node (lf 7986667575) (lf 7674737355146901635140) (lf 7986667575) (lf 7986667575))) (node (node (lf 55528894341157) (lf 1335374) (lf 55528894341157) (lf 55528894341157)) (node (lf 499739) (lf 738675560167014408) (lf 499739) (lf 499739)) (node (lf 1007711) (lf 6789140487533087719438) (lf 1007711) (lf 1007711)) (lf 3277077)))) (node (node (node (node (lf 1335431) (lf 3260709) (lf 1335431) (lf 1335431)) (node (lf 88859811120685952352403462) (lf 711654508266242076) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1548349) (lf 828747552983023628) (lf 1548349) (lf 1548349)) (node (lf 8389369941) (lf 7674674275065304383502) (lf 8389369941) (lf 8389369941))) (node (node (lf 11476770955) (lf 3408215) (lf 11476770955) (lf 11476770955)) (node (lf 11611234443) (lf 109961766567966) (lf 11611234443) (lf 11611234443)) (node (lf 97926681079912863791333380) (lf 882795697320525860) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852564517) (lf 891809487940616224) (lf 7852564517) (lf 7852564517))) (node (node (lf 82814444134824463330082835) (lf 1135014318951071772) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 7010555477762724118670) (lf 8264952088618760306734) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 44535388872717) (lf 8707538817509052563464) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104127393965) (lf 7674638259462424887334) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 85837127537679366701088780) (lf 954862087988478004) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 65424633159703) (lf 9298077853035035983936) (lf 65424633159703) (lf 65424633159703)) (node (lf 12544308438262509879316) (lf 792710503452639244) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2072701) (lf 9003074085033454960744) (lf 2072701) (lf 2072701)))) (node (node (node (lf 4630683653) (lf 3457327) (lf 4630683653) (lf 4630683653)) (node (lf 57727112241189) (lf 98966515908636) (lf 57727112241189) (lf 57727112241189)) (node (lf 16980091061) (lf 792718756098211854) (lf 16980091061) (lf 16980091061)) (node (lf 6510338135) (lf 738671705165398036) (lf 6510338135) (lf 6510338135))) (node (node (lf 112711552835717) (lf 3309923) (lf 112711552835717) (lf 112711552835717)) (node (lf 90673421184014633310388236) (lf 7379481348182792060968) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 98531217821732469624815622) (lf 891809493645049904) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047274567) (lf 1044942872669356064) (lf 7047274567) (lf 7047274567))) (node (node (lf 99516339626131) (lf 963857187447791646) (lf 99516339626131) (lf 99516339626131)) (node (lf 864788446912544936) (lf 11677581358) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 130306155323533) (lf 8560027915313891016712) (lf 130306155323533) (lf 130306155323533)) (node (lf 7986913395) (lf 7305739412282139934768) (lf 7986913395) (lf 7986913395))) (node (node (lf 86441664369572614550798350) (lf 107215269249088) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 9076653869361651925158) (lf 9298113886230101524552) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 52232641372183) (lf 7674674273965792755724) (lf 52232641372183) (lf 52232641372183)) (lf 135255903944894))) (node (node (node (lf 4764803079) (lf 3522875) (lf 4764803079) (lf 4764803079)) (node (lf 57728185999369) (lf 9298113862040845713436) (lf 57728185999369) (lf 57728185999369)) (node (lf 12819292335) (lf 1044920335634071572) (lf 12819292335) (lf 12819292335)) (node (lf 15101321425) (lf 9076861015148939018260) (lf 15101321425) (lf 15101321425))) (node (node (lf 96217938911371) (lf 3187075) (lf 96217938911371) (lf 96217938911371)) (node (lf 6936768500368374268044) (lf 9298059825442386935848) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 57729796874249) (lf 1071964473856475204) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577781927) (lf 1108013059601661984) (lf 16577781927) (lf 16577781927))) (node (node (lf 10671546515) (lf 11275624488) (lf 10671546515) (lf 10671546515)) (node (lf 29140480991253) (lf 109963242962996) (lf 29140480991253) (lf 29140480991253)) (node (lf 100948774286038799349235726) (lf 7305739390291907379208) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104664576213) (lf 7674728341350577111096) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 6510092321) (lf 112155421147203) (lf 6510092321) (lf 6510092321)) (node (lf 106115288719541) (lf 138552693194836) (lf 106115288719541) (lf 106115288719541)) (node (lf 9076798001593970114710) (lf 747675606019473422) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3178761))) (node (node (node (lf 7305658333200028598407) (lf 3260743) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 128104447385737) (lf 6715425577628246376478) (lf 128104447385737) (lf 128104447385737)) (node (lf 869299194305118384) (lf 107762541953056) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1892515) (lf 882795691481792544) (lf 1892515) (lf 1892515))) (node (node (lf 5436088335) (lf 900805692213452828) (lf 5436088335) (lf 5436088335)) (node (lf 91277957943850287122137102) (lf 98967589650476) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 128106595131529) (lf 1108015258624950299) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040943819) (lf 9002803831672416895012) (lf 16040943819) (lf 16040943819))) (node (node (lf 12416360585) (lf 13087637548) (lf 12416360585) (lf 12416360585)) (node (lf 134702591025301) (lf 900819986267308086) (lf 134702591025301) (lf 134702591025301)) (node (lf 14027423944) (lf 8707800026287440527368) (lf 14027423944) (lf 14027423944)) (node (lf 16577781943) (lf 8560226106682844512324) (lf 16577781943) (lf 16577781943))) (node (node (lf 99517413531813) (lf 963886874261880899) (lf 99517413531813) (lf 99517413531813)) (node (lf 1007679) (lf 882790748243132424) (lf 1007679) (lf 1007679)) (node (lf 1827037) (lf 8560027918612425900046) (lf 1827037) (lf 1827037)) (lf 3277079))))) (node (node (node (node (node (lf 155653) (lf 3490077) (lf 155653) (lf 155653)) (node (lf 6641602578041397330052) (lf 14362001475) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1564861) (lf 1071941932593037320) (lf 1564861) (lf 1564861)) (node (lf 1826971) (lf 6789149494732342476814) (lf 1826971) (lf 1826971))) (node (node (lf 9740205152082650513412) (lf 3440973) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 6789194545579406164104) (lf 9297969747952281223198) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 565315) (lf 127553751547936) (lf 565315) (lf 565315)) (node (lf 1990819) (lf 1098968476816801824) (lf 1990819) (lf 1990819))) (node (node (lf 3288604685) (lf 954852741669879836) (lf 3288604685) (lf 3288604685)) (node (lf 97318524477583) (lf 7527172396562072010796) (lf 97318524477583) (lf 97318524477583)) (node (lf 8560226109437932765320) (lf 6789032397843495747592) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 68726792233005) (lf 7674737337554715590692) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1269787) (lf 918841538044854318) (lf 1269787) (lf 1269787)) (node (lf 9002857885867424759956) (lf 116560447045686) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14430150867) (lf 9076861008551869251592) (lf 14430150867) (lf 14430150867)) (node (lf 7986913337) (lf 9076861041537218084932) (lf 7986913337) (lf 7986913337)))) (node (node (node (lf 1597587) (lf 3227943) (lf 1597587) (lf 1597587)) (node (lf 100617059360903) (lf 8264898035527627112476) (lf 100617059360903) (lf 100617059360903)) (node (lf 4094074909) (lf 1062934733606715404) (lf 4094074909) (lf 4094074909)) (node (lf 15101305045) (lf 7674737325460087685134) (lf 15101305045) (lf 15101305045))) (node (node (lf 1155085) (lf 3391835) (lf 1155085) (lf 1155085)) (node (lf 1417261) (lf 1134993975838097438) (lf 1417261) (lf 1417261)) (node (lf 112713432342661) (lf 1071946881670430756) (lf 112713432342661) (lf 112713432342661)) (node (lf 15638241445) (lf 1107982273275625504) (lf 15638241445) (lf 15638241445))) (node (node (lf 14161207443) (lf 810737553727979550) (lf 14161207443) (lf 14161207443)) (node (lf 3288719405) (lf 864786791201767470) (lf 3288719405) (lf 3288719405)) (node (lf 100344827939109294114947084) (lf 882780298318970888) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9298226494919463764140) (lf 7674674288259443916838) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 121506572181645) (lf 12080144436) (lf 121506572181645) (lf 121506572181645)) (node (lf 105015777091751) (lf 8265096213702441074752) (lf 105015777091751) (lf 105015777091751)) (node (lf 14295916693) (lf 1044912086343483404) (lf 14295916693) (lf 14295916693)) (lf 139104597410012))) (node (node (node (lf 13221568645) (lf 3424565) (lf 13221568645) (lf 13221568645)) (node (lf 57728185999399) (lf 7822284264148849655836) (lf 57728185999399) (lf 57728185999399)) (node (lf 1564735) (lf 936833944174329870) (lf 1564735) (lf 1564735)) (node (lf 6375989279) (lf 891794094777696276) (lf 6375989279) (lf 6375989279))) (node (node (lf 918828892453707914) (lf 3195245) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 95119232770189) (lf 7084360464600666636328) (lf 95119232770189) (lf 95119232770189)) (node (lf 1035945575395639430) (lf 1098975076504469552) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7986798663) (lf 1044943972181000224) (lf 7986798663) (lf 7986798663))) (node (node (lf 12147925125) (lf 10603749406) (lf 12147925125) (lf 12147925125)) (node (lf 1466419) (lf 123156980039726) (lf 1466419) (lf 1466419)) (node (lf 8117504253868195217548) (lf 8560036922513145774088) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16577880275) (lf 7305793455477668479024) (lf 16577880275) (lf 16577880275))) (node (node (lf 999903581552459926) (lf 12886237248) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 35737953558581) (lf 116561923440716) (lf 35737953558581) (lf 35737953558581)) (node (lf 12618104419007622332438) (lf 8707908114877520871436) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3162371))) (node (node (node (lf 4765048839) (lf 3473729) (lf 4765048839) (lf 4765048839)) (node (lf 101716705222823) (lf 6715371534432717832222) (lf 101716705222823) (lf 101716705222823)) (node (lf 1564831) (lf 792718756635082774) (lf 1564831) (lf 1564831)) (node (lf 827427) (lf 891795194289324054) (lf 827427) (lf 827427))) (node (node (lf 95668115988618) (lf 3383707) (lf 95668115988618) (lf 95668115988618)) (node (lf 8707709976289488437388) (lf 9298113868637915480104) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14027399367) (lf 1062958374113345606) (lf 14027399367) (lf 14027399367)) (node (lf 128108474212521) (lf 6494001601647080685604) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 12282159239) (lf 810742501865848876) (lf 12282159239) (lf 12282159239)) (node (lf 64324987297813) (lf 12080234548) (lf 64324987297813) (lf 64324987297813)) (node (lf 1712209) (lf 9002839845076273135624) (lf 1712209) (lf 1712209)) (node (lf 1135041812513980628) (lf 8781541992974418231352) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1351843) (lf 13691543628) (lf 1351843) (lf 1351843)) (node (lf 12416639145) (lf 96767426125872) (lf 12416639145) (lf 12416639145)) (node (lf 1761481) (lf 936826793187606542) (lf 1761481) (lf 1761481)) (lf 3457291)))) (node (node (node (node (lf 1106053) (lf 3440927) (lf 1106053) (lf 1106053)) (node (lf 8412526040113556504708) (lf 15033983072) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1564851) (lf 698136016963354636) (lf 1564851) (lf 1564851)) (node (lf 999920077649821850) (lf 7231916388498450808846) (lf 999920077649821850) (lf 999920077649821850))) (node (node (lf 13490004101) (lf 3457359) (lf 13490004101) (lf 13490004101)) (node (lf 8560118009301034123400) (lf 100066161770526) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1614019) (lf 134150821412896) (lf 1614019) (lf 1614019)) (node (lf 7852597349) (lf 891803990382395424) (lf 7852597349) (lf 7852597349))) (node (node (lf 5436088329) (lf 963856087936163868) (lf 5436088329) (lf 5436088329)) (node (lf 96218744414351) (lf 112161729380396) (lf 96218744414351) (lf 96218744414351)) (node (lf 15772262603) (lf 639585916024897544) (lf 15772262603) (lf 15772262603)) (node (lf 110016824868412175078228012) (lf 8781587017975575740452) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 1286299) (lf 11678277678) (lf 1286299) (lf 1286299)) (node (lf 1499191) (lf 138550679928886) (lf 1499191) (lf 1499191)) (node (lf 16309182611) (lf 7305550241306580729868) (lf 16309182611) (lf 16309182611)) (node (lf 958569) (lf 8707908146763358076998) (lf 958569) (lf 958569)))) (node (node (node (lf 1409359877) (lf 3375405) (lf 1409359877) (lf 1409359877)) (node (lf 8486285992611741450374) (lf 8264916049926136627228) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8389107741) (lf 1107970729880502284) (lf 8389107741) (lf 8389107741)) (node (lf 14832804045) (lf 8560226076996030562318) (lf 14832804045) (lf 14832804045))) (node (node (lf 5167751181) (lf 3318163) (lf 5167751181) (lf 5167751181)) (node (lf 33538393350181) (lf 123155906297886) (lf 33538393350181) (lf 33538393350181)) (node (lf 8412634141899923931268) (lf 891803996086911014) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443547845) (lf 1044936275599491104) (lf 16443547845) (lf 16443547845))) (node (node (lf 29139004465171) (lf 878307491057238046) (lf 29139004465171) (lf 29139004465171)) (node (lf 4362477613) (lf 900815588220796974) (lf 4362477613) (lf 4362477613)) (node (lf 114912724082829) (lf 1062924286098145288) (lf 114912724082829) (lf 114912724082829)) (node (lf 1648378493627318350) (lf 9002902911963730853926) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 990895282651873420) (lf 1008906378532118582) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 135802102669463) (lf 123158187999296) (lf 135802102669463) (lf 135802102669463)) (node (lf 16443416773) (lf 6493992581253686394892) (lf 16443416773) (lf 16443416773)) (lf 1139544861982818492))) (node (node (node (lf 11074183301) (lf 3473719) (lf 11074183301) (lf 11074183301)) (node (lf 57727649128485) (lf 900805692616146972) (lf 57727649128485) (lf 57727649128485)) (node (lf 4228309039) (lf 738675560972320788) (lf 4228309039) (lf 4228309039)) (node (lf 1827031) (lf 1107966880112705556) (lf 1827031) (lf 1827031))) (node (node (lf 2080497675) (lf 3244399) (lf 2080497675) (lf 2080497675)) (node (lf 97318390243469) (lf 7379517376979811090472) (lf 97318390243469) (lf 97318390243469)) (node (lf 40136939708425) (lf 1062950677531951160) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577798375) (lf 1044949469739221024) (lf 16577798375) (lf 16577798375))) (node (node (lf 1237015) (lf 783718705078321192) (lf 1237015) (lf 1237015)) (node (lf 16308936883) (lf 100067638165556) (lf 16308936883) (lf 16308936883)) (node (lf 61028331806791) (lf 7231916385199915925512) (lf 61028331806791) (lf 61028331806791)) (node (lf 8389566579) (lf 8560181059691454447664) (lf 8389566579) (lf 8389566579))) (node (node (lf 35736342749213) (lf 1135012667535679552) (lf 35736342749213) (lf 35736342749213)) (node (lf 4362543159) (lf 14227767374) (lf 4362543159) (lf 4362543159)) (node (lf 14430134423) (lf 666610812324053006) (lf 14430134423) (lf 14430134423)) (lf 3293443))) (node (node (node (lf 13355786375) (lf 3227973) (lf 13355786375) (lf 13355786375)) (node (lf 128105521160359) (lf 6420241643651337650206) (lf 128105521160359) (lf 128105521160359)) (node (lf 4362543153) (lf 90170355646496) (lf 4362543153) (lf 4362543153)) (node (lf 1925349) (lf 7674584207470803320854) (lf 1925349) (lf 1925349))) (node (node (lf 2214715405) (lf 774708756574732316) (lf 2214715405) (lf 2214715405)) (node (lf 61026184060943) (lf 138549740404776) (lf 61026184060943) (lf 61026184060943)) (node (lf 13490512009) (lf 1062963871671484496) (lf 13490512009) (lf 13490512009)) (node (lf 1049465172316979368) (lf 8707610890496253411364) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 7896026205551422750854) (lf 918828892922937388) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 101716973740197) (lf 117659824472116) (lf 101716973740197) (lf 101716973740197)) (node (lf 5436465225) (lf 8707745983091911983112) (lf 5436465225) (lf 5436465225)) (node (lf 9298262528114529304756) (lf 8781587028970692018232) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1351717) (lf 117653516173347) (lf 1351717) (lf 1351717)) (node (lf 12953526441) (lf 698139315229851656) (lf 12953526441) (lf 12953526441)) (node (lf 778333) (lf 1107963581577822222) (lf 778333) (lf 778333)) (lf 3358995)))) (node (node (node (node (lf 1597573) (lf 3178789) (lf 1597573) (lf 1597573)) (node (lf 88858040197222780681601030) (lf 16912449603) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1466523) (lf 738675560435449868) (lf 1466523) (lf 1466523)) (node (lf 8389402717) (lf 9002803819577788989454) (lf 8389402717) (lf 8389402717))) (node (node (lf 1006739467) (lf 3424597) (lf 1006739467) (lf 1006739467)) (node (lf 3020251147) (lf 105563719991326) (lf 3020251147) (lf 3020251147)) (node (lf 1613893) (lf 747687708499165220) (lf 1613893) (lf 1613893)) (node (lf 7315693637) (lf 1107976775717404704) (lf 7315693637) (lf 7315693637))) (node (node (lf 10035389090458612383756) (lf 10469531676) (lf 10035389090458612383756) (lf 10035389090458612383756)) (node (lf 131404458746023) (lf 117659287601196) (lf 131404458746023) (lf 131404458746023)) (node (lf 59928551710789) (lf 666607513789169672) (lf 59928551710789) (lf 59928551710789)) (node (lf 139104127590605) (lf 9076843009546522525732) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1286173) (lf 864790088998453300) (lf 1286173) (lf 1286173)) (node (lf 65424767508503) (lf 7822338327135587500096) (lf 65424767508503) (lf 65424767508503)) (node (lf 64327135043605) (lf 675616912067182604) (lf 64327135043605) (lf 64327135043605)) (node (lf 1024123) (lf 9003056057440805912656) (lf 1024123) (lf 1024123)))) (node (node (node (lf 2483134469) (lf 3506477) (lf 2483134469) (lf 2483134469)) (node (lf 26940786663461) (lf 7084360458003596869660) (lf 26940786663461) (lf 26940786663461)) (node (lf 16980123837) (lf 78073580224526) (lf 16980123837) (lf 16980123837)) (node (lf 14832738461) (lf 8707908115977032499214) (lf 14832738461) (lf 14832738461))) (node (node (lf 112711552835723) (lf 3514795) (lf 112711552835723) (lf 112711552835723)) (node (lf 59927477723173) (lf 7379472340983537303592) (lf 59927477723173) (lf 59927477723173)) (node (lf 47834058006599) (lf 1071947981182058534) (lf 47834058006599) (lf 47834058006599)) (node (lf 1892455) (lf 1107986671322202144) (lf 1892455) (lf 1892455))) (node (node (lf 10182981059645083369476) (lf 89620801503262) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 106114751783085) (lf 112161863598126) (lf 106114751783085) (lf 106114751783085)) (node (lf 130306155323589) (lf 6493992579054663139336) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040911023) (lf 8707908129171172032550) (lf 16040911023) (lf 16040911023))) (node (node (lf 86440483642843358226989070) (lf 918839888039215168) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 135802505322663) (lf 13422411848) (lf 135802505322663) (lf 135802505322663)) (node (lf 9003002017000365523092) (lf 7231916387398939181068) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16510730430))) (node (node (node (lf 1006706695) (lf 3391803) (lf 1006706695) (lf 1006706695)) (node (lf 31339370061833) (lf 10469621788) (lf 31339370061833) (lf 31339370061833)) (node (lf 12953575599) (lf 882786899080019988) (lf 12953575599) (lf 12953575599)) (node (lf 6510338081) (lf 8560027921910960783380) (lf 6510338081) (lf 6510338081))) (node (node (lf 5301854223) (lf 3539315) (lf 5301854223) (lf 5301854223)) (node (lf 103915460010125) (lf 105564391079976) (lf 103915460010125) (lf 103915460010125)) (node (lf 57729796874309) (lf 936856482887630916) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911047) (lf 1062977062656868384) (lf 16040911047) (lf 16040911047))) (node (node (lf 10256777031044682629126) (lf 900812295390167080) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1482805) (lf 105565196386356) (lf 1482805) (lf 1482805)) (node (lf 61029271330887) (lf 8707655911099364409352) (lf 61029271330887) (lf 61029271330887)) (node (lf 8389566517) (lf 9003074054247129382960) (lf 8389566517) (lf 8389566517))) (node (node (lf 53330676293663) (lf 963880277192015939) (lf 53330676293663) (lf 53330676293663)) (node (lf 3825639465) (lf 117661971955796) (lf 3825639465) (lf 3825639465)) (node (lf 16577650839) (lf 675618011578810382) (lf 16577650839) (lf 16577650839)) (lf 3482023))) (node (node (node (lf 11208417415) (lf 3162439) (lf 11208417415) (lf 11208417415)) (node (lf 128104984289445) (lf 8264925058224903012382) (lf 128104984289445) (lf 128104984289445)) (node (lf 106115691389105) (lf 96765278027808) (lf 106115691389105) (lf 106115691389105)) (node (lf 1925351) (lf 747687700647411744) (lf 1925351) (lf 1925351))) (node (node (lf 3288457225) (lf 810737553593761820) (lf 3288457225) (lf 3288457225)) (node (lf 91277957943850287122169894) (lf 7084360466799689891884) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 114912455598217) (lf 1071984265065775208) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040960235) (lf 7305703376888051138596) (lf 16040960235) (lf 16040960235))) (node (node (lf 12416376969) (lf 1008900880973979692) (lf 12416376969) (lf 12416376969)) (node (lf 103916265447589) (lf 864791189248278582) (lf 103916265447589) (lf 103916265447589)) (node (lf 6510223433) (lf 8707754990291166740488) (lf 6510223433) (lf 6510223433)) (node (lf 16577880279) (lf 8560181070686570725444) (lf 16577880279) (lf 16577880279))) (node (node (lf 88255274414894044227608610) (lf 639043) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1007677) (lf 747682759421771784) (lf 1007677) (lf 1007677)) (node (lf 680011) (lf 7231862345302922264590) (lf 680011) (lf 680011)) (lf 3293461)))) (node (node (node (node (lf 1597575) (lf 3309861) (lf 1597575) (lf 1597575)) (node (lf 100617059377319) (lf 8264852999531353325596) (lf 100617059377319) (lf 100617059377319)) (node (lf 4362575925) (lf 882790748511567884) (lf 4362575925) (lf 4362575925)) (node (lf 6241820701) (lf 9002839848374808018958) (lf 6241820701) (lf 6241820701))) (node (node (lf 13624254603) (lf 3424599) (lf 13624254603) (lf 13624254603)) (node (lf 15772000427) (lf 112160789856286) (lf 15772000427) (lf 15772000427)) (node (lf 97926681115941660810297348) (lf 891802896575283236) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6778560549) (lf 936845484885409824) (lf 6778560549) (lf 6778560549))) (node (node (lf 10134659219) (lf 756694358199435294) (lf 10134659219) (lf 10134659219)) (node (lf 8781505959783715651750) (lf 98967723868206) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 59928820162573) (lf 738665108095631368) (lf 59928820162573) (lf 59928820162573)) (node (lf 1135037413930598604) (lf 8560081975002093977638) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 85837127663781805736280084) (lf 954862082686738484) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 93696104730989123407855654) (lf 954868679756595264) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12544308434414017740820) (lf 828739301008474124) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8389566573) (lf 9076861061328427384936) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 4630814725) (lf 3506479) (lf 4630814725) (lf 4630814725)) (node (lf 31339370061863) (lf 9297969746852769595420) (lf 31339370061863) (lf 31339370061863)) (node (lf 12684992669) (lf 792711607997562894) (lf 12684992669) (lf 12684992669)) (node (lf 6510338127) (lf 747678904554356756) (lf 6510338127) (lf 6510338127))) (node (node (lf 112711552966797) (lf 3178857) (lf 112711552966797) (lf 112711552966797)) (node (lf 90673421238059478307602444) (lf 783718699374067752) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1035945575462789314) (lf 936845489918836784) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7047274535) (lf 1062957271447273504) (lf 7047274535) (lf 7047274535))) (node (node (lf 117108525670547) (lf 1008895937332641822) (lf 117108525670547) (lf 117108525670547)) (node (lf 97318457409704) (lf 8265096203806836424750) (lf 97318457409704) (lf 97318457409704)) (node (lf 121509793800333) (lf 8707601867903835865096) (lf 121509793800333) (lf 121509793800333)) (node (lf 111830139851395719213236274) (lf 7674674293757002055728) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 86441664369572064459407374) (lf 954868679756505152) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 9076653869361651925142) (lf 123158724870216) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 65426780905495) (lf 7674737324360576057356) (lf 65426780905495) (lf 65426780905495)) (lf 1024097))) (node (node (node (lf 2617368583) (lf 3350935) (lf 2617368583) (lf 2617368583)) (node (lf 97318121824421) (lf 117658213859356) (lf 97318121824421) (lf 97318121824421)) (node (lf 12819292319) (lf 1062934734143586324) (lf 12819292319) (lf 12819292319)) (node (lf 15101305041) (lf 738672804677025814) (lf 15101305041) (lf 15101305041))) (node (node (lf 96217938911367) (lf 3219847) (lf 96217938911367) (lf 96217938911367)) (node (lf 8707709976289488486564) (lf 8265060171711282511912) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912455614661) (lf 1098986069003108379) (lf 114912455614661) (lf 114912455614661)) (node (lf 15503777959) (lf 1099008059235991584) (lf 15503777959) (lf 15503777959))) (node (node (lf 12282159251) (lf 13087604776) (lf 12282159251) (lf 12282159251)) (node (lf 33538930286629) (lf 9298059832039456702516) (lf 33538930286629) (lf 33538930286629)) (node (lf 100949364581849158054887438) (lf 7674674271766769500168) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 139104664576181) (lf 8560172056890246201400) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10625756967207516225564) (lf 954875282128011340) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 101717107974313) (lf 123159664394326) (lf 101717107974313) (lf 101717107974313)) (node (lf 15101255893) (lf 792711602964267022) (lf 15101255893) (lf 15101255893)) (lf 3211529))) (node (node (node (lf 1122313) (lf 3293511) (lf 1122313) (lf 1122313)) (node (lf 101716705222793) (lf 7084360459103108497438) (lf 101716705222793) (lf 101716705222793)) (node (lf 106115624304824) (lf 107760394469408) (lf 106115624304824) (lf 106115624304824)) (node (lf 1990891) (lf 891802890870751264) (lf 1990891) (lf 1990891))) (node (node (lf 5436219407) (lf 918820090991370268) (lf 5436219407) (lf 5436219407)) (node (lf 97318524510375) (lf 9297969755648862617644) (lf 97318524510375) (lf 97318524510375)) (node (lf 15638077641) (lf 1108015261108060268) (lf 15638077641) (lf 15638077641)) (node (lf 16040943787) (lf 9076590807967389319204) (lf 16040943787) (lf 16040943787))) (node (node (lf 1220745) (lf 1135001675037114412) (lf 1220745) (lf 1220745)) (node (lf 134702859460773) (lf 109963377180726) (lf 134702859460773) (lf 134702859460773)) (node (lf 15034097868) (lf 9002947931467330224136) (lf 15034097868) (lf 15034097868)) (node (lf 16577650871) (lf 8707800059272789360708) (lf 16577650871) (lf 16577650871))) (node (node (lf 125905692598437) (lf 1008922871206674499) (lf 125905692598437) (lf 125905692598437)) (node (lf 417835) (lf 891797947497889800) (lf 417835) (lf 417835)) (node (lf 1810643) (lf 8781388847497343172622) (lf 1810643) (lf 1810643)) (lf 3375389))))) (node (node (node (node (node (lf 286725) (lf 3522845) (lf 286725) (lf 286725)) (node (lf 8412526040113757855906) (lf 1135024762163740739) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1548467) (lf 1098953083653939208) (lf 1548467) (lf 1548467)) (node (lf 1728715) (lf 7674593210272011567118) (lf 1728715) (lf 1728715))) (node (node (lf 11342520455) (lf 3457357) (lf 11342520455) (lf 11342520455)) (node (lf 8560118009301034123428) (lf 7084369466302363254814) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 581699) (lf 129752774836256) (lf 581699) (lf 581699)) (node (lf 8929278100447367282850) (lf 1107975676205760544) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 5436088333) (lf 954848888547205148) (lf 5436088333) (lf 5436088333)) (node (lf 131403519221927) (lf 109962706092076) (lf 131403519221927) (lf 131403519221927)) (node (lf 1663051) (lf 7305541231908302716936) (lf 1663051) (lf 1663051)) (node (lf 13429788191944845590604) (lf 8707755005684329529380) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 237595) (lf 95668451000366) (lf 237595) (lf 237595)) (node (lf 9002839869819446395028) (lf 117659958689846) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16309199059) (lf 639588115048153100) (lf 16309199059) (lf 16309199059)) (node (lf 974953) (lf 8560226107782356140102) (lf 974953) (lf 974953)))) (node (node (node (lf 7158066364012550996100) (lf 3260711) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 127005875364007) (lf 92369446043676) (lf 127005875364007) (lf 127005875364007)) (node (lf 8389107765) (lf 1071941932861472780) (lf 8389107765) (lf 8389107765)) (node (lf 15101305037) (lf 8560181040999756775438) (lf 15101305037) (lf 15101305037))) (node (node (lf 5167489035) (lf 3440987) (lf 5167489035) (lf 5167489035)) (node (lf 26941055131685) (lf 116558836432926) (lf 26941055131685) (lf 26941055131685)) (node (lf 117111747289221) (lf 792724804284579878) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443613413) (lf 882806686598234144) (lf 16443613413) (lf 16443613413))) (node (node (lf 14161436819) (lf 810734798842003486) (lf 14161436819) (lf 14161436819)) (node (lf 3288719401) (lf 8265006131814288850990) (lf 3288719401) (lf 3288719401)) (node (lf 100344827939107644646129676) (lf 891787497707929608) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1135037413527748780) (lf 8560118003799113007142) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 846763051944411276) (lf 1135006073083625524) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 135802505339063) (lf 116561118134336) (lf 135802505339063) (lf 135802505339063)) (node (lf 14832804037) (lf 1062926485121400844) (lf 14832804037) (lf 14832804037)) (lf 139104597409980))) (node (node (node (lf 10000375941) (lf 3522869) (lf 10000375941) (lf 10000375941)) (node (lf 57727112241161) (lf 8265006121918684200988) (lf 57727112241161) (lf 57727112241161)) (node (lf 4362592311) (lf 1044920335231418382) (lf 4362592311) (lf 4362592311)) (node (lf 15101321431) (lf 1044916484389994516) (lf 15101321431) (lf 15101321431))) (node (node (lf 7527046286980775231620) (lf 3244397) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 130303739125925) (lf 7379508369780556333096) (lf 130303739125925) (lf 130303739125925)) (node (lf 1646665) (lf 1107982275759226928) (lf 1646665) (lf 1646665)) (node (lf 7986798631) (lf 1062958370958917664) (lf 7986798631) (lf 7986798631))) (node (node (lf 14295670933) (lf 13087522846) (lf 14295670933) (lf 14295670933)) (node (lf 3691421747) (lf 9298167915131978907694) (lf 3691421747) (lf 3691421747)) (node (lf 8707854109071898132620) (lf 8707610875103090622472) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16577880243) (lf 7674728336952530599984) (lf 16577880243) (lf 16577880243))) (node (node (lf 999903581552459918) (lf 12885450816) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 31339772813353) (lf 117661435084876) (lf 31339772813353) (lf 31339772813353)) (node (lf 103367511432038389123694614) (lf 9003056020057410568204) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3187075))) (node (node (node (lf 9597689991) (lf 3547567) (lf 9597689991) (lf 9597689991)) (node (lf 97318121824393) (lf 756691604051656734) (lf 97318121824393) (lf 97318121824393)) (node (lf 1581121) (lf 936833944711200790) (lf 1581121) (lf 1581121)) (node (lf 843843) (lf 1044917583901622294) (lf 843843) (lf 843843))) (node (node (lf 95668115988614) (lf 734173611149213724) (lf 95668115988614) (lf 95668115988614)) (node (lf 1433647) (lf 117659019165736) (lf 1433647) (lf 1433647)) (node (lf 128107132035271) (lf 1071965573368102982) (lf 128107132035271) (lf 128107132035271)) (node (lf 128108541542600) (lf 6789149506826970382372) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 14429905047) (lf 810742495423397932) (lf 14429905047) (lf 14429905047)) (node (lf 93089501971846011145191444) (lf 1135006070466002996) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 44535523156041) (lf 7305793433487435923464) (lf 44535523156041) (lf 44535523156041)) (node (lf 1135041812513980596) (lf 9002902921859335503928) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1368227) (lf 13690830915) (lf 1368227) (lf 1368227)) (node (lf 106115288703145) (lf 129752774959212) (lf 106115288703145) (lf 106115288703145)) (node (lf 1843413) (lf 1044913185855111182) (lf 1843413) (lf 1843413)) (lf 3375377)))) (node (node (node (node (lf 1138821) (lf 3473695) (lf 1138821) (lf 1138821)) (node (lf 1368103) (lf 1135030262339436640) (lf 1368103) (lf 1368103)) (node (lf 1564843) (lf 698139315498287116) (lf 1564843) (lf 1564843)) (node (lf 1810525) (lf 7305703364793423233038) (lf 1810525) (lf 1810525))) (node (node (lf 13490266249) (lf 3244369) (lf 13490266249) (lf 13490266249)) (node (lf 8560118009301034107016) (lf 864777995108745246) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1630403) (lf 135247849324571) (lf 1630403) (lf 1630403)) (node (lf 7047258181) (lf 936839987327189024) (lf 7047258181) (lf 7047258181))) (node (node (lf 5436219401) (lf 1008895937198424092) (lf 5436219401) (lf 5436219401)) (node (lf 131403384971431) (lf 9298077842039919706156) (lf 131403384971431) (lf 131403384971431)) (node (lf 13758980235) (lf 6493893499862860808200) (lf 13758980235) (lf 13758980235)) (node (lf 139104127639757) (lf 9002947946860493013028) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1302683) (lf 1135002771931029550) (lf 1302683) (lf 1302683)) (node (lf 34638441930791) (lf 7896107289032050409536) (lf 34638441930791) (lf 34638441930791)) (node (lf 8929188018558074372242) (lf 7674485122781442850828) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 958521) (lf 9003056051943247773766) (lf 958521) (lf 958521)))) (node (node (node (lf 2483101701) (lf 3391789) (lf 2483101701) (lf 2483101701)) (node (lf 8486322021408760414342) (lf 94568469331996) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12953559221) (lf 698139315632504846) (lf 12953559221) (lf 12953559221)) (node (lf 16980353237) (lf 8707800029585975410702) (lf 16980353237) (lf 16980353237))) (node (node (lf 42334217805837) (lf 3375457) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941055082509) (lf 9298167906335885885470) (lf 26941055082509) (lf 26941055082509)) (node (lf 8412670170696942895236) (lf 936839992360697894) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443547813) (lf 1062950674377408544) (lf 16443547813) (lf 16443547813))) (node (node (lf 29139004465157) (lf 900827138461597726) (lf 29139004465157) (lf 29139004465157)) (node (lf 4362477609) (lf 109962840309806) (lf 4362477609) (lf 4362477609)) (node (lf 112713566560397) (lf 1098953083653980168) (lf 112713566560397) (lf 112713566560397)) (node (lf 1648378493627318318) (lf 8560226090190170095654) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 8117414155484147122316) (lf 12215148598) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 100617327796375) (lf 9298167925027583557696) (lf 100617327796375) (lf 100617327796375)) (node (lf 14295802005) (lf 7305649320498383061004) (lf 14295802005) (lf 14295802005)) (lf 16577847519))) (node (node (node (lf 13221666949) (lf 3506487) (lf 13221666949) (lf 13221666949)) (node (lf 31338833158153) (lf 109961632350236) (lf 31338833158153) (lf 31338833158153)) (node (lf 4228309023) (lf 747682760227078164) (lf 4228309023) (lf 4228309023)) (node (lf 14967038111) (lf 6125057704176870785044) (lf 14967038111) (lf 14967038111))) (node (node (lf 3154239499) (lf 3285391) (lf 3154239499) (lf 3154239499)) (node (lf 130304007577765) (lf 819747496393097256) (lf 130304007577765) (lf 130304007577765)) (node (lf 57729796874311) (lf 891820488761327684) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638257863) (lf 1062963868517138464) (lf 15638257863) (lf 15638257863))) (node (node (lf 47832446984211) (lf 878297596123529256) (lf 47832446984211) (lf 47832446984211)) (node (lf 12282388627) (lf 864790089736650804) (lf 12282388627) (lf 12282388627)) (node (lf 44535523106831) (lf 7305703361494888349704) (lf 44535523106831) (lf 44535523106831)) (node (lf 68727329415253) (lf 8707755012281399296048) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 53328528793629) (lf 109962102161480) (lf 53328528793629) (lf 53328528793629)) (node (lf 3825655849) (lf 14362001486) (lf 3825655849) (lf 3825655849)) (node (lf 14967038151) (lf 6051198666989325418510) (lf 14967038151) (lf 14967038151)) (lf 3318163))) (node (node (node (lf 10134610055) (lf 3260741) (lf 10134610055) (lf 10134610055)) (node (lf 128104447402121) (lf 94568603549726) (lf 128104447402121) (lf 128104447402121)) (node (lf 4362543137) (lf 91269867290656) (lf 4362543137) (lf 4362543137)) (node (lf 1990885) (lf 8560027923010472411158) (lf 1990885) (lf 1990885))) (node (node (lf 3288457229) (lf 878296495806578716) (lf 3288457229) (lf 3288457229)) (node (lf 34637770711055) (lf 7527055302971760164908) (lf 34637770711055) (lf 34637770711055)) (node (lf 128106595147913) (lf 1071971070926241872) (lf 128106595147913) (lf 128106595147913)) (node (lf 128108541313192) (lf 9002758795676143108132) (lf 128108541313192) (lf 128108541313192))) (node (node (lf 10134659209) (lf 918841537910636588) (lf 10134659209) (lf 10134659209)) (node (lf 99517816152213) (lf 123157382692916) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510223439) (lf 9002893888271801679880) (lf 6510223439) (lf 6510223439)) (node (lf 1135041811574325428) (lf 9003074058645175894072) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 29140078370853) (lf 117653516173379) (lf 29140078370853) (lf 29140078370853)) (node (lf 864792845495992488) (lf 698140414741495816) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 761939) (lf 6125057700878335901710) (lf 761939) (lf 761939)) (lf 3195157)))) (node (node (node (node (lf 1138823) (lf 3195173) (lf 1138823) (lf 1138823)) (node (lf 88859811084653856798556166) (lf 16913031292) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1400987) (lf 747682759690207244) (lf 1400987) (lf 1400987)) (node (lf 6510321693) (lf 9076590795872761413646) (lf 6510321693) (lf 6510321693))) (node (node (lf 80396297311661228071944203) (lf 3539285) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 3154468875) (lf 9298023791147809767454) (lf 3154468875) (lf 3154468875)) (node (lf 46734412161093) (lf 792723704772952100) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315693605) (lf 828759092217905184) (lf 7315693605) (lf 7315693605))) (node (node (lf 1204243) (lf 13087506460) (lf 1204243) (lf 1204243)) (node (lf 131403384938639) (lf 123156845821996) (lf 131403384938639) (lf 131403384938639)) (node (lf 42336231399437) (lf 6051198663690790535176) (lf 42336231399437) (lf 42336231399437)) (node (lf 139104127590573) (lf 9076861023945032040484) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 18143888187405) (lf 918833290969448500) (lf 18143888187405) (lf 18143888187405)) (node (lf 30239992635415) (lf 8265060184905422045248) (lf 30239992635415) (lf 30239992635415)) (node (lf 12544308438262509879364) (lf 738667307118886924) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1007731) (lf 9003074071839315427408) (lf 1007731) (lf 1007731)))) (node (node (node (lf 4630618117) (lf 3359023) (lf 4630618117) (lf 4630618117)) (node (lf 31338833174565) (lf 7822230220953321111580) (lf 31338833174565) (lf 31338833174565)) (node (lf 12685058221) (lf 738675560569667598) (lf 12685058221) (lf 12685058221)) (node (lf 16980353181) (lf 9003056021156922195982) (lf 16980353181) (lf 16980353181))) (node (node (lf 95118293049477) (lf 3162467) (lf 95118293049477) (lf 95118293049477)) (node (lf 59926403915789) (lf 7527046293573482151976) (lf 59926403915789) (lf 59926403915789)) (node (lf 47833655336967) (lf 828759098861748272) (lf 47833655336967) (lf 47833655336967)) (node (lf 7449944167) (lf 891820483057057824) (lf 7449944167) (lf 7449944167))) (node (node (lf 10537312403) (lf 86866653634590) (lf 10537312403) (lf 10537312403)) (node (lf 106114751783081) (lf 963865983540903982) (lf 106114751783081) (lf 106114751783081)) (node (lf 114912724033677) (lf 6789140484234552836104) (lf 114912724033677) (lf 114912724033677)) (node (lf 131407344877742) (lf 9076861025044543668262) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 86441664234464075638292494) (lf 918839882200670272) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 135801968320663) (lf 8265096218100487585864) (lf 135801968320663) (lf 135801968320663)) (node (lf 1761367) (lf 7305703363693911605260) (lf 1761367) (lf 1761367)) (lf 16510599358))) (node (node (node (lf 1543577607) (lf 3473723) (lf 1543577607) (lf 1543577607)) (node (lf 57728186064937) (lf 8265096193911231774748) (lf 57728186064937) (lf 57728186064937)) (node (lf 12953575583) (lf 891797948303196180) (lf 12953575583) (lf 12953575583)) (node (lf 6510223393) (lf 7674638249566820237332) (lf 6510223393) (lf 6510223393))) (node (node (lf 5301985295) (lf 3252619) (lf 5301985295) (lf 5301985295)) (node (lf 130304812884133) (lf 900812289685913640) (lf 130304812884133) (lf 130304812884133)) (node (lf 44535120437257) (lf 1044942876092203076) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911015) (lf 1071984262045827104) (lf 16040911015) (lf 16040911015))) (node (node (lf 10256777044238822162438) (lf 900812289283219496) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 31339638579237) (lf 9298023803242437673012) (lf 31339638579237) (lf 31339638579237)) (node (lf 61028197523471) (lf 9002803816279254106120) (lf 61028197523471) (lf 61028197523471)) (node (lf 7852433461) (lf 9076861030542101807152) (lf 7852433461) (lf 7852433461))) (node (node (lf 4362346525) (lf 13422362691) (lf 4362346525) (lf 4362346525)) (node (lf 4362543145) (lf 123159530176596) (lf 4362543145) (lf 4362543145)) (node (lf 135804116164759) (lf 6051207674188580175886) (lf 135804116164759) (lf 135804116164759)) (lf 3514795))) (node (node (node (lf 13355901063) (lf 3211591) (lf 13355901063) (lf 13355901063)) (node (lf 101716168319113) (lf 95668115193886) (lf 101716168319113) (lf 101716168319113)) (node (lf 106115557171377) (lf 101165472088096) (lf 106115557171377) (lf 106115557171377)) (node (lf 1990887) (lf 792723697592205344) (lf 1990887) (lf 1990887))) (node (node (lf 5435940873) (lf 864780749122306076) (lf 5435940873) (lf 5435940873)) (node (lf 91277957880799342247591950) (lf 7527082324569524437036) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 15638012101) (lf 1071986464089030764) (lf 15638012101) (lf 15638012101)) (node (lf 15906726091) (lf 7674638258362913259556) (lf 15906726091) (lf 15906726091))) (node (node (lf 1237129) (lf 11544059948) (lf 1237129) (lf 1237129)) (node (lf 101716973625493) (lf 8265006136212335362102) (lf 101716973625493) (lf 101716973625493)) (node (lf 12396644407632502292552) (lf 9002902895471056437256) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 16577880247) (lf 8707755023276515573828) (lf 16577880247) (lf 16577880247))) (node (node (lf 88255274378863047984037892) (lf 1597518) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 516147) (lf 792718755695558664) (lf 516147) (lf 516147)) (node (lf 1007699) (lf 7305649321597894688782) (lf 1007699) (lf 1007699)) (lf 3162391)))) (node (node (node (node (lf 1204363) (lf 3326245) (lf 1204363) (lf 1204363)) (node (lf 96218610196615) (lf 86871887822876) (lf 96218610196615) (lf 96218610196615)) (node (lf 4362575917) (lf 891797947766325260) (lf 4362575917) (lf 4362575917)) (node (lf 8389369933) (lf 7305793436785970806798) (lf 8389369933) (lf 8389369933))) (node (node (lf 11476787339) (lf 3473751) (lf 11476787339) (lf 11476787339)) (node (lf 11745452171) (lf 963857187447881758) (lf 11745452171) (lf 11745452171)) (node (lf 97926681115943859833552900) (lf 936838892849070116) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906709733) (lf 1044931877552914464) (lf 15906709733) (lf 15906709733))) (node (node (lf 12013707411) (lf 774708756708950046) (lf 12013707411) (lf 12013707411)) (node (lf 8781505959783715651726) (lf 7379517380278345973806) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 59928551661581) (lf 747672307484590088) (lf 59928551661581) (lf 59928551661581)) (node (lf 1135037413930598572) (lf 9002803832771928522790) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 85837127663781805736280076) (lf 963869282075697204) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 93696104730989123407855638) (lf 1008911876090347584) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12544308438262509764628) (lf 882782497342226444) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 114852565098911132447113276) (lf 9076870070726705397868) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 9463472261) (lf 3178801) (lf 9463472261) (lf 9463472261)) (node (lf 26940786663433) (lf 8264961085922410414108) (lf 26940786663433) (lf 26940786663433)) (node (lf 16980091053) (lf 828747553117241358) (lf 16980091053) (lf 16980091053)) (node (lf 6510338079) (lf 792714901499150356) (lf 6510338079) (lf 6510338079))) (node (node (lf 774704907278172292) (lf 3211625) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 97318390292645) (lf 8264925063722461151272) (lf 97318390292645) (lf 97318390292645)) (node (lf 963880284776317062) (lf 1044931880975925296) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7986864231) (lf 1098986069003108384) (lf 7986864231) (lf 7986864231))) (node (node (lf 10537312389) (lf 1008893184392585246) (lf 10537312389) (lf 10537312389)) (node (lf 105564995961004) (lf 116559910174766) (lf 105564995961004) (lf 105564995961004)) (node (lf 130305886822541) (lf 9002749773083725561864) (lf 130305886822541) (lf 130305886822541)) (node (lf 16577896691) (lf 8560118009296671146032) (lf 16577896691) (lf 16577896691))) (node (node (lf 105014031999119) (lf 1008911880586788928) (lf 105014031999119) (lf 105014031999119)) (node (lf 9076626847213796245654) (lf 138551887888456) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12618104422856248672326) (lf 8707754992490189996044) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 1024065))) (node (node (node (lf 4764852231) (lf 3375425) (lf 4764852231) (lf 4764852231)) (node (lf 101716168335525) (lf 123155772080156) (lf 101716168335525) (lf 101716168335525)) (node (lf 1564855) (lf 1071941933398343700) (lf 1564855) (lf 1564855)) (node (lf 123709958095056) (lf 747680004065984534) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 783713206178758790) (lf 3416479) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 8707655931444491223180) (lf 963862685006020648) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 13490512069) (lf 1098986071620747332) (lf 13490512069) (lf 13490512069)) (node (lf 1908841) (lf 1108015258624950304) (lf 1908841) (lf 1908841))) (node (node (lf 10671546503) (lf 1134999476013858856) (lf 10671546503) (lf 10671546503)) (node (lf 31339638464533) (lf 8265060178308352278580) (lf 31339638464533) (lf 31339638464533)) (node (lf 100949364644900102929465358) (lf 8560117987306438590472) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104664461525) (lf 9002893914660080746552) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 303139) (lf 954875276826345539) (lf 303139) (lf 303139)) (node (lf 12416639157) (lf 138552827412566) (lf 12416639157) (lf 12416639157)) (node (lf 1761493) (lf 828740400520101902) (lf 1761493) (lf 1761493)) (lf 3293449))) (node (node (node (lf 2751537159) (lf 3342663) (lf 2751537159) (lf 2751537159)) (node (lf 128105521225897) (lf 7822230222052832739358) (lf 128105521225897) (lf 128105521225897)) (node (lf 106115624304816) (lf 108856349032475) (lf 106115624304816) (lf 106115624304816)) (node (lf 1925315) (lf 936838887815544864) (lf 1925315) (lf 1925315))) (node (node (lf 2214699017) (lf 918841536836894748) (lf 2214699017) (lf 2214699017)) (node (lf 97318524510351) (lf 100067101294636) (lf 97318524510351) (lf 97318524510351)) (node (lf 14027399305) (lf 1108015258960576620) (lf 14027399305) (lf 14027399305)) (node (lf 1071986469458493610) (lf 7674674287159932289060) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1515669) (lf 1135001672419401772) (lf 1515669) (lf 1515669)) (node (lf 134702322458773) (lf 8265060179407863906358) (lf 134702322458773) (lf 134702322458773)) (node (lf 15034097864) (lf 8707908112678497615880) (lf 15034097864) (lf 15034097864)) (node (lf 1112522164304265398) (lf 9002947964452679057476) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 99517145063557) (lf 14227767363) (lf 99517145063557) (lf 99517145063557)) (node (lf 417819) (lf 936833943771676680) (lf 417819) (lf 417819)) (node (lf 1810587) (lf 9002749776382260445198) (lf 1810587) (lf 1810587)) (lf 3391773))))) (node (node (node (node (node (lf 286739) (lf 3359007) (lf 286739) (lf 286739)) (node (lf 8412490009117514285188) (lf 15033720928) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1548459) (lf 1098963530357309448) (lf 1548459) (lf 1548459)) (node (lf 1728667) (lf 9002758783581515202574) (lf 1728667) (lf 1728667))) (node (node (lf 13490004103) (lf 3359055) (lf 13490004103) (lf 13490004103)) (node (lf 8560081976655523119240) (lf 7379517371482252951582) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 614467) (lf 130852286480416) (lf 614467) (lf 614467)) (node (lf 1876069) (lf 792724797103849504) (lf 1876069) (lf 1876069))) (node (node (lf 5436219405) (lf 954870333855924252) (lf 5436219405) (lf 5436219405)) (node (lf 105015240155279) (lf 7822338316140471222316) (lf 105015240155279) (lf 105015240155279)) (node (lf 5302231115) (lf 7674476113383164837896) (lf 5302231115) (lf 5302231115)) (node (lf 13429788191944845590572) (lf 8560226089090658467876) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 253979) (lf 1008901980485607470) (lf 253979) (lf 253979)) (node (lf 9002857884217955877012) (lf 123157516910646) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14295916691) (lf 6051171644292049518604) (lf 14295916691) (lf 14295916691)) (node (lf 974905) (lf 8707800060372300988486) (lf 974905) (lf 974905)))) (node (node (node (lf 1089541) (lf 3309863) (lf 1089541) (lf 1089541)) (node (lf 6715398561535624495238) (lf 6420241642551826022428) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 4094009373) (lf 1098955282677194764) (lf 4094009373) (lf 4094009373)) (node (lf 16980386013) (lf 9002902898769591320590) (lf 16980386013) (lf 16980386013))) (node (node (lf 3020136461) (lf 3473755) (lf 3020136461) (lf 3020136461)) (node (lf 24741897609229) (lf 9298113863140357341214) (lf 24741897609229) (lf 24741897609229)) (node (lf 8412670172896167502018) (lf 828753601303609382) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906676933) (lf 891813885987192864) (lf 15906676933) (lf 15906676933))) (node (node (lf 7748434236364146507923) (lf 864780749256523806) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362477615) (lf 105564793733166) (lf 4362477615) (lf 4362477615)) (node (lf 114912724082885) (lf 936823494652723208) (lf 114912724082885) (lf 114912724082885)) (node (lf 1957999) (lf 9002893904764476096550) (lf 1957999) (lf 1957999))) (node (node (lf 990878240020267148) (lf 1135006070465912884) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 101717107859607) (lf 9298113881832055013440) (lf 101717107859607) (lf 101717107859607)) (node (lf 16443482325) (lf 1098955282677235724) (lf 16443482325) (lf 16443482325)) (lf 139104597278908))) (node (node (node (lf 11074117765) (lf 3359031) (lf 11074117765) (lf 11074117765)) (node (lf 31339370061861) (lf 105563585773596) (lf 31339370061861) (lf 31339370061861)) (node (lf 4362592303) (lf 1062934733740933134) (lf 4362592303) (lf 4362592303)) (node (lf 1843423) (lf 1062930883167911956) (lf 1843423) (lf 1843423))) (node (node (lf 918828892453707908) (lf 3309933) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 130303739125901) (lf 7822230227550390878248) (lf 130303739125901) (lf 130303739125901)) (node (lf 44535120453701) (lf 882806692436803640) (lf 44535120453701) (lf 44535120453701)) (node (lf 6912794663) (lf 1098987168514752544) (lf 6912794663) (lf 6912794663))) (node (node (lf 99516339626117) (lf 1134993975838007326) (lf 99516339626117) (lf 99516339626117)) (node (lf 12282405043) (lf 138550143057966) (lf 12282405043) (lf 12282405043)) (node (lf 8707854107422429315212) (lf 9002758780282980319240) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1108019665060905138) (lf 8560172052492199690288) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 8191210140077751713934) (lf 13087801408) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 3825655861) (lf 123158993305676) (lf 3825655861) (lf 3825655861)) (node (lf 14430134471) (lf 9003074034455920082956) (lf 14430134471) (lf 14430134471)) (lf 3195139))) (node (node (node (lf 10134560903) (lf 3178821) (lf 10134560903) (lf 10134560903)) (node (lf 128104984289447) (lf 8264898036627138740254) (lf 128104984289447) (lf 128104984289447)) (node (lf 4362575921) (lf 1044920335768289302) (lf 4362575921) (lf 4362575921)) (node (lf 106994141370981130044981282) (lf 1107967979624333334) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 783713206178758790) (lf 878288799225069596) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 26941189316623) (lf 123156577386536) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912455614601) (lf 1098987168514752539) (lf 114912455614601) (lf 114912455614601)) (node (lf 128108541542568) (lf 7674593222366639472676) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 118208171532435) (lf 864785697394393132) (lf 118208171532435) (lf 118208171532435)) (node (lf 93091568025198314593337380) (lf 7896161325630509187124) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 53331750412365) (lf 7674728314962298044424) (lf 53331750412365) (lf 53331750412365)) (node (lf 1135041812513849524) (lf 8560226100085774745656) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 1400995) (lf 13691805772) (lf 1400995) (lf 1400995)) (node (lf 12953526453) (lf 698134917183275016) (lf 12953526453) (lf 12953526453)) (node (lf 1745097) (lf 1062927584633028622) (lf 1745097) (lf 1745097)) (lf 3408145)))) (node (node (node (node (lf 1204357) (lf 3490079) (lf 1204357) (lf 1204357)) (node (lf 30239724216359) (lf 1135030259721961539) (lf 30239724216359) (lf 30239724216359)) (node (lf 1564827) (lf 698140415009931276) (lf 1564827) (lf 1564827)) (node (lf 6510321749) (lf 7674638246268285353998) (lf 6510321749) (lf 6510321749))) (node (node (lf 900812293645844612) (lf 3375445) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1400875) (lf 7822284265248361283614) (lf 1400875) (lf 1400875)) (node (lf 1663171) (lf 135250333057056) (lf 1663171) (lf 1663171)) (node (lf 7047258149) (lf 1044926379994693664) (lf 7047258149) (lf 7047258149))) (node (node (lf 5436219425) (lf 1008913529384468508) (lf 5436219425) (lf 5436219425)) (node (lf 131403384971407) (lf 11543363628) (lf 131403384971407) (lf 131403384971407)) (node (lf 1053954476615417994) (lf 6789041405042750504968) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 139104127639725) (lf 9076734923155465437220) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1269907) (lf 1135014320159031342) (lf 1269907) (lf 1269907)) (node (lf 31339772698647) (lf 109964048269376) (lf 31339772698647) (lf 31339772698647)) (node (lf 1744981) (lf 666609712812425228) (lf 1744981) (lf 1744981)) (node (lf 7852597305) (lf 9076861042636729712710) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 4630585349) (lf 3440941) (lf 4630585349) (lf 4630585349)) (node (lf 8486322024707295297670) (lf 8264925057125391384604) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12953559213) (lf 698140415144149006) (lf 12953559213) (lf 12953559213)) (node (lf 14832803997) (lf 8781587005880947834894) (lf 14832803997) (lf 14832803997))) (node (node (lf 95118293049483) (lf 3408225) (lf 95118293049483) (lf 95118293049483)) (node (lf 59926672416805) (lf 138549069316126) (lf 59926672416805) (lf 59926672416805)) (node (lf 8412670172895966150788) (lf 1044926383417786406) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15369543845) (lf 1071957873766367264) (lf 15369543845) (lf 15369543845))) (node (node (lf 46732801187861) (lf 918823944785068062) (lf 46732801187861) (lf 46732801187861)) (node (lf 11215908654132681343016) (lf 9298059828740921819182) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 130305886871693) (lf 1107960283042938888) (lf 130305886871693) (lf 130305886871693)) (node (lf 13503516619794991923246) (lf 8781587019075087368230) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1302559) (lf 12214362166) (lf 1302559) (lf 1302559)) (node (lf 135801968418983) (lf 138551351017536) (lf 135801968418983) (lf 135801968418983)) (node (lf 16443416725) (lf 7674584201973245181964) (lf 16443416725) (lf 16443416725)) (lf 16577847487))) (node (node (node (lf 13221798021) (lf 3178809) (lf 13221798021) (lf 13221798021)) (node (lf 57728185999397) (lf 8265060165114212745244) (lf 57728185999397) (lf 57728185999397)) (node (lf 4228243487) (lf 792718756500865044) (lf 4228243487) (lf 4228243487)) (node (lf 1826975) (lf 6493992585651732906004) (lf 1826975) (lf 1826975))) (node (node (lf 3154239495) (lf 3342703) (lf 3154239495) (lf 3154239495)) (node (lf 103915728511117) (lf 8264961092519480180776) (lf 103915728511117) (lf 103915728511117)) (node (lf 44535120453641) (lf 936856480001851419) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638257831) (lf 1098992666072973344) (lf 15638257831) (lf 15638257831))) (node (node (lf 47832447049751) (lf 810740302842593320) (lf 47832447049751) (lf 47832447049751)) (node (lf 16308953267) (lf 7822284277342989189172) (lf 16308953267) (lf 16308953267)) (node (lf 61028331806735) (lf 7674638242969750470664) (lf 61028331806735) (lf 61028331806735)) (node (lf 68727329415221) (lf 8781587024572645507120) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 4362346527) (lf 109956397858883) (lf 4362346527) (lf 4362346527)) (node (lf 35737953542185) (lf 15033172046) (lf 35737953542185) (lf 35737953542185)) (node (lf 16577650887) (lf 7305577264003856629774) (lf 16577650887) (lf 16577650887)) (lf 3350935))) (node (node (node (lf 11208351879) (lf 3293509) (lf 11208351879) (lf 11208351879)) (node (lf 101716705222821) (lf 7084333437505344225310) (lf 101716705222821) (lf 101716705222821)) (node (lf 4362477601) (lf 96760244731931) (lf 4362477601) (lf 4362477601)) (node (lf 1876163) (lf 7674638250666331865110) (lf 1876163) (lf 1876163))) (node (node (lf 5435940877) (lf 783715955829489692) (lf 5435940877) (lf 5435940877)) (node (lf 61026049777679) (lf 8264925065921484406828) (lf 61026049777679) (lf 61026049777679)) (node (lf 14027399365) (lf 1098992666072973339) (lf 14027399365) (lf 14027399365)) (node (lf 128108407095464) (lf 6789194542823244169252) (lf 128108407095464) (lf 128108407095464))) (node (node (lf 12416376981) (lf 94568939372588) (lf 12416376981) (lf 12416376981)) (node (lf 134702322573477) (lf 138550545711156) (lf 134702322573477) (lf 134702322573477)) (node (lf 5436448841) (lf 7674737322161552801800) (lf 5436448841) (lf 5436448841)) (node (lf 2023543) (lf 9076861034940148318264) (lf 2023543) (lf 2023543))) (node (node (lf 29140078338053) (lf 123151745400899) (lf 29140078338053) (lf 29140078338053)) (node (lf 499755) (lf 85221278220296) (lf 499755) (lf 499755)) (node (lf 1007709) (lf 6493992582353198022670) (lf 1007709) (lf 1007709)) (lf 3227925)))) (node (node (node (node (lf 1204359) (lf 3227941) (lf 1204359) (lf 1204359)) (node (lf 88859811120682653817520134) (lf 6198817663272125448220) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 855787295240175770) (lf 792718755963994124) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 6241820749) (lf 7305739393590442262542) (lf 6241820749) (lf 6241820749))) (node (node (lf 9597722763) (lf 3359063) (lf 9597722763) (lf 9597722763)) (node (lf 11745468587) (lf 900806792127774750) (lf 11745468587) (lf 11745468587)) (node (lf 97926681115943860034904130) (lf 828752501791981604) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7852564549) (lf 882802288551657504) (lf 7852564549) (lf 7852564549))) (node (node (lf 1543675923) (lf 1134996726765027356) (lf 1543675923) (lf 1543675923)) (node (lf 131404458745999) (lf 138550008840236) (lf 131404458745999) (lf 131404458745999)) (node (lf 59928820162629) (lf 8559955857719852957704) (lf 59928820162629) (lf 59928820162629)) (node (lf 130307497500845) (lf 6789194543922755797030) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 85835946946058649289785356) (lf 98961281540148) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 34638307581975) (lf 112163071557696) (lf 34638307581975) (lf 34638307581975)) (node (lf 12544200348022960848916) (lf 747674506507845644) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 1007723) (lf 9076861048134287851600) (lf 1007723) (lf 1007723)))) (node (node (node (lf 2483200005) (lf 3408175) (lf 2483200005) (lf 2483200005)) (node (lf 22542605918217) (lf 8264952078723155656732) (lf 22542605918217) (lf 22542605918217)) (node (lf 12685058205) (lf 747682759824424974) (lf 12685058205) (lf 12685058205)) (node (lf 1826911) (lf 9076861011850404134926) (lf 1826911) (lf 1826911))) (node (node (lf 112710479093893) (lf 3195235) (lf 112710479093893) (lf 112710479093893)) (node (lf 90671650296583557193433100) (lf 94569274638376) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 98531217785703672605851654) (lf 882802294390292528) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7986815079) (lf 936856480001851424) (lf 7986815079) (lf 7986815079))) (node (node (lf 12147925139) (lf 954849988058832926) (lf 12147925139) (lf 12147925139)) (node (lf 106114751766697) (lf 1008901980485697582) (lf 106114751766697) (lf 106114751766697)) (node (lf 121510062301325) (lf 7674584199774221926408) (lf 121510062301325) (lf 121510062301325)) (node (lf 1990771) (lf 7231952435987167510576) (lf 1990771) (lf 1990771))) (node (node (lf 86441664369572614550798358) (lf 105564055650368) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 7010591510958326464662) (lf 116561655005256) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 47834326425623) (lf 7674638245168773726220) (lf 47834326425623) (lf 47834326425623)) (lf 15973728446))) (node (node (node (lf 2617319431) (lf 3506491) (lf 2617319431) (lf 2617319431)) (node (lf 57727649128457) (lf 116558702215196) (lf 57727649128457) (lf 57727649128457)) (node (lf 1581247) (lf 936833944576983060) (lf 1581247) (lf 1581247)) (node (lf 12986944728738600452128) (lf 8707800032884510294036) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 43433863667727) (lf 3449251) (lf 43433863667727) (lf 43433863667727)) (node (lf 130303739076749) (lf 109962437656616) (lf 130303739076749) (lf 130303739076749)) (node (lf 57729259970569) (lf 1062957274601717828) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577781959) (lf 1099005860212703264) (lf 16577781959) (lf 16577781959))) (node (node (lf 10256777044239291965446) (lf 918826693899681832) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 31339638579221) (lf 7822320306140008218676) (lf 31339638579221) (lf 31339638579221)) (node (lf 100949364644900102929465414) (lf 7231952413996934955016) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 68727329169461) (lf 7305793459875714990136) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 6509830173) (lf 1135017065582231619) (lf 6509830173) (lf 6509830173)) (node (lf 11511056563710617616424) (lf 9298167936022699835476) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 135804116066455) (lf 738668406630514702) (lf 135804116066455) (lf 135804116066455)) (lf 3547567))) (node (node (node (lf 13356032135) (lf 3227975) (lf 13356032135) (lf 13356032135)) (node (lf 128105521160357) (lf 9297942726354516951070) (lf 128105521160357) (lf 128105521160357)) (node (lf 869299194305118384) (lf 107756703186971) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1892547) (lf 828752495148040224) (lf 1892547) (lf 1892547))) (node (node (lf 3288604687) (lf 878307490923020316) (lf 3288604687) (lf 3288604687)) (node (lf 91277957943850287122169870) (lf 7822230229749414133804) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 13490495625) (lf 1099008061853302892) (lf 13490495625) (lf 13490495625)) (node (lf 15906726059) (lf 8560081973902582349860) (lf 15906726059) (lf 15906726059))) (node (node (lf 1515671) (lf 11543273516) (lf 1515671) (lf 1515671)) (node (lf 134702591025317) (lf 105565330604086) (lf 134702591025317) (lf 134702591025317)) (node (lf 123709085556937) (lf 8560226073697495678984) (lf 123709085556937) (lf 123709085556937)) (node (lf 16577781975) (lf 9002902928456405270596) (lf 16577781975) (lf 16577781975))) (node (node (lf 88255274414891845003001860) (lf 138546787237955) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 516139) (lf 828747552714588168) (lf 516139) (lf 516139)) (node (lf 104576584825608356753915930) (lf 7674584203072756809742) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3211543)))) (node (node (node (node (lf 1335435) (lf 3162407) (lf 1335435) (lf 1335435)) (node (lf 127005338443943) (lf 6346436651858344083484) (lf 127005338443943) (lf 127005338443943)) (node (lf 4362575901) (lf 936833944040112140) (lf 4362575901) (lf 4362575901)) (node (lf 6241755165) (lf 8707745986390446866446) (lf 6241755165) (lf 6241755165))) (node (node (lf 13624270987) (lf 3490135) (lf 13624270987) (lf 13624270987)) (node (lf 15772016811) (lf 1008893184392675358) (lf 15772016811) (lf 15772016811)) (node (lf 117111747322053) (lf 1044925283906158628) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443580645) (lf 1062946276330831904) (lf 16443580645) (lf 16443580645))) (node (node (lf 14161191059) (lf 878296495940796446) (lf 14161191059) (lf 14161191059)) (node (lf 8781505959233624260750) (lf 8264961095818015064110) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100344827939109294114947140) (lf 792708304429383688) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1067481769849749676) (lf 7231952430489609371686) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 85837127663780156267462668) (lf 1008905279020490804) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 101717107957927) (lf 12885540928) (lf 101717107957927) (lf 101717107957927)) (node (lf 14295916741) (lf 891789696731185164) (lf 14295916741) (lf 14295916741)) (node (lf 139104664527069) (lf 9076897092324469669996) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 10000343173) (lf 3244337) (lf 10000343173) (lf 10000343173)) (node (lf 57727649128487) (lf 100066027552796) (lf 57727649128487) (lf 57727649128487)) (node (lf 16980091037) (lf 882790748645785614) (lf 16980091037) (lf 16980091037)) (node (lf 6376054863) (lf 828743699054985236) (lf 6376054863) (lf 6376054863))) (node (node (lf 918820095354028164) (lf 3309929) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 97318390292621) (lf 95668786282536) (lf 97318390292621) (lf 97318390292621)) (node (lf 1035937878814244998) (lf 1062946279485440048) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7449927751) (lf 1107993268392067104) (lf 7449927751) (lf 7449927751))) (node (node (lf 12147990677) (lf 1008913529518686238) (lf 12147990677) (lf 12147990677)) (node (lf 105564995961000) (lf 8265105211006091182126) (lf 105564995961000) (lf 105564995961000)) (node (lf 130306960629901) (lf 6494001586253917896712) (lf 130306960629901) (lf 130306960629901)) (node (lf 16443662547) (lf 8707691961886615994416) (lf 16443662547) (lf 16443662547))) (node (node (lf 855771350710796430) (lf 1008911876090257472) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 9076653869361651826838) (lf 13690847308) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12617996332616565440534) (lf 8707800028486463782924) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 8389402689))) (node (node (node (lf 2617434119) (lf 3408193) (lf 2617434119) (lf 2617434119)) (node (lf 92919941079177) (lf 138548935098396) (lf 92919941079177) (lf 92919941079177)) (node (lf 12819226783) (lf 1098963531162615828) (lf 12819226783) (lf 12819226783)) (node (lf 843877) (lf 792716001010778134) (lf 843877) (lf 843877))) (node (node (lf 86871016292486) (lf 3441021) (lf 86871016292486) (lf 86871016292486)) (node (lf 8707709976289488486540) (lf 11274928168) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 128106595147973) (lf 936857584546742342) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047028777) (lf 1108016358136594464) (lf 7047028777) (lf 7047028777))) (node (node (lf 12282224791) (lf 783720904101576748) (lf 12282224791) (lf 12282224791)) (node (lf 64325255864357) (lf 112162266251316) (lf 64325255864357) (lf 64325255864357)) (node (lf 100949364644900102929432590) (lf 8707691939896383438856) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104664461493) (lf 7674737348549831868472) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 319523) (lf 963882476215304259) (lf 319523) (lf 319523)) (node (lf 106115288719529) (lf 138553498501216) (lf 106115288719529) (lf 106115288719529)) (node (lf 15101255881) (lf 882783596853854222) (lf 15101255881) (lf 15101255881)) (lf 3326217))) (node (node (node (lf 4899020805) (lf 3375437) (lf 4899020805) (lf 4899020805)) (node (lf 128104984289417) (lf 8264952079822667284510) (lf 128104984289417) (lf 128104984289417)) (node (lf 106115624272048) (lf 108862053597216) (lf 106115624272048) (lf 106115624272048)) (node (lf 1925283) (lf 1044925280483049504) (lf 1925283) (lf 1925283))) (node (node (lf 3288440841) (lf 89620667285532) (lf 3288440841) (lf 3288440841)) (node (lf 131403519221931) (lf 8265006130714777223212) (lf 131403519221931) (lf 131403519221931)) (node (lf 128107132035209) (lf 630578716770140168) (lf 128107132035209) (lf 128107132035209)) (node (lf 1941613) (lf 8560118002699601379364) (lf 1941613) (lf 1941613))) (node (node (lf 1515657) (lf 810743601377476654) (lf 1515657) (lf 1515657)) (node (lf 6936804533563976614036) (lf 112162400469046) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 123159329734856) (lf 9003056017858387312648) (lf 123159329734856) (lf 123159329734856)) (node (lf 974965) (lf 8707908145663846449220) (lf 974965) (lf 974965))) (node (node (lf 99517413499013) (lf 1135023665269669972) (lf 99517413499013) (lf 99517413499013)) (node (lf 1007667) (lf 1044920334828765192) (lf 1007667) (lf 1007667)) (node (lf 1827027) (lf 9076536752677232869390) (lf 1827027) (lf 1827027)) (lf 3440925))))))
set_option maxRecDepth 524288 in
private def p30938 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x43ee35d805f042d43e624684baa1ef077c08b838f042e43d60aa882521e723343fc438980e212fa1c2c389080a0e12808c077202143c62e784baa1df13c435086e4a1db17e4875c45d0f691db63b690eb1cfe093475550eb84a2096473b476d9a5234841278d1a8ecf078c02382028e4b1db433687668e431c943358720a1d313f432e483191a220c2873c7530eaa2e9a872c8bb11b2438e40f8873042a035485950e185220bda86fc6af0415437604b80bca1b71cf43b250d9874a0e8420b50d788b20eda794c45508f5293e0558a4e9b6f216c4604d8d8d721aec79441f583ba00cc15a81f49b1336246db8d8d0206383a86ac09701c1434e04b80dca1a3025c06050cf9fde105c3a28350a19b1cf43b450c188aa11f209dc13b2181432e0708299012e0b82864c337218f10bc862c45708f9430e19b847c90b3100443288589093235c42450c18c5e3e8a0d5c18b035536de07b80eb1b6d42fe04b80bea17b06440c580be8b0b16143a350bb812e037a6c4c0f9020a043c6c450b983ce0a6401243918722085a85bc2e50e6942d600c8684a1671b1c25bc485096d42c62428063097142be1a38416a15b079436a8684a1573edc3ec45cb8246172c2c650a98812182a853c2690daa01a4115483f91aa20fa852c6e1042a428e7db88ba907b236441e4dc182063702850c1071b4d427e00b801d01bd224e46b889294af295c0e48aa4a13b122c27b909b808612b284cca5d03922aaa84bc6c90dcd126624184989b2300cc01d8d90a12b236443950938bfa18242a1509183ba07d2847c0fd021604246db508d8d921b92845c4830d1a134c24c50898e6a0a5c20b50878582105a39fc73f0c1542161ae868f006e07da841c81f11b2213a840d081020e03b46f150819b0a03ec6d0507f8ec21e9a83ec5070c221482063c64f08c61eda061c0c3001a031a83dc57103a2044a7e0c45b1f8141e6325877b0f6941de0c3844f01ae06e283ac75d0eb21a120e1c18d038541ce323907188ae1eda837c5c120db1f44405506b8c621ea2834c7a70f521cf4240c6a50d0911fe240840308fd419e02684a8a0cb007400b864d01bd1f2600487c90f8d418e37c850ea083026c29580c0898701d42614ff586663fd2261c48d0bae1b5c2614e5f88c21ee2117c6a1094d039602a805700b2014c02880fd01fe03946f08e631d323a2c18181e520be3b0c11786d91d921e247538263074e089a117d05f1d860794831822f1d4e0ed43c48ec898c31a3c0fa40e581fe03f402a805700a60144246904118c2374c72e8e5f06061b6c07284c32036193422d81c2a08303fc07e810100ae014c02890411d36378c74683030db6417c80d90631d960ed475487891da1418e0f29062903b123440e506384c60e9c11647f388ba1eca3e6c81b02621f343f950618b9e130282fc1e50d9e099c115505d8e7a0eac3be505b869e105a82cc3470771415e1b08f0ca0ab10e421e820aa0a70a8c19e504180a2123482050518916078c0278024a09f137c81e504d8a6615e2825c8db0fd9232646c88c8a09331243055047902a22f2822c6af009e12aa437c8ab10dd205646d8814a0871cf43be50418ba2138c25e503f89ca40f63669034903b174427184c08f9f173c3be43018f9e2072050c19101410bee18082fb082d40ee05480ab145940e604f80dea06f123425e5035891a12fa819c6db063540a62469028a063400461c502386de1ab43a0876a900f408c403502f8ab21f4c406502d845e1b54815c6d90f7140a636d84bea04f1b64116502583ca08ba401c6291005221e443902391c622b2810c297063906a631781a8a03f1234261501d891a1b6c261500d8316403280dc1e50db608ba80cc43108f9405e219847ca017062c805501591c6221a3f8c8cd0fe1231646a88c4908b1cf43b147d78fae2112809c8db10d1404636d822ca01f231446a886a912f238c44b488b8ffa22ba3e9c7d3111520b646e882c913f22cc44f47d18fa2226a7ffc18b1ffd4036319900b886206aa804c33508f1401e43788ab10353fb62178fec9f5318cc7d450059086235c3ff4fff8c6a3ffa801c86911b622f2800c18d0322037a7ffc43f03553ff6379871c9ff70cd47f945298a52182a7fcc29706353fde36586e48ddf0a5c38b81fb05b51bb637686690ddd3fd621784769fe70fac23b4fad87ce3eb27f8c411063d3fbe0f381e9082d3fb614b82de9fd7207c46c88669fd30cac5824fe78a1a182a7f2c40706353f8e21e87190f553f86032808f001a037a7efc4451f853f763e987e902253f6e42f87fd91ba1ff27ecc1f9086a0b620e2c0db0389210646e88409faf123c248860a9fab16042cc4fd38b0217027e8c0b903fe0b827e7c3471f9b0a5c21a84169f9710dc7e4c13f1f453f1e2238445163936c66d880fd1a913f1617b83fb07393f0e1a2839c9f8306340af81c29f7f09f419f4fbd8d3e1b927ddc6ab09593ee64098fb791b2207a45ac0d11bb5038e071801501c91f163e288b50ccd20e64688838906b238c41a4fb5823600927d9c18d03893ec603280de9f5f238c403480f9166203a7d6c42d08ed3eae21a82da9f53062c05d8803887606aa3eac7d510053e9e0c280a7033a1f9e08987fd11ba1f9a0d4c18b028206a27d2c67b0ce606340e1816102be1df27d1c18b03513e8637e84150c15) (ReplayFast.packedGroup 6 0x9fc7738ef503be1b1c1c78217104a23343fc817b1cfa394407b8103022e37dc6d791a302a1466e24686cd09da12fa8cbc1e5202145de24584aca2e318bc0d3516b8cd61cd28abc7831e19434e8698df6a0bf00f4047483d907a207a827c6cf04da13e48bb466391b21fd203ecf0722d6417c366807d0d0e198c11891808cc7455c331865f232e3b9c02b80830fba22ac413821522e23c24349904ea32f1b34343826b230313a4375516b9dfa39f403e905f22d6455c07881091bee3bd48cd919901063b9c3ee88ab104e43941c88e6b23023c3a8b5c24104a63b9c8b58ef4a303455c366848d0cc6197c2eb84c109be3c0434b8f0d0e7a1df41c583b51dce015c8d0516b8d9a1a1c1d950e58cc6197c871c38f042d4186245804922d50de61bc85af0ed1417e03e905f20c23b9c73e80f101fa37dc6d782411dfa3c0c02c91ad04621a1c36591810dd63c2427a86931e01417e78191912292016403e865f0106438c3ef8ee710b6417c43e90e4a1c7016404187d911b2438c6fb9197012e1ca28cdc05700a6466c773439183be0e428b9c0e91b5d01f603e872882371bc4384407d823608c403e86cd22e50e961d083a5057d01f608d91a51dce090477e807d1cfa03c46fb91a91e0646b678791ad02ee39aa8d6c6c7090a077c1cc85bb221a21ec43c88ab119a209c3fc821902ae0b940d790d2a3571d1420b51a98d9608f477a82411dfa08c464e91a9235611d423990d506120bf48d651ab847a3bd41208efd046232741f6833f060e46ac1a051ad882e1d148c6877ca3571b2c7e686ed0e8a178c3be51a9812e32741d083a5057e0d0423a841705fa03828d3c11702a9469608d823103ca1b3c115918f116e3bd28b9c4e9119e440c8b951a3835e42ea08dc11b00ae014c7738df723324642394cdaf01fa39f208dc11b1e06455c3948f0f20c23b9c8d1919d1cd5468e36281df0732468687e8216a33f1f64041519d8d9a12348ce51578d9a12340179156a33b13a4880519b9bee4666181905e8d8719dc33c8024823701643948f0f20c23b9c8c98e6b02361ca4787805920c23b9c3618e7d01e203f46fb8daf012e020c8cbc1df0fba22ac4138215232b0b940705193890a0e64886914f225b44b443d5061a322417c45bc3030e5b37dc0788e7c8e5341848c886cb0e5a1a741d98ee700ae1ca48a4805701051ca63ed87df0fba236c42d88ab116e21f44138729216545ae29e84aa8e5b1cb483051638a7614b430551338d4245aa396c72d1dce015c784914901061f7489988ab0716458a8a8c5931e191cb639690619e06233e24686cb09d24182396c1e51e121b2c02c919304561cb48a480828e5b0b9402c87df10b621f446790e51dea03cc6fb83151e161bc435f872ca1cb43948a88f0b0d7e12da8c9c26723233bd48c7c1091cf9463632587b6a3170bf4160809d054146263a084168767099c37343af875e0ecc20b51878f0e3bf28c2c8db116e199a8c1c71b0e3e1e8484351818d3a08c48bfc6cb0dcd45f60f2822ca09f413c780517b8d9a45e626f91778d421baa8bac5b106f21da28b9cf0d0efe3c3a8b8c2e50d9a1a74373827d1dea0ba48b28f0aa2df077c02b83918d8a0e428b6c6f30e3d45ae26f86e4a2d30ea41165167890600bc24d51658de61cd28b1c827229d458636487348e531b1c0ef821505ca1214394515f85461c7a8a3c48b228d1ca636591430cf61cdc333872922bb1cd4785515ba23e1c6a8acc7fd1011455e78084df097d45560ef86c50732085a8a9c6cd091a13a425f5151a1ca0c0c78585551bed452e8a583d6a28f01348a3514f83be1b1c10b514d8f1a3c328a5c4691cf94526013802f0056394478085ad09161a848a3c4f5095944ce3659132a28b0b9c10a5143890a077c363821709720e2c2da877ca2830b9407351338d8e077c24287db0fbe1f7446d885b115622dc43e8827097208542da82e5226544f643d912d042944ce3be867b0e6e1cd433386f11e154396182905e9b1b439473e8d8d226603c42688df700e23c0a6c6d0e51b1a44ce69b91171e1a1e3c8994d8d9cfa01440788df700de01c40368ee71b1a091489e88d9227f22ec370513d83be207c10a82e501c644ee23191398c9e070a871c1df21c544a6005801b0d5616ac25650e580a23c048728d37005e135c73e80f11bee01bc0388ee71b1a3c0c122910b22510afe16782bf082d44de8098874a26b1e2c78650e59e0201ac78180651bee01a47738d8d00a24394121913382fe3bf2898c7851e1d44be3be86d120e544b64558826a25719743008540a1cb077c26490e5225313243705127801600543449126a24b0b4489251279e121a341688f01224b14f406041bda12a22ea08dce7d0056394408d802f1e02122c8898027193a04240788ef51bee025c01281e903ce449420b81bd060e434a892c2cf2247068486e512185d2085288fc67b0ec544761b08132a1371234270909aa2370d4c3b4502980ee40a288cc48300c213242dd910d221f443c0aa51178d5616ac84e4fbb89163eea88ac39921f5444e01680291b5d444624284b902a6443e8798878a21b1b0c2dd84b8a21722fc884c083220f22ac3ee43bf8dae01ac26043bd877a102c1df5105807a4342881c69f0dd542160ee9084a1f7077c87d51018ba2130287fc1df0482085487ed0ab0105)) (q (ReplayFast.packedGroup 6 0x434a460c00300f21f7c3ee885b1156230441390111dce1aec88a90fb1e1e0e2c36b90431e1a1a2c37050118fbe216c4609147000612345da8ef500f2079403b86db04c6130480884dd07523c04787868d0d6e1b82869c003091a2ed477a8d3700f2020c01791131e02137489384c09e13077c10b4a6583be1aec871400380f2299400185d32261000e03c91311cd634dc7818059228e01e435c848514ca16d425c887b1156209c7848ee703be000c10a48738dee462a001c2e500f21ae42428d3700b212e443988d90fb2020c0019113222245240d780d121a53c2669b8bb51dea079413183a90db208b464ec06f1bee45248b94add8872105a532d05714ca05dc8a34acd83be46bc177913c94cb2ed477a8f03228e29947738e6b159a451c69b805900f2020c017802b21ee3c02566c1df1a6e016403c86b90fba22ac41390fb042a0e2c56682e51e160bbc6fb80c701c52b3603c86d11e1129967358f03193a079413183a90db208b4114846100de0c146fb8f0b0aaa2b74566814f037e29928a4cbb51dea01e4893d1271b19451e03c87911df944ce0f29132a243077c890514580ea12f289ac057226a0794773489b9136235c45251438b9e44c289ac05700aa3b9c7359133874e404288ec68d0d6a1b82887c7811e1d43de72891350e7a1aac8ba50f58db245a23f0c55d012a222446e87e0a0af3c3c3c280789b6f1f7c6db86e09e13410c89a4f0780ea46722d1c5a30c15175e24680750bae130253dc05f21ed1fd613f86e8897f1b3403ec48d097d01e603e8f070d9a01e4262848d0fea12fe03584be8feb34dc03e87f500fa01e4262903d1e0d01f653d807d1de929ee53d8d3700f21314783884f84fe1bb203ec07d14f634dc032884e94f729ec78491909187236c4614a7b80fa3c0c03c84cb1e0213148948f0d0f1a3bf203eca7b00f9413e021808e94f729ec784cf0700f2131413e86ec919723544654a7b82fe29ea73ec2b10d26147408d4daf80b2045c2a44a7ba32234da3f6c01d01cd15261cc85bb21ea453a03ecf031dfa01e42628f0700fa152469b827f221e1b2c53d45499e0601e478384cb1e021ca42a4872c8e531a8482745499e0615247738f0700f2132c78086a11dfa09048a48063098a39446d786790d963c3c1c8882111b61fb4394848b0092025c25680250b1e16ac08a9057026536be7818f0700f2132c78086a113731314372407d8a9236bc69b817500f9207e323865c80fb15246d78d371dce3bf477a823b00c63c1c73581db1042236c3f6881f13721a7c78686a11e02454401c807c903f152477380631dfa3bd411d8e6b1b5e34dc363881f1e1e16ec87b89b982f63942427cdf701ee39f240fc5491dce018c77e8ef5047639ac0ed881f11b2213c1c78daf1a6e05ec72889b91e02445c7868361229526e62a48daf1a6e01e42628f070d9605ec375808900f23c1c36585491dce018c77e8ef5047639ac0ed882111b61fb43e386c703be121472890f70072045c2da84b3001202444dc91a3236926e673581171dfa3bd42c7813306c23c3439e877d08ba0edc23581e9080a0d3423c89b9004936be77a8079098a3c1c03d84cb05063c0424586a10dd61b2c7878f091b5d152678386cf1dfa01e4262854904ce29ee881914c8a933bd42a48df714f6443c78386cf03ca0ed4116826d01e634da53dc5491e0e1b3c0f28079098a447469b826d045608b488184591e1a39ac6fb8ef51dfa32740bd8e7d037e39441c281b108d20d8423f8a7aa23b37dc0798ef4a21f461c787504f8b5a451a428c8e310a21002784cf091df936be256804901fe36ba784c5ab22ad152677a8f070d9e079477e8079098a2ed4136904f0dd608ac8818f010d3a0c2c7868f09221e00fc01e8e51070a36bc16e915106c214741588af515ee18ac2a4510f80f213140474bb5a31e34da03ec117223901e603e807900d634dc3fac0710e59021e366913280f301f4783808702fe3c1c03c807c874b19cc373421983be08f48a240799a6e01e4036872c80f33c0c8558ee71a6e021c02880791cd612148a4817d1cfa394408b8219010608c411e80fd1dea36bc1d28f0f0b7644341cc910e874b05f472881171cfa1b1c36583a50fea16d42ee85e10bc6444437581d122a22ed23fac6cb0efa19b437343a5993a0f841d28340843305f472891491cd61b1c24287db0fbe1f743ec88db10b622ac46c886910fa209c3fa910d09723c3c2da86cb228608641c590430efa3c3433686eb09ea46947804219822e1b1c0ef821902a20b948aec1af01c54546350869f22a23c028a1ce6b090a1f7c42d887d221a3c3c36586c70fba22ac41381df046209f410a91431dea0b94174867b22b942ae8d08d36810f42ac04380850dd942ae7818d371dfa0144855807300da3b9c6fb91490d8e090424290ff01060b9417787df0fba3c2c42d88ab0d9221f441384b90722453c2da8f0f071646de39a867b0ef942ae8a48efd00a239ac85591a11dcd46d678691b386c2164c09951b1819600228d7c6bf0aaa12da8d6c72d1a6d46a633d8734a34b1a5c2c9849aa3471a7c39e87690ec61df41a3843906fd42ae12080832156076a8d0c06f0e59076e1c7914e80fb3c1c03e8d3723363c1c03e8d3702fe46820c9c19303b546867818501234205d473551a19dfa1bb4030823104da) (ReplayFast.packedGroup 6 0x2b3287dc649038100c608b803101261f222d8c5b11f7543de0359036a1eb01ac46b4a799bf205fc88b8df10f1e37f2050c50d01410f361e683d314f143c673681b11cfd43966c38078a1bf37d42638df29b0f361c6eb80ef1b2942ce8019084a147428c84250aba026126a853c6b9096d429602d82e70d760852842c68d0dc141f66fc84cd1be941e67879077a25a3f8a831c23104fe09b483150678a32422a831cdd71cf639cc73a805d0d8e0b9c630cc611e1d418673f84cd1cf5415e13288d8a05b411436382e718c13f7e3248fb29f4f18a40d34d8781f204146c34dfb8a9a152c6fd4d378c4a1972630c87d10520852566c30511c71b5411548dd8db6130246cc0f9021e37ba46bc6cd09812356352918290d33f5c43444ad84c612b2469c05721fd23462138fa68ff31aec3fc48b98d7e2b322a4c0630a9122ae0f2902c914f122c69b48a580de29923fac6c90fe9086602b82189147017c87243b38d3a0eca450c0632325076e03181da911b077463048658ace41f20cdc185033506ce0c381b28373061c0dc479d8f261e720f9c1dd03e507de0ee81f6833b06140ce419f830a067a0cbc185032d06660c28198892f120c24b449d8906127242dc3c31fbd06ee0c381ba836f061c0db41b5830e06d2109c1df042512e624284b8842b077c10a41c588be0712377c3310ddd201643288048fbf216c3ef47cb91561f2a43dc8ab10f502564688094910b234444247e991a21fa2421c8d710851f8e46e87e28f8723743e1488191ba22023f5c8e30fd504664718118908f238c423485591aa2232408c8d51021002646c80088e77234c39d46679172199a2fbc8a50bed214e45385f68fd722842fb47e3914617da200c85508011f0e429840082331fac08c40958fc60252004c7c300111f2e3e58008a0ab19ec38e50458d8e018c2a684b6a04f062c8b8501b8da643e27fac05d235d3f8e031914e871312341c44fcf83c6437a0fac69503e9172e24885ca9e1f018c8594d91806e3642786c48f20c53c2e32190769e07093c8424f018916419a77ec4531fe93bd60f19054845f122c117481d80ea2072401c18b1005049e0c781268543079c150422b83ca08aa114c1e50451143e247850e834b062c0d241a78316069a0d6c18b0359082e0f1820a8413078c104420583c60812103c1e3040d089e0f282268953122c25444af891612ba260c48d09810d460f483508b1b12442c6420383c6080a0e0c18d0381071e0c681c6837f06340df44ab891612aa253c48b094d085e03982168baf1b5c2eb487383ce21ca773c06f233139ae22e90789ca301dc80d4df7891641126c6c6311fc534de29a84aa993b104420683b8976b05640124a6584ca023a25ec067091a13ac2e884bc85c701a40f28265060608aa16ec2dd080e0b8a454c4e120690c4e2fb8401062622a23fcc23f0ff127ae27588db80d623363699034877f13ac24685cf077d22ce353906090af11647e743139166215a116c26900d2079485386d5061a0c4c116482990b620a245bc24314c908b6116889b873e105a3fcc1df05d242923e3d0a30dc101e603c817f228d1cb604f80e08b8317dc44d85c089770034070421783ca0ed48134157837a1b820aac393223101e603c8d37042e08c412c8efd02aa016489a8f0282ab34dc03c8217046209147738155176a3bd40f280770db622dc115415580f234dc10b82451dce079412c8efd04622ed477a84bb0f8e34dc03c82171e061ae424284d102aa16d425c8879119a1fe41228ee704622ed477a872d0b6a07941818227071645740ab47c780f234dc10b8245193a3b9a25dce6b074e01cc1138303235905560aa8bb51dea01e469b8217048a3b9c118807303ca096477e83a7116e089a1d4c1e507521b64114415582aa39aa256c1e5045a08ac1cf82fa82ab34dc03c821704b23bf40aa817d1ca1055603c8d37042e091477390ab1a6e045c01580791e06134435c8485042e091477381e504b23bf41188bb51dea12b4787910d0b7621d443c911111b623343e387f902aa0e2c11682270daa0c0c7858df70aaa27ac8d844ad83ca43d210bcd3700f2000c26284d709a23c04781848b042e014402b80551dce39ac36d9100842f34dc03c800309ae3c0424584d11e06131410b85ad009a12b433486ab1e1a12ec2e7910e842f34dc03c800309ae3c042688f03098a085c2e8848b2289085e69b8e5120ae01e400184d11e0613145da8ef51cd6045c6c685b50b9e3c3c10b81550ff2233441290fb20523b9a6c6c0791a6e000c26b8f01098a43c48948f0d0d163632878c0791a6e000c2688f03098a135c780848b0979438e36b90f0a0af3bf469b8003098a01e426b8f0109a2415c78150d3915e224646e8890a0af122c03c878f0f123c3478791290b9e1b5c260501184c644ca7edcfdb08e121a639f860b024616323eec30321a9085e1c583991dce098c8cb400380f2085c8a18002842f000c5da8ef51a6e451c10b8057226a098c773437983be0bbc10a421780f244c4871800306f239ac8a38d3700f21f6c3ee901111b622ac7738869104e077c35d8217071605bc728802b20ae05bc72880790dae175c82184dd1e1a3c0434588c18b26126e241849a86f343dc7878d37228e230403c87811e1a020c869802b0cea19a41bc8e50a1ef2304871c0030dae))) (q (q (ReplayFast.packedGroup 6 0x45cc7cd86b50d723e744f58f8ea2e7140435991731e6a09b48d0d1030f1a3e7a8b9c5010d8e45ca8cec033055a42428cdc03906ba07da8ccc05f071e3c228c9c5992323224c2fb518f8d5a08228c5c6c91f39461e13c804100d22de28c1c6a3040d45d640a915d917a1b82454c6db1151452e438830103ed41e616982029bab3e5c7c186a1114d37360878edc96f31b3c351813ba2fa08ac1048857040d024e0498dc9027645d471b4a87808613cc047409381263cd41328069007a023c27e8a86963b1abc1034a87827637523e6c2cb040d024e049813b1c6e1f3427584fd0a023e3c7cb8f9b0a9a05fc0ba8f6f20f239c23e6c093041a04ec71b817f1ede05d476e8e71077a06c41c78a87037e117c5bc80d5163904c63c88f9a8127024c78a87cd1f061a6c0bf8f6f046a05ec72c803906ba07dc4098663027638dc02d81751dba39c40d8914a812705ec72c87cd1f0600e424184c502fe3dbc09d8e3700b6077c0208271011e05d40358e711dba3e3c08b838f036213240988f9b0fee1a8c3e4820701260b2c6e447cd898a37347cb813b1c6e1f3478a8df70a6a460a3e6c17b1cb213146e68f9702fe3dbc88b8f9f008600dc34c823522ba3e6c35087cd114e37228c1cdc922eb03ac76e5173897e3e3a6e6c13b1b9a38da8b8c815078e07da8b4c78b1f3d37e6035919a8277443409d823100ca33ec8b88f15008237e47cd82431e6a0b8c1818669044e081c104834705920af420b845b01c537e609d8231008245a427f86a31f2e081c1658df8a2e3093c11a8f9b1dce3cd28b4c065027608c404780411e2a45a47cd8ee71e6a08d48865169849e44360bf8f6e82774434032813b1f06010c27b808e827704ec0138041007e00f478a8e591b921a6c3e6c17f02ea3dbc76e8e7106ba065408b87cd03ed20663f888188277019404784c5027522de02184f9011d04ee032813b1f3609fc452c501011d04ee241813b0d1a372401a817b02fe05d472c8f6f1ce2045c4528f3503be017c45b882120261f24052c0a50931229609d88a51bf213f47cb510d84fe3e6c13d84a18f223dba09dc13b1f2e4434250826504f609c479a8f150d7645a47c184d3224d45a67b7915da22e37c63c78f9e894300f4032808f094213dc7c144a189423c54032803d011e1314886813b1f2e37c48938f350d660b8a250c065007a023c262910d02763e5c04b82cb0182081c33484a105c63e0c6f88f34a21b025c01e8231221a3c541658767018202f429bc13f086e18cc7d1413b812e00f409d8231221a3c541658767018202f409f84370a6e3e8a886c0650472443209dc09700ca428c7ce86b5007a13f4452808f1e6a09ec1388f6f1e2a45747c1848b114e14d43389105217e12a401282cf02754576032912709923e3c0ba817b206e39c472c85b514f5449e01d868f0dc222f480988150932424428882a3220944363ee8f34a1470c240704dff9bf63d526f8c6bb1be237e404b808f210a22ec41484eb1f1d37ee18490d49bf337240828edc9be300f42d18dc89bab38dc7cb8dcd81f23b72471c6bb2145236635d8245042921e6363806305d2152c63048298d8e018c7db919504291fd618a86d5204916a618a88e28b4742cc833458b8b161d1409341558d7222f445d9013212a422c2b484b682a316a42d14131822e0542030c82900d24434030901d1be9018688688290fea01e40468069098a140427b817f02ea05ec6fc8df31bae37c46ea8dcd0d722364030811700722b340aa8dfb1bfe12dc36c887510f242548be904b21e622ec1c5912702a20f4c0e48130a2af0f8423b5151858e453e37b907ca29b20c42005149868e0dfa8a3c29f0d0944360bf87f5221a140473b87911cfd1e2677787891df544d63c88eeea21f44dc7fa50f185d61cba83ec0990541411611d81da9cdb1b248b24ded8d92451a414c8291bda1fd4262850109d637e46fa817502fe443c6ea48298fea14043fa807902ea20a483e4e538a2e422a414d14900ba1314822887910fa43cc414817b02fe44d473690f11ca63bfc8a5c117071e054289ac0f9226941f63fa807909d641f28a4c0f91ce5451e34e86e6a28b117420b51438c4e1e8a89ec6d3203d44d673b88b71cb540b602d902ca147428c8525133a12a22ec842513188c644b63278fb2a24f1b84842868b1be6445c6fe5067806a419a888c6970935443e8878df0a1cb0b9c10a50638d961baa82bc45f037d1fd68318dd721ee05d43fa90e5007a01e4888806920ae023a888cdd71baa01e46f688d91bea05fc6f8910f109e37e2887c6c700c2090c45b878f1f6e37f445d9117210a37ca831d0f70fea43940ba910f00f241f42a680f920c61bb2887c03d221e01a403c808f04ca03e407d8e74a21f01e40bf907d00f2153488780f91cee39fc7399079871e090c83c510fa21e01e286fc4311f4541f607c8e7aa0c311540df4a79871e41e23fac0790fea43dc86f80f91cf2131c73d47f5a1ca00f403c906114f241f46fa86a122ee17940bd817f222e37346f88dfd070a0d843fa8dfb22211fd66eb86a10fea236253cc06b11ae29e2889c26d00d2023a830c17b21ee439401e807902fe445c1c290610d4245dc2f280f91cf638e473b8e830a9a0d84888c57316c1443e07c8e5aa0c301e487b9061221b03e403c51018c66069a87fc26500d2) (ReplayFast.packedGroup 6 0x3c3a1ebc6af07ad473e26784cb1f2e43bc7c151bd809646f28e5c64d1f65468e3519096a3171d041a851238d5e013c09d48118d0e1abc35688111f05442e02586ad06fa0822878c8990b79407602484a89f3b1a3c8ce4e378d5e013c25749eb8ba2407a460c2bd10471bec15043078126360c26284cb060e1ba240cc02f01051f7633d866b0ed11986181833a8b63174426e88dc8a9f09bc1bb820887af013c8bb4115822a46ba1d6c5cd0b8e182a08ac9eb1f360b3c0498d83022a131426c84d109ae3e5c7c78f83009214d48598df709521a1c33486ab1e2a163c2d6881d1f3e00b472c8e7106c6045c0b3c81903ed04560498d830b623e3c0b3805500ae39c479a81152022472a08ac5b11f1e024c6c1816700ae3cd436d80531c6e0154738805113d63e6c08a8f150d1e442c7ce86b5059e33ec7b783d7051a465c11586e108b20eb418588bd082e20544468f0305463964022912287af024c6c1816700a638dc02b8f3500a21f720b3c9eb1f36045478a868f22163e7435a82cf012637c46c1415391823e5a08ad10b059e024c6c181151c6e014c04181151c6e16c47c78f9d13d63e6c35a82cf0fb2441c1eb88c9117e3d5484286e11f06198434390f12166153c7cb4115808e078c88585b11f1e12344f58f9b059e024c6c1809700e2009408a90bb035e407404187d91f6e198c41185b502ce054c738501d8126360c02a80571ce23cd40b3901c904701c40498d8301c2407c17286db10450f5e0498d8300a6011c4f58f9b1f3a1f647db83d71e6a0bbc46c510b8b623e3c0498d83005a00bc78a8f830d5e462c859c4db114d16c60498d8300b23e744f58f9b0d6a0b3c2d8802700923e0c3468df1a2161b82411c8d91e6916c60498d830b62208a1ebc9eb1f3633ec165825b040e0f5c3568df11edd16c60498d831dba468c7cb91cf1f3a024c6c1805913d63e6c35a8edd23a212dc2a985510972468c7cb80a3059e33e467e85b101061f6c809881523ae3e0c29a90bf21a20a8c21d888d1f463c5431786af095d16c67ce89eb1f361ad40498d8300b23b748e884b9096e154c2a891a31f2e028c1678cf919fa474c2d88f832166475a2d8c4ef0b61475e34691c0a3a73e740498d8300b227ac7cd86b51dba474425b85530aa212e48d189eb1f363e7c3458f97014633e467e91d3117a404c8e08f830a6a13bc8eac5ad1e01474e4f58f9b1f3e1a2c7ce86b5059e1b828e8d1a31f2e024c6c18059059e21f43ef80830126360c8e7c02d005e3c547c191cd8d5e13bc45341578d6a152c0ab49eb8126360c4f591cb9eaa47260848edca38f1a6c24c90910a220a8c86851c58d4213c445351c3809a16c2453c049114d470624d84990c2e16048dfc523110a214a890c6c1224146f613b86a323770dd410451b586be46d28dcc69b09313efe3668fbea36b1a640fb5079a0f237228d8c4f10dd127ae4f591afa106372237ec50b0df927ae8c589eb2219206640c8132a35b1b0410a49eb9f3a099c79a86c10126360c02b82731e2a09f47b782cf13d608548cc82e505de39c48d68e3693d7024c6c1802d104e441c04184c513d646bc7c749eb8126360c4f584cb00923e0a8d7c0931b061b341c48822a35b01b486a51a585ca3182565c20d1ede39c41de838f1595468e049810b1b05468631387a8a3173e5c0498d831183042c76e43078d423e0a167c0931b0633ec1188307001623047cd90831b92011c78a82370492093479a8f551ede1b3c2568475059e0d028c0c6a30dd5443627d86eca107024c6c1907981fa3b727dfc4e50711375636691809183002c00680931b06091412b82511e6a3d5478a80471b92024c6c180e91c6e0c0c070481191823e7a183c811060e37226e6c6cf0dd52de654284ad0cd20824103836b057a0bec20b83a3044d2a16164837304050c1e11880931b0633ec0748e37060e3e6c122825904ae094479a8f6f1eaa3c540378303044e08ac1cf83a30cd20824103837308e70af420b43078462024c6c18cfb150a3d547738f35046e090478a8f6f0d46082410382c9057a0dac20b830708e63efa542c2310126360c67d823d04923cd478a806f16f127ae0498d83098a133c2658dd49023024c6c188111e2a08dc79a82491eaa09444f58f9a9047208c71b49eb9dce20fe71b80931b06208e0788edc902308c40498d83107e3dbc4088f35048a08f4411483f8462024c6c1825304b2208e7aa8f9b0596460a408c2310126360c67d83d71eaa095c6e68f9b1f2e1a8c36784fb0dd50f5e0e082cb040e1d9c334866b06d612b417d801504520a841d1841683830dcc83c4193899a1b82049c093221904c6263902c8127064c7cb81311c6e024c07d8f54826304c428089eb01263d5403281c1007a023c889817b1dba08c413c8f3502ea39642348f151ce20d741c7919921060f5a0e0c0931eaa064c7cb81071b91064e0c981310a0215f20c9d1a11e6a04c428080931eaa1e347cf869f03260ba4542419381263d5409891a11e6a19641e0847f038240fc7c780631dba11a4328823b13d608544118811107e0cbc08180f70546372471b803d217643740d78192950b462c37241c181263d5476e84691e6a0f0403380651ce20ef40e08e37071e06c454251a18262140413686cf2341055e0ab84b6a007126480186e0a2e7019404b882893d7)) (q (ReplayFast.packedGroup 6 0x203e407883aa3db0fec1b351eb886211ea8f4c45708f5479e35686a90f554796381861d0f39478e21f87a8a3c310fc0d451df8a0e148a8eec6a522d9088e11190d6a2af11448ab51db87be11da8e7c1f906920dfa888c627087a191c22e87a90f6a1edc3879110a3931b3c37251c18c0215128d7c6a722ed46a63eb8894900718a440151a38c82053c3b88fd29007200c7d18045015e04d40125181889a19040a7877103760e748b4c849101544e636a8228a237038c70951118da241a287ac2371e3520164028894a157189c3d382ab0bc241cc22b86470f6a1b4482150838392293283dc1d1177541e622b842f08fa3ed67ff863505a21ea27cfc1f9070139c621783331ce13e6e107839a9f2f141c2ae4b578ea21d4c5ab484b9072212a7c7c6491f813e0e36b90f89edf104416d4f55881a0b6a79ac4570c8e1ed489786d123513c563818a5e9dbb224c2ca4e7188a611f272cc5a10c15372631490de9b070d14428419f825e067a67ec5e517852b76442880095971ab410248e18a1e182a41fc8e1110a148a3fac04b0405142610d8318880318a480543978c5206aa167c075206d0aae22883e108f50a9605580d1064606e483d87e91019068e34d919c82d301041034153848e46720a6c4ed21e9045602281490316068c30540958106077424287db0fb220547db909521223f8c25b84b905560a941cb8395029a10043e48509012902960378f968127045441f80a5060e3e3c0a98add159605a436482cf0126360c04187d91f6e1fd467cc7350cd61b9256ec115107e02941838f8f02a61b2404991cf1b052b2e0a980931b0600bc0158f830e5239624f5c06d1f6902960a984f501491fd60b482cf107e045417283151e6a0c5e363821484b71da43b1834715b902960a980a50dc6131408a86c9059e20fc0498d831f0600bc12d8f55061209f41398f6f1e2a1a6c39a867b062e1f6c8098815093646d40fb858f22363e7a18bc16919f10b4e18a84a101ce117489c425b8126360c0a984fb159505a60a980931b06015402c8e711e0e3e3a0a9c1150126360c0a9805100aa015c02c8e711e6a3e3c36a89ea82a705a40a98f8e82d3024c6c1825b004e00bc01580291f0639646e4817d02d23c543578f9b014a20fc08a809319f63dbc3c78f9f06fa082c165828b00de025c357848b03c6009408e813704160b4c1618417062e0382250c06f0fe9096e0b48f151f36029476e825b1e6a0974250425b9f36024c6c184d102d23c5467c87d904b63edc05282cf03b63dbc13781091ea9096e76e81691e2a39c412d8cfd1ede029413790791ea91fb603687ed02d541e604981091b0533f641f806d0126360c052811507820a2c6fd907884b705a478a80a504b63d5404991c91b0533e616780930106360a0b4cf9b014a0b3c41f80c9022a1c9c0498d8319f233f40f5802d02d23e3c02c84d1210601bc79a82870642020c347802d0fb61f6440a8fb7111a07dc46c8421052237fa841d1af012607ac052883f022a025c6fd82871f2f0c54070416983d6029441f811501261b4c038901f2106372404b8dfb051a0a1c3fa831502d20e8c073864d038505a63fa831502d2039a0a9c11502a620fa072c0e5010537fe35d805711b220447844ad5906e0bda408c34508960bdc41c8400852b01c486a40a5822a20fc0528153860e054c2718f9682a720fc03881150126360c080810d1bfe3722052c0931b06054c7c780a5059e2b5445d8811022a20fc2d48f350d8e0a5427d86e11f352b567c78115107e16a479a86c70126360c02b82cf1f6e085417280e3159f118c32787b4814b20440498d83014a3c5434d868f1f063e6c2788152959704347cb4ac58c8e1ed2408c2cf15ae0a5641f81150126360c26283071f1e134414a8f9a860f01c44664295822a1b2418340a5822a024c6c180a5052a13144668f8f09a23e6c3649180852b029408a82951f1e1b4c46685e3203d0a5608a829523463e6a3f0c59322210a56250829502fa396214ac4a1022a20fc2d48f350d8e024c6c18057059e00ac04187db0fb23edc10a82e5052a0ddc8b442958126360c01590131022029441f84bb0411029641f806d00e23e3c0498d8323b63e6c2688acb022a16a479a80a51f2e0a5405280931b0620fc0388f8f23b63e6c268800b022a16a479a8057059e082434386af0d5a3e0c2818f9f005e2b1404187db0eaa42aa14ac0931b0613443638057059e0dd41bb8e591f3e00ac3458083220e22fc0c940a5822a20fc2d48f3500e23e3c0498d8300ae0b3c0368e7123b63e6c2688acf104e3f8c14a80a5005e13bc7c140a58ac6024c6c184d10d8e121402b81df059e33e467e80830fb61f6480990951e1e12e42dc814d09de1f247c185090d1a02948e04295822a20fc2d48f3500e23e3c36380931b06015c167806d1ce2476c7cd84d1159e209c10a8fe30ac612140ef80c90e4e33e456a91dd01061f6c3ec9095097216e40a687c91dba142414a80fd0fc147760498d83005e00a47c18dc90d5e229a567c2cf0126360c8838083005e00a47c191cd1b912b2e08a883f0b523cd473880931b06015c1678f6f077a2b2c0ed838f14f2209c88385e901062b3c017856d1f0613bc7cb51db8d46425c08a45a980de16a28ecc67b0ed1474e33a91a88a77012429d84aaa3a313748bb5137a26e) (ReplayFast.packedGroup 6 0x1a7c614838106be2be24b2c6bf183a3efc4b546bd9832304c0ee801100261024209804d0d4230341bf868506ba1cdc4b287c50d7a1dd461545b18d6a1b8426284d709a2306c60e804d0b6223747288c0d181e260e2da838b12e301548d3491d8812105416f8191031a2474558496d8812105416f80ad11e225bc47e896d031606344768c0b05d6289c53581c9182125b62fe8609015a010c2a38409082a0b7c478896f11fa06440c6896d12e207d440b88c51cfa03b406e8c3e92e3010c0c8818d1932147457682eb01ba30d24b6c043046225b464c851d15da0ba44b88c9292db08c4021824b0466260c28e8cd512da32a24c1c32515d925be47e86090bfa3094651898f1306300c021854719b2147455a824b046625ba4c1c98f184a18240c585fd0492287c4c18c5d009a151c66c851d1569260e4c18c24931f309407f8089180523c60568409082a0b7c304818f031617f40c890510096151c4788cd9184a317428e82b11452260e0ca8c8692df32cc679896d8d9e08aa478c5fd0c1206440c790510a8e02b40208409082a0b7c4b6924703220634158896f0a3a2bb44b880e711e125c6301840f205608aa4b6c04b008206440c79051004e07f4923896d12df03fc5fc496d8562062c28e86931cfa2bb45148af5118e0ba44378499093a04bc6268beb04c2135c62c496b81e6302a056c0ad12c3180c20787b6923b0bac0738c0a91fb23f49248c2291fb0ab41588ca091e323c417582e7196523c630486030bfa181c61b82e9209123b60c8818d01cd02b6204841505be18240c785fd032206340568cbf182e23b464a82b511e215142a3848b004a079433c891d194a23f4118896103ea32e440986c700c63edc10a82e501ce25bc06b8c3891fb079465286790ce2252411c91b1197923c664a82b5031e06444b5851b0a3a32ec65b848b004a07943388ca5095613cc2788bf5050e08dc4a448ed982e32fc204841505be18240c7818b0bfa06440f19051004a151c65b851d12da029c47e4515831e064447840ad815a102420a82df11da063c0c88515055e0ac460981e3004a0ac40c8818f055e304c82885fd0c12151c60a8415081e400418c8c0b12e20b9c381898292e3305420a8409081e17f418c8c0b05ce1ea44c748f1840e078c33780248a2b102420a82df11da02b428a85fd0c12151c80088f092d7063c0c8896b12da009248fc91f0a36145c60d491f983e147466848f1882a063c2078191031a0c64925891f004a25bc48e88f112d5247e0c6897112da247c478c0d7187e147460548eb91d6092c11f8c9291d7327c1198cae8a2b06440c7848b004a19fc33c840f200248fc39a40ad8812105416f88ed031e06446118cb1015a00940f186710cf232841568233129223c466b896119c623ac28a8821102a3e743728cf091d7078c6118409082a0b7c30485fd11d625ac2a284f109e60a1a475c18b015223aa4b0d03509c2137c14348f18812105416f81e31942308c156818b11d618242fe84930a8e02a44b545158322063436380630a2902b6204841505be23b46588c230e4e06440c6848b091a335c67180350d8e018c0568ca1055a1a6c119909111e2204a056c66f040e02b46788279249923c67db8515a1ca37c2056c2311962123467180630d8e122c66b803517ca10540c1818b081e1324346914110de21ec24d849920ce12dc25c86170a2a160431f87e31112157406482e7063223c40568960a283018c3638191031a209c8528df1842a450462348ed8c12063c2fe819103ca0094245866f0a8e37c461188ed1942081c12f924d81fe3002476c18b055a23b26f8c5fd0c12122c2a3924d1be14946125924fa2ea2232926c2af12f137c6337848d0916062c6f882b111db25b405488ec9be3306c60e8c130d26081c118825f04c22f9c610802f09ae016435c8df0a497063c0c8896112be0092924c2af1825491e0208be7248b06440c680f301be302a83fc62d087241fa891c6db00ee448a921c37704094906056819c95bb086c1f1828a90c3159c30880ad033a2b7491c48499092218237cc6f90c1548fe0f381e5063148f67ff804524390df61be922ea477122c2478540a47318448ef52378eb61d7c34252358cea19a43b452338c2a075c7c2523188b6057c0df51e58ab20fbe3e9889c857719340b081c285730aec1f782b89f0b109c053819c9ef3075c47a4d779ef235dc2658f84907f187441f91e4a43b18d490e4f118c6a10fc3d34eeb9a763c441228eeaa3c718d48f1522f8d5a082a910c635244148ae32587b4a04f050481351fb886e47ea83dd07b24562e3a1dec21b077948b6314865ca457073c54c51ff8ef647fa914c21b193a0c6a913c45d0ef9489623087b6a44718a47e55221827e487290fc627103d487621f8fa2a43710fc7ff853920d548663de8bbc97731d4c3aa8bb8a303115c9025083868a460283dd07b21062a6283dca99241241ea90bc6d90451485621990c4a4271bfc905521188a63fea855c4332155483e21982aaa41b10c4155520b88661ea2904c62908623e8c22b920782fa11ea902c42d07ce11ea901c06f044d48062eb88dd077147fe0b283baa3fb192c83851fb827e06928fcc6a9040d47de3d387a923b31a948ec871ea3eb047c8f9c7430b1947c6216847a901f203c17b51ef80e6089a41dc6a90409)))) (q (q (q (ReplayFast.packedGroup 6 0x178487c52598d8640d292bccb1048a33c2476c07111d9494e34482450dc1469e0c8818d00de039a8afc0652001455e080810b182137c65fe8bef020a2f9a60eccbb19da44846564c1b9976152c65c4c15988a13346204c1390be11c2559cab3182603a40778bfc98272f9c07a8c1e95672fa46058101188529ae00d80190de6002c20485fd0e3a37c41054a6197f613346558ab117f9287e34e86e892df1e445fb46bd8d7a02b44b78c1701fa03ac5fa8065187125be084810301ee2f9c0328c0a8d7b02b46388c1101da03fc618806517dd02b68af86bd09fa25bc056810312de02b407688e8834700ec34d9253034523a68008c30815b30444b7818d20f602b44768a60815b02b435e915f129223a420a840f14d60c7418d8c2f143d29ae05686bd22be25244748415081e40044668319143f09b460d8c21099230724a4c6a7008613cc53548e9a4ae25bc20a8409143e078c0f282d911d6252447482ad2002079460a840f247e302c173894a91d3062c47481e3014e304a50fc6bd12de455c0208ab3143e040c6094a1f8d7a455c204841500820b6492e8ab3143e00fc4b791a7055a30328d3cab324ba102420a86bd22ae010416c925912de062c0c691a71836022c83d84c9183a23346178a6181ee302a50fc18b031a29840e48a1ea34f0ab48d34ab3a4ba102420a86bd22ae010416c925722be25bc92f8c1118f20ab427e8ab3131e233461780ed1861497e0208c6aa4bb1af48ab804124b225bc1258c1318d6040c4b75157a4b2495c4b7818f031606440c680250cde256c12a824b047e0cb492e915711ee072449551578d8610242078fad22ae08248be88eaa4bb1b0c6358c6d18ea08241ee917ca4b7263c63c5259a4ae30844b7900101da311292bd15f0d7a495627f86eca4a7401c24c524d981e492e3479174a49313342698ccc8a2b010428a524598d6091c63a515fa48a25bc800915f01f6302a8afd15f2489491e2638cd4a06710542079032a48b307c4b781031901469e0ca8a1ea2bf041c4b751418d9e1b9a877d0012091419e83d8c78985713bc6155033863623b2815c029005e306a7d0c6cf1f41409636686e49f4309ac3734f9d8d3a14cc38f867321dd39467dc821486fb012c1be4df1a46e1e9a6e6c0130d0936be83d8c8299e7103c3da4cdda0020c62663c18d1849315626288cd1956135c2688c5499572fec2648bf898bf317c26b84d919a1317e5fe84d317f131763c28c08985f10542078191031a039c8198388903b014c02a881d185d3166288915e98ab23f46664be58d4e2f92626c4ef0a6630ae2d584a698530e9c14646bd8d7a40044b780f301fe302a612d07b17dd1af64b786bd17cd303e1258f9c97cb14cc8b64b0780b212e2581c23919292bde65b8cbb15eb1a9c535496f982e31c4800896e95db1a343478cb7009e3252558c6a709de29ae29984aa9453252405388e88d87063c0c886c292df03ac61c45b18d3a13ec3724391831a41ec63840ad815a16c44b78cb7009e010c64a8bf5072208c41288237197a329435084f51b990e4605685b1197e305c4b78cb7009e010c5fa8027072229ac65e8c9517ea13bc5588a29197213440724a29871228a2558ccbd17ea180c2078ab109a232e447e8ab58dae1ee2558cc9501ca2fd21c8c04f192a32fc60b81f510263edc0268c4f00862fd455a8ab121de32e436786cb00b232946628daf0722318c0bb8cb4956b13d460b8cbf192a0ad46278409082a0b7c30485fd0826151465d822f0a3616ac661838706c62bd2558cfbf145303a461c40e581ca07d24b7c5b1182e32fc056896f056a32540208a2894d7040465d496f8bfa182424985470b62305c65f851d015a102420a82df12de28a65fa80fd18e125be0c58a29007e313c0ca8c708b6316c461180ed12dd289e0c6896c92df4004623496da0f6321248fc0e9188d23f627188cc8d7b40040768be88b63102420a82df015a16c44b688fd0d7a040c5f748fd8d7a010c47e810318f123f62fe86090086151c01f80410562147447e891f020e315a48fc51d0bfa18242a38409082613f44668b0318aa132462c86c91f7a0e1c48f8281221923f60c58a29032a25bc27e88cd160623f44c7cc7f0992320a4b7c18b145206540838c8091fb010c020803f11fa1b244c748fd831628a420485fd0826181c1c385b315ea04bc58346bd804e2f9c0218041007e306c47e8c1312de308436486bd0a02263e04491028d7b30346098c1b081217f4209860718520e1c2d986bc92df1a4c125888d1036205443788bd1ca6307c27e88cd183a132435c86e092db03fc922496ba0023112072c81b220e0392478cc4111e232aa4b2c6c921dd247e2fe86090a8e10240c586070f5616cc48f8af514522c345838757025e317a48fc51d198e3374628836115f124760c8818d11e30c540734709918e21bc24c46bd8b260d8c57b46638cc6013c0218bf08cc72fe40208c988b63105420785b120020c722d8c5b112da06440c680ed0cc6039c5f4466381fe16c64b68409082a0b7c05688f112de23f42fe86030c12181c7d0802718262f9c34a82492122204c7db891d0b62305402b91208b631bc46098695004e09248488817118a1c2440a88bd1026198c0ee80110026102420985b118421b3c135902518321af460d891f090625943e287370d0a) (ReplayFast.packedGroup 6 0x3084005806f18462292610c4ef17f200ec2718bfb098a32845668be918063fd443a9013237214442f4857a944f022c1188493059a011c33088a597ce03ac5f4451597e608e45f843bb831a41ec040818d20f60eec0458bf724de1b7c5ff43bb8462102420783c107760b3423d8340879b09641208cae8777022c11882e30dda06c2171c24f04b22fc20d8cbff049a327a045c2310812103c209818d02fe311c28a8a27114a022c83d8c5b00d231a40bd837f05c61b64650817507760f3436f8c450362319a171c2310a2a316c034808b188e063483d8c6905c6417c36f8c2096072c0c6744c698d9e287a62dc08b114a08c428a8a2702fe31a43768c84811722941188515144e05fc0458c690a023212045cc4718b6022a650c191031a0c0c06e4c5b881e10240bf847a811701a40f2818f0322239c04580249833103c204847a914b05fc0c8818d114a3ec461e48a5988e05fc28a818b032203ac60c803d05a202f228acc4702fe145403288a5196a03dc61e48a58a2a01a4032800b188e229435e80f901ee23de6118cba914b30dc11d8c388f9f1aa416b82068a2b02b401e82310a2a063c0c888f7004a079445287ce91ef311c207817f081211dc47341d391ee072c0e9890e91ef23dc0e689c091cf062c0c688e687671b3c1d94c4798b6311c63686cf0766311c636806902fe08c463880ad0a2a4912623c17f18ea08c411d8235188d321664f8235195d31a6634824f0486324a634cc970472329a62dc17f046231d4641824f04aa311e6358a2718e1239e623892b03aa239a623c1c9039e23da611c5392179308661080eb188930060c5818d121a072449d4b1d881e180c3dc451585ae1452581d24719c1289e020849292db1a7438f48eb881217f4390871f0d4a1e9a466cc6d0472320a3e7c8eb197a2c0c65247838da21cd2249c2cd23f10ea6249915f19d61e0c4668ce300b21f3c66b83a9194200ec24984c522be33ac27d8cf104a2020c1d48ca10926457c67584fb19e209443e78cd70d3600ec26284090bfa1f6c8098815093607dc2c783530eaa33dc3d48724919b124c8af84e319d50ea61d480411802011c9388c228753124c8af8ceb075213ec67843a9a2be33ac24983a90f0713f460043a98926457c67583a909c6338a1d4c7cf19ae00bc36e8493098a1e0c118925704ae096465f8ccb02fa316c1d48cf50a9e33dc3f08867212a3fd48d38c468a9f1ab42a743a98f9e335c56686d5060a01cc11483a918d20e2c049811722311e0e35c87cf19ae1a3493880590f9e335c0178493098a062c0c8818d1846233462380bf20021444037849901c632c443382e50f052336611818b032203cc93247cfa2be33ac2778493a2be33ac466800b0926335c51387cf196225b4623807100ca01b46718c0118d2134467891c50d421ca48948c2322ee316c67b8b1d0052163c08b8ca1046e059e34c836302cd2c7639486a1238a10542048413190a2c7410482df24de0e0a642c4150812104c139827705be0e0c7e7496d8926335c8af8ceb24d2394461147cf944e124c66b88cd22be33ac037807700d2311c6718c0109a233c48e292728f073edc10a4493831a25b4466800b0036457c675840f0826124c60084d7099633c467186cd234a01d4642926f1f7a332c1db8cf70f061b9467d866d0f9d32164668071188e03cc65f4a6384ee3752374c6a304e61ba2249c493119a002c8af8ceb0c1217f4032806900d6019c6238ce3099233c45319261190a498c07b8cbe94c731a464281b119621054204818b081e104c0c8818d19423944611817f017a332c1db82db046a0e3c13f8a62919b23346119001188e39460758c8492d3029c4b4491f8d5630aa466c91f19e2457c675818d24d2335c466803d1802135c4b648cd923e33c48af8ceb24ee338c4668cf50d6a12349348cd70d1a063c0c581910d8602f48d2802507120a8c65881e3188e328402d82ef007608e47285277923e33c40c6927712d949a60249268a4ef457c67584d10992300466b803d24d314d485e525f882a10240c58191017e030c02382da923f457c675818d207e497c6718c0124d2457c675925f1802308c800891ea4eb132c25b527381d2308a938c0fd190949be13e910ca4db16ac3b45269a38a335c265896ca4bf18242fe925f20be22dc930c5470af1497e20a84090316064413c827f015a0b6c01e80bca2bf457c62380f9190946960c7819103ca01dc0125179807a02fa8afd25f1942457c61185630c1217f40c8818d24d232fc93082a3234a01c48bc80dd19ae15041728309060600ec34d90bd19ea32c401e86c1180208dc02b8e519ca242428d2d25f194240040328c0100de32c411b9269197e06348d2926b8612038a8d2cce30d8e018c80080651802133c0c68cf50a9646940715179a2be308c024848b0ac649a465f926124be32840c78191031a01c406e80250d860c0c1988cb122f233c411c8958a4d3497c8af8c230ac61054204832124cf0b6c930c609031617f40c880c3017a01242a0525fa2be308c2b18609031e17f40c8804724be457c6119261188e498c07d8cbea4c7011c0c5819124c549868af8c23008e062c0c8926124cb32fc931c2cb01794986032810d1801497e82885412179457e8af81011801469e18191a6a2bf03bc8af8c46874f0e9c113525d8bd2)) (q (ReplayFast.packedGroup 6 0x2f8e3638c6095731bcc0088013081217f46344a27841a002c81980f31882310c43c8c4891e3002c05684fb11e125ae00580ad00921314478891d923a132c26a8cde923b33342678cd091e314e42bc481d8e3602e438e44e589ca014a28ac69b23351396005915283071b3434e84e50dc9014e03d83a90d7a014c26288b3144e060c26884d718be3334642800b18aa30bc628418380a61af41d484c51166289c66a84d519d2308c005818282ab078c023802480a7014c0aa8cbc830703cc4b541558212320a029c6bd00f6022c1d4818b0322055424688f100a6009c017802d0056469464f8183018a2f8c16b800280a723c40aa86bd00a6145440e8ab90a2a12348d2891d0092325a40ec6bd02aa23c40298515091a20748d280491935207635e815511e2014c28a83a9031e064464d905117c601e46768cbb195a1a3c40e4c9ba002325e65b8c5181e630fa5f1c6a7216514561d48c9f001642f2029c8f102aa1af41d48053001601c46118c5080a7014c0aa851515730ea420a840f19ba06c228ac0530d1a23c40aa86bd00f6022c20a840f06362f8c6528cbb19823214023828709c630bc28a8ab8990b308c1d44be3a00203cc61b8be3103b015c3fc405391e205540298077200230e40788c7080a7321436d8077011603cc40e88bf220e020c8008052990b01dc48e88fd18a332ec625c0f3188530b662780f31859306e15180c2903b44745f1405380a620746214be38c12180c2fe860721dd2f8607a90bb187123c6478800b021a2bb607a903091e323c435e8be10752062c0c8810d017a2bb48038be297c342f435e48f182aa123435e807b0752009c017802d005646940c184dd1165060e64c8c510d521f3c16b820b06ea0a2a0aac6bd00f60ea40c68be102aa060c013802f005a00ac4788563189614f460d4c4b8316064406282d71932312c35385ad095d23c603d808b0752062c0c88c9f018a0b5c0018ab11931060e03d808b0752062c0c888f1021a02fc61180bd190a0a8c16b88710306000a642c51118b6327a60dc50320cd23c61d4808b0016321460d851111e2404c62d810d193d3216023800b01160a8c4788815111a042463548f191e21f6c04148f18322063402c805700a623c260dc18b018505560aa8cb897c7144429c853d1976422c65b4aed81160ea415182d7111a32520aac0590752062c0c88c9701160ea40c5819102aa02fc61180bd0a2214f465d82a305ae32dc8458c9510e2060e180888c82ab1ae45f180a30116060c0c58049008e2bb465b8c9502aa030c151888d1026206c84a886f096e12e424c85070c7e15a48eb4155809232dc35c808b075214e465d815521092f8635e807b07522f8465c8cc100b2306c0138c84983733040c58191017e308c29e8c1b0a062eca642c6b917c6028c04583a90306062c024804715da32dc64a8157197614e406182a3111a204c40d909510de12dc25c85530aa2475a5f0c3a90c12180c2fe860701e6043464d8be1209233b46428c2297c31ae404583a903162f8464f90bd0186009c024804705463264347924e97c31ae402c80a30116060c0c6802f223a1a3445e88bb2026425424c84b7097214442a98551217a475c00590bb17c1326e04583a90316339466f8539184649a40618027008e33341518c9b223a411c4464c9f8a7214f46684c97804e00bc0168cb7192a14f4649c2d701893216005900098d341a4633c60319e5311e2998c4698b71a3424c42198d8e0862623d0690e35308661a8ff519452ace26d8af4944f32f426b8cb68a2b0bbc61c41b18de61b4c39a408b875206c411885150116289c5598cbd04a23252559c2570492327a045c515011608c435e8bf517fe1f3c1258bf0944f1af43e7c0470f9d229620786031bda1eda28ac69d0462180c207917f1bda1ee20d8c1b107510f368d38be887772f9c0758bee874b0b4429c80c285c706545f741b1811608c430485fd077614540d886a909260b34023804f0a860e941e691a705c50f361e68bff17e6090c5fb42e3877606c41188493008e022c55941b18a2a022c11888a503622fdc1718a2717fd06c6118808b0a2a22940d88a2718b506c6118808b0a2a22940d88a278d3a4502452ca2717e22fcc11a8bf68a2b0eec0458231114a145434e86e70d9e30841688df122ae311a610c69d1bda1b9c36786ed09ea10540c5840f032206341d2833b21260c7c05e800b217522961188609081217f43548493059a011c921804f0a861e9c39045158a2a469c4528bfd17de03e45f448a59842319c07c88a498cf01e41288ce8988f01e411b8cac874b0e944b64515988e14545ff4c21988a094461a4c198daa0c148b243bb81160eec5f783bb0462306435482cd184249bc9218c830f16322a610c231221a31d412c8c82879b0f346104c19877608c4452926f09f631a4513ca27049a09046494a27994e08dc64b48a598d6094464143bb914a30641dd800b00de308c60543bb983222941dd84fb046232845138c6704a203c46224c6781e230d262dccc904a2325a0d8c2590361302e07880fd1815306645283bb09f608c46238a27859a0d045138c18988f311c6578237193d311e1228251192530866648245194d22961dd84fb011608c45ff88a517e6090c11c8bf717e2289e35482cd040a0f9c1a048a58776022c1188a2717e2) (ReplayFast.packedGroup 6 0xc400186bd075222cc5fa802900a62ffc62f8c2317de002c47e8c2f01ee2fa2029c69d204900c60018cc68053000c1d4818d00c2014c01486bd116632ac612402980a601841d4818d026200a401880ad1166019c83d8c7f190204542a688e8822b063c0c889cd13a20092033d24919be132466840318052014c030806509ca00c466f80fb188100c60308053005201940c680311886133408a403181160184029802909ca01a4033805102620ea40c5819100621af407d88b3017a02fc57a8cd10546144403c868d0c1100c6242808b075213242668cd1195a3194353909d1166077c85285ad183e20840188c5689cb103c034841500ca0c640c68cb9197630e4266854d1656034454b4029826200a208ad07b1861014e029800307522ffc09888f700a633840018bff197a018404583a919d2045403284e501f6305208ac18d015a22cc5818dae80c3014c04584c5022a13dc27e813100c232f46708ce909ca400407d8c4489cb01a40328caf205a3112098c00b007a02b2030c0610752062c0c88ab90d79018635e84c501160ea420a818b0c06103c3038191017a02fc15185110e22139440e805100d20194033813106321e0c2ec80610d1e18246668cd1195240b461f481d8316064405f8511017a0a8c40e868d0c124004478481da002247234bc06317c5182601d8aec89cb325465b803b09c90456029800307521af45fd8bff022a140c35380490a7a179c25741158d72000c35e84c509de04545fc422b8fc20d8c8a541158d1a0ea429c808b0316308c061804705462fc48ba887880a7000c115850109ea2fe45fd8bf509f613141d4869d01161a5c5f980530de61b2408a86e704ee2fc401d81d31026219c43c8c592371074e36380631f6e42dc10a41158d920ea437980030a0213d45fc8bf50d7a131434e808b031e10240c5840f032206345fb8609022a078c16b804714d600945f7847708d224ac2f481d28c131af434e86e70506078c16b804704161c7430492368d2f000c115850109ea2fe435e84c507521a74045881d1f421a5c08a89610e7a1bcc856860997ee2fd4204840f08f211ac4e3411597ee2fc401d869b0c12063c20486030826181c1c08c07236a206c437849b0fc2163c08a8bea8d2f0ea434e8fa10a02000c604878717ed08ae1d4869d23920ea434e908d0d7a1a5c005818b032208ac15180bc84570ea434b800b0116000c34e822b00a2228461188b300ca04c604581310752062c0c880bd05ae2532098c6090c0617f43038cb319b233b4672813120912536478891d10f2204c7db9121183a03ec61b491d99a203ec61f48f180f203ec61a48a18006022c1d4818b03221af46018bf3116644845fc8053104214e440a80c505460b5c5f8887980761a6c84846978116000c1d4869d045602b44598697007a23c4029469787521a7434b422b882a103c18d8bf5194a08ac056803d0d2f1b0c372422b997233040328c390aaa0bbc0428aba8307063c0c8894b129a0092029cbfb17fa300c5fc8bf3098e21e2001c3a90006014c262896b123a22cc35e40538d7a060c11583a9021a03cc6118c4300e24002001c183000600a664286bc8007000c1158029021a337a014c029200222841154029845601c4450400380a6000c014802b0d2e40ac3948c0c8d2f0ea4029818300061a5c016822b15ee043403c4af78752060c57ac18b03222ae616b80bc8d2f00b4017818b032222948158c990a72324a001c18307521af461180030d7a08ac34b88a1031a289e03790ba903b09843e74697882a103c0c6831b01c62282001c6bd04560ea4029869d01161bcc34b871b0e3a14e416b8003075214e436486f30e6a0b9440e831511430434625481d875214e42888059011604346568c9f062e3fac8dc400380f60434001469787521af40c1818b032202fc38c80bc8723006c85a422b875208ac1c844e581160ea40c58191017e02f428882a305ae325434d8aec845725ac65d83a90306139465c881d00a6022c11586cb11421b0a115c6bd00a613d465b802f0752060c2728cb9103a1054207818d144e2ae41158c3900de1a5c18d80e28d2f006400d83a90d3a022c20485fd0de61a14834873d0e361c74661851105460b5c34b8c9515db1264803909095731af44b58cbb031a2f82513c96b19760ea40c184e5197220740458aed1143331407a8c3900de01b465288a118c525ae1d4818311ef308c35e43918306139465c881d072122962788af4903b131426584cf15ed139640e8071187208ae0c183a901d2305c07a88f68307014c1d4800b015a01241158cb709ca132c26a8cb9030632ea272c22b09ca32e4005881d80a60ea40c18aed1975139600580ad008a08ac6278047192a012465b80270752014c34e808b00b2318465a84e5157232946609033117230e2272c26b114908ae00580ad008e0124013805301160ea420a840f09ca25ac367881d144e312418e822b04d6315402c8c3d185a31440418c610fb242546104c2d801602b40228c2c987b03cc61e4c618a2a442440d4c5581e63102624c00b015a063485d4a278d9e002c05680490b62247240ec05312d61b3c00580ad07521a74379881c92d725ac00580ad0752014c34e8ab9001640cc0798c3692d7139400580ad0752014c34e808b12d623c45138ab98de61b2440ecab91039))) (q (q (ReplayFast.packedGroup 6 0x2bba61ac047230530be02390dc983f111c60f4c2d80de45f2615c1ab1f4601148684c25964a2b441928ddb15a22c945ba9203041e0c947434c239bae379412882391a16301c6ec4c21a102366474d80ef1bb5307e2228b1e983b04046cc4c1b88c240825e0c34b082d295652a86b717812f8633686690ef90e1e5f083869833038c6ed8a9f953e2cdc0698a72953f034406a8a9e982f070c7d9806d01c111ce21a836b08e512be02484ae982b1ef45d54c0d9f7207da605c7430d09302629c857a980f01a41134c0381a6190c0dc4bff86562c525fecacf0f06031a595c43506420c9c5fb8b4303f22caa5fdc64f08c61ee25fcc7330d092fde1968ae697eb0dac1704bf38eea1a125f8c0ab17db15a48ef4beb8c8206e25f3c7310df91f3602387cc97cb053c32081b68c0b18142a04be38c423e125f0c41105c10db61b682e08e9b1d348c24bb183d60ae25bcc1f905192cae14b82da854b113c15242d380de0b4a12ec25d16f127364b789cc937318c44dc4061899a018258ec6bb24a52186213886081cb00cc0724157899a055a0c9c6b90325168e26985a291c7134c47140e78d32039a581c05924e92bde22e91fe95eb159c91c4aed887a3ed255dc4351f3d2ae602491248313016c87241198312046239dc7950e7525b6198896c903b10ac40e44a380d6128a55ac03b23710c5e0318316952f1ab49214a85886647a23f0c0390fc1070602381c094d709bc5424a65847e4292530c4551fbd1cbe2aa86bf05d61bc439741c5831a071225cc43103510ffe35483fe86e30dc425c4a4b891a46924e8c4332341237603b88dc939b193c0638acf1f821b443be49b98a66149c85487a892df115415d496d88c21ccc10f8ff892d747b415b494d8c3e4902495c61f1fb6490248ec1ab247a030247bc21b21ad23c632390ea91db1074195847091d7186c7c246b78c3e1ada401c43b100523a618a80c691b341bc0db450988b2142245cc15f08b60eda450c411080a07e416d4853886a3dbc1c0481d8c4206723e3c63303551b0e38c906a8d6f02a40ce46b3965a0c9c5c7468b88c606fa331c06914c91766020827109250ffe02382d704150ff61ff83fd10a50fc61f983f110a5139631f858123ca16fa25cc11d2315129602b88d88947139c82f42d58d520b5410343cd89f212fa1bcc03b0d36126a0aac18f03220552171c6a522b508ae6058c1101d230c2073c36303ed019e3538c4c80c3018c0ab40518d6e01845ff83a901ce002c53080670cd21acc00180510d1e1a2c5f88c070bb20de44b740518d6e01845ff83a901ce002c53080670cee022c171822b17fa014460186d118b90b8e359915c81cf1adc5fd80670cd201845ff83a9031e102420981910d86039c1e68cab09924144024804d0a66198c5f38beb18560b8c60343cd80ce039c00186b717f60f34359808b0456208443a84b70972128c8008c030aaa2fa2251c6d50da22fcc60487711fc508ae03386730cd201845ff83a92026205411584e50e3d039e5fe86b717f601845ff84cd00060f3403386c301ce128a1e6c06300ba0f345f940e7832206342a5854d1806039c5f444a3804e1adc5fd80670ce619a4359806117fe022c1d4818b096e21d4809881509ca1c7c2888c5b17f2198c02684a3094a1a3c0fb8beb149604bc5d840e78612039a35bc0670da6103c3018ab486f309bc92142e3870e0d8c0c582e31471014635a86e111763edc005805102ae2fec8d2807117e60de45f445d980c22ffc001808b07520b34272924b17e1019e0338960845714cc2ec406798ce019c11584dd0456019c0308bff17f21a342e784c50006022c1d48c1922ca407c5f982e500a2182635d87c7042908ae03384c507521bcc0308bff0006022c5fd8c1922ca2fcc184822b03a62fa42a6881310ce2ff42728be511d617665fc85110a72316c01a8be689cb01845ff800301160ea415182d1059a2f9c5f88033111908ae001808b05ca0c1434b8bf280cf0ea4379806117fe331c0338131891a438a033ccab0d4e122c5fd84090bfa29842668011188e2ff2030c3a90d3a139436489b900c20ea427286c90de604c45fd822b17e6018c04590b717c501861d4800309ca019c5f886c902622fec1158bf300c61a74045916505ca0c2418b8be91042153440a8bfd00c20a8c198887923622fe2030c13117f6139400183a90d9245941848be90a9a2ff4045822b17e6018c17283171042019c5f886f30d3a3e745fc89b900c1139660184e5163a1b2c0988bfb04562fcc03183a900061a740458191031a1b9437384c504fa2fdc2ec8bfd0a962f8c53c82e517da01b407345d987521b2c2d844e5980604c45fd822b17e6018c1d4869d0116180c2078be91172131437283b38d961ee2115c3a90766000a098c3a90d3a13a4812406784e637b2030c03b202620548dc88790a220a8c4b6405387d60a0a014c69b007608aa001c003005201ac275813124b100c6047817f0509000e014848d0006022c1d4818b0d7a00c426284e309d213745fe8bff17f21a3402991a5004e01140238beb17e208ac60386a500c222f488e86e118061adc37990ad0e7a3022030d013102a422c43c85111835014e26e8bf909d22ffc5fa84c517e61aec471908517d222ec0388fb700a61b4c476901f05ca174410a805f17d9014e03890328063) (ReplayFast.packedGroup 6 0x40141b44cb5808e463a55eccb519ae2af2852c01f002202fa674cce91d55424e023804506fd42362bd87611b41422e07a8d1ea10315ec3b08ea8a0df1e446d14ceb868236620a3c14719d52fe63988bf8a0cf15ec3b08f3a988b3fbc7e74a27887231143d5431d863a289c18d47618ec22f1a828c01500160302824c021002602f2728ce512175411e898845f208e11f25ddcbbb179d411e18480c69f433e84020837e828f051c819c453240940c614e80b1014140ae34e8cc09fbb3f7464950258d461a7c1c2502181a62f3a5ffcbff1755401e33d86730ef92eee2b58bba8db31b643be4feb81be48fa7d0c37f1f42081a7eec7fb179e3ebc7edc44d180536be5738cab86522c52612c6d522f9051e6d783dd028d214e6558a5c828f051c216845710a636bc1f2833b08f92c266948d1d0472346a527c00b01c1208e0618d99149e28ac0548b08813b027441141479b5e214c0a383e9067230927e7c6350316478c67186f3018d3f1637f87a49f6b18c4835870d19c5293e0538a4e9f430dfc356838295df2bbc7d08b24963f39ac58f4c4587021aa46224fb1a29e105a7d0c32706462bfa7cfcc03166d3e7602490dc9edf11549024daf9b5e33aa728c00b21b92cae5958b249be3145c55a4daf885a47a2659c44f1f5e20d40dc82f70c6e32ca6b7cbe30ff63ebc5f58bda9a630c8c58a4cfb9a8234c41278d4298c702bc1688c63004933de3278fd687671b241d94cf58ad233ce06a811299e31dc42c08ced8c82236266ac29706620b6a5fbcbf7175530965928cd5184933866708ef721ea3542670cce1048a09447714ceb828e2eaa674c2391d11339603280690631214e0a388531755088e0b1822299c72b3c063864f0da2329a429c3e710a5332e21a836b1995338669982391a7d02d621a81ff0169337e21a81ff1961214e542885299bb10d43af87150f493366205847a833302a40cc4cd7864a2d0a129c25304ae08f4792485390a6115c6664cd581aa2e72651c64b2449214e6548bab19460ccc4294cd1899235ba651cca3199b32a45d54ccb858a105a664cd550f36354a651cca310a5331e0e1806d1f6532d61928ae6994732d465183e7067d33160e18fb30da201b465e4cc3841e2e1a660c6e7212e1b2c3d94cbf8b1a182a65dccbb049a09047394cbb9a3a08d468d4ca3994632ea65ed165219532ee65a833e9973093c7394cb780de01cc6e94cb599520cdc5d54cb38e4e1eda658c03d05b1214e21a847c840308044294cada272485c3d94ca3886a11ea1cac46107292df6598820f16f9326622f8fcc816b02d416c4c718296070a595c7bd168922ae327846311552ba65748b8895ef193c0638acf03863ecc393876f029603247e24adb818e44b439380c905ed215e0a581b6872b1ccc3988394828f051c09f921d19511d862b48bce8df7034c63341b39f5e03440d985f10371051e3de8b2b028e2f7c1ee8857068e10e437d876115562f3c4048c9e90af10e442b86c30bfa31d43d4846b18e21bfc16883310116304451180a915b51bee22c818d02be22e420b830b0d15051e5958ca9028e0f741a3843915ee1bec5a1876117b62aac4048bea8df711740c680c7159e105c37d8782828f2cac6548a5d07ba0d1c57b84390d86313420f814716862f6c5558bc717d626268ac86b6828f107c22e843907ba0d1c0c6815f1172031c567864f1fde105c345820d0db21c9c37d828f0b52329c0fc8abb0c1a0dfc91b81291312066c223814705e52cae3de8b2b17be328c52e83e920fe2fdc1e08c98994f3f5c8344c99883e2e1c64c8caa994729743de8b2b17be10e436183e917ee0f046564b2b994e1ef45958bdf19462972657c7330e6241a2651c41f17fe2e1c3b084451825307e230873306362ec636c8bfa8ec320b43fe843917fe2c5452e8cab014e328c3b0814517612cae60f8ca9195e2fdc5958a0b194e25b4387871508c231d41ca4caf994e297421a8ca90d8632b620f8b87178e11147ed86b699531ef45ef4c1f99521ef46268c1f17be297420f8cad0ffa217c6538470995b41fc655cb1511d62f52651c6310c5a328a5d8c7ab070a1bfc5d84ca994ba10d46268c1f0f7a2f7c3618ca7083e11c442f87fd0d6e2f1a653c3cb170d32960698d849947107c52a86b711d62c22574cae9041e2d12650c1770385327e2248c02993707a44074c99888a3f6a64bc5f923812ed614d84168367061c7d78835036621420aec15d17693256032808e99272c545f18a5c987f02ec61f4c85943603445174c6988c603248964c679fba20322f9cc67096617cc2e24c678ad612cc2ac4c47889e06e21a4c0d31861063e0c783491f99036e06d8c4698cb07fc0a1838498c70a14034828c98bf034c5ce4beb81a2113c5f54c5d98ae47ea62cca2f0d6e2cc262bcfb3012e305a62ac64f1f81051e41a87fa827304e40a380248c3b18743818bf098a3008406f4c4f888e112453948ab915601bc8964c4d864e2d0a625c66922d531262088407082a30da623c0d900491d1e1a58746988b0e041c1804b040d310e5038a0b0d0931062a384ef0a89203e1a48024872b10d47e68fef06961a12178cf0b089e203a0d9c2f1072a06ca61fc63303592fce3bc8bf2987b3b2c03c82391d1930e66ec8dd70472379261bcfef228e105a544c449088a2a22577c3270656)) (q (ReplayFast.packedGroup 6 0xcf2233c45107be11ea065c0cb15cd0e6e2bd87611d350a4e3a08bf881970a4c0658a89073630543778331199a2aac21e86c3089215ec3b08e9b08ce29745e78bc7131326246014849803e00647f546ef828e2d445228bad15222e7446c8423087a190c3618b950d6e1fec7d790151fb606cc5ba87270f910e6e14980cb1512051c1cd41fb831a0cc4230829703f50e6e0638731159e06344b68461052e333421e84170e8a0e6c38a8c428ccb3fbc21e8a0c8c5710f466642938526032c21e86ee8a17142c3c1449f8786212218fc62b0a8e127c2a2429394ba0a4c3328a7314aa2c94627841f01961b0c18f4a55964a0a4c5a48a8914a90c7e18f8c588ccb2d2459282930cc929565958665864e3062149cb25083e032c0a38b6905262c643328b5d064e2952149c41f19520a4c62c87ff11262cc430f83d115aa18b459d812f0eaa04ac7ea8345163e2cfa149cca915aa18b4149841f088e0c9c3fe885f228d04ae211812b0335317e2bd8de2989b03446184be3803e006406e4b4994ba1bbc06583211512051c5a48b1916a2107c361866516ba295652a86b696931bbc0658b4916492da606586c30ddd2d265a1844716912d86387871517e52b56231818d1fde2b543d44b4988460c841e8847110be1ff435b86c3178d2cde00e801701c12c965448baa8ddf2a24666449f893e15f20fdc4170aba0a5c60f80c7159e1cc43a2868506a21bbc0fd801d001e02fc16c4aef885e430a56dc7551fa92b563878ce295132b9c86480ca94ff112c6c14a5590021fa467a8b6090c73fbc20b82db0aba1d140fd868490b742a45c34837906e452c5a8483787a20f1c5ba47e5869e0ee23e4c331043611647fc4665946e02a45ae455d8d02008c1a843fb803a003c05f439b99aa1e943d481fb0e8244921abc43d0d850c7e1ab87fa8527108c0cd8a54851f078c0f2828483c331345d541b38a0e15a42ae412b825e335a089c4551fe50446217847c81972c545738a5d014e0fec14780cb17fe36647288aab2042376a065c28f0196029c1fd81b305ca051c5ff8acf0ede2eac5c38445063e0f0489888ed0192218c3f4811302222eec2628b6d014e109c22288ed10be1ff40cb802b10ba211c1a28adb10b604ac1cd81e10526015404187db0fb21f247db866504290c7e0a38b6d07863a52147c0cb07f61f945d58a89170e42d41e188ed10ba3ebc85441b987862e1a065c0cb0186029c846412d8af63682065c14716da2f8c0d983fb025a0c7c0538bff18e6366406588371ca22eac2848449051e06e218fc63107c6063410d88b90c9e031c56781e9080a3f5c657412d828e2db43f280a707f6032c1e88baa819706cc10d838b05ca2f8c0a383e31d12366c0ef831f1c7e04ac0968e511bba016c10988211556032c06989ef0f91236662f8a90863f41243188459008a437405e801d003e0a740a4831f0e661cc483a87a70f4610143898bf3077120de1e88a908fcb06cc2f8c0c7061244c21fdcbe303662b9c22984331ff50466095811885ef3fbc7da41b3962a0bdc0a38c7103662c945398b1908922cdc6018faf07f50d5e7d78f9e8373029c0c28356836731c457782f7028e0a440dc8a1b146e3214522844f084206cc1fdc85d1a6106ce22781b31966117451e41b985ee31c41488aef028e109c053883701a2113c0dc8b5107f61f943fd885d02223e140cb88ed00f617ac2f6812907820f2c3c38b49030239ac0a588d916d10fee22780d1028e06cc659845d169106e622780d1014e109c0c2829115aa2b6c393880910be06e431b85eb0be21edc7c2845d0ff60fec0d9847116e920de1488aef028e29fc5488c4f106d34c61e888ec86af42f442f88ed07f60d5a638cd3118e22972698cd31168531c60a38b6d18e22d0a88cc12f0eaa0da2638c2f718e2113c5554c71953e0a4456d8ad510121c9c55590710c6e06e217bc2f716292b561488adb15a920de56d885f084e451a17bd11915de051c19e84630c9e20dc5118a37145e2914148844707a223b474a885d226220d442380c905ee1c9c5fd876f07c628f4638885a906f051c41b8b6ca2970f2c5a44837906e2d0a8a3c3d108e12b6e05387fd217a17bc7c24837a2322bbc41b4357814e109c0c28f85032e17bc1ab4837906e111c5d54837818e1c9c14880a715b63e142f790bd106e31a417b4adb8522118c3fd883515b50d5e1ae8357229a0ada1fdc42107f544665f19119086611548a0c47d07d60cea88cc45522322f8a892c62d0ed14466219847aa17b109c0c287fd105a1f0c0cb8fdd86b20ada5f1cbdf17c629726b7d1190a112f8e58a90bd1ade2f8c3fd8faf1556112417c4d6fa17a35bc5558fdd170d35be85e8d6f15cd446620888f69adf2eac1ef8e6b1ade432c5a14d6f9ade2aaa85ed0bd199944261a688f6a1eb0c2419e50ef888a23b2875c30f01390fee3fd880110a220c41fd8355056d42f657390bd21cb115432780c7159e438e7d28782a1970cd423f50bd866a42de1f5847ea16b051c5b650b38d4608221fbcbe3100220c43fd8faf014e10ac15b83f715560be66018bce85eb0be41fb82f4a15b1a8c16e484990b62124238419b8846186c097819aa1532aac7ed8bce97cb11345f2500582b20d421cec14f0c820e748b481b687931a7c3b243c5878a2d241e78b74878b0f141e48b5099af) (q (ReplayFast.packedGroup 6 0x478c352873d106f06a43b44833a0422aaa417c09d093e3c448f1843f08ae11ec19a8337087e062c1ef921d1ffe0dc47d8482388ae20ba3ffcaab16da420c5ed46658e661df224fc49f07d6333224fc09d093e3332315c02f18c117ae04e849f886247a21c8cbe307221a12239c57d1776383a1fbcbab039e2aaa1f2c19f082d0ec649f81cf13810eae7d48a22863f2d0c6618ae6838f02740e386ef199a083e231818b087e31120e3c1c708c602740c5820f08763fbc7e78ccc841f071c2f5419f8762067a0fdc445093d071e56780c70da2118c327809d031610c47949131198e17c406583e507ee11cc65e40cb959e10c479484630c9e070c1d59131018e062c0cf841721d60afc0b781a4813b0274065820f10662b3c063864f08c644c40e186d11f820aec2508159063e0d9c33281fb10ae2fdc7d2877d12d619b466081c702e60fb40ff8ce0838f032c107883308c607ec04e831f06ce199442b8bf70c9e3f0456780c70da20aec3be866d19821cf489881c302b23e944b58c65038e33320fdc6650196083c1b3831f1066118c32781c302b23f04063913109422b3c04e8fa512d61ffc3c1862b03f51ab68478d070206353a332c0cb041e20cc231864f159e031c2f890e286cf24340ea89bc863f243c0ea89c0841f032c84c8457240a0274567842f08ae11ec32781c30756031c0c68e71033e0c7a065c09d019608c4107836717ee33341ab839a8903366468f80e91bb5071e231818d0f32199421e8231159e031c0e38481078a3c5c79e8231047209147778d4900821ab2240c357087a031c567823102be22e4345841110460b6c6f68480904710f43568013008e2d8416f46ada31e082435487a48903338416c803d217d071e36884630c9e12042d483b5038d18060068a4e82e705cc0e14367841e431c04e431f976a1e0a17bc00d0016037a107c0cb0462051c04e82f7041e0cfc1f6829708c233343cc843d06ae15ec3b08c810cca105c1d0839f069e1ecc87687330e621e9c3d488231bda0d9a107c147013a115c2178837059a1ab404e8837057a0b341658333085e115c0658231028e28bc656894d159e1ed43008a9f01c637646f38d85041e2ba4054879b16fa37a418f8724929b08c422b81471416038c4a684170e8a0d4400782090cd219ac3be87832319282e22b818d235627324a6ca9f186120de04e833308ae032c1188837145e25343d98a9f01c628ac611494d819608c4517809d0666115c6568837129a282c66086cb0cda19ac3be864b143528de7eb8c0b0c1528be1f082f694573304364916a944715ec3b08de294371e0c8384a0b953e30e24a6c09d0666038c41bc333085e115c56780c70c9e3312356d20b0f4a17e431686ad219a1ed217bc0cb028e027417b8ccd16da0d5c1e9908087230e4401080dc9047153c3568dcc9023007c06f43678af61d8461e42f7813a10bc8f4409d86ce02745ff82f710662044898818d159e031c327846321d61b447e082bb0bd620dc42b877d0cda1d1420b843907da081441183c503da3bba41bc09d05ee20cc2f59131018e193c7e084a108c60aec56786d121d606345ff83670efa19b43a28417087220dc650894c92d7036c3c1494d90763bd404480471b6120ee1428283011a1b92411ca3703aa2d422f5c5f1067912062318c2d22590bde04e80cb04620d040a38bff06ce208c3188b6d0bd639d4565883b0f450ae60c682f6813b027484c845706ce10cc15c847c874b115c2198cc10d3e1a743d242b9962a032c118833b0572051c1b3843306ca115c85a81ed18d63fbc1d287b30f6a0bfc39987310bf2105c90587a70aba1d0424043a586ce10cc0a380cb04620d9485a81ed074a36540538a5c874b0d9c2198457028e032c118836518d63fbc82480c30c6241ac38687a7074a41a403c92350bce2eea15cc45706ce10cc23e80cb04620cec0a38b6d01960d9c65582b8813b115c1b38433031a2b3c063864f150a44c423e81c3013a43ac1fb8417105e067e090842a813b067c04e436786ce333242bcad103aa288a408caff03aa28aa3ffc3e903fa0224141442b8e8a0d421b3c457240a2db45ef842b06ce42646d78457240a031c327913107ee070c2d4847f02e627343368cc1040a3384573442b962a0d9c1f5847f066a0c84212879314ba42645a18185018e193c89882910e4e3f040648811170d0e76226839c87ef17c419d4367819632ac118814717be29745b68b150faa0d9c23f833b0be20fda1b3c3c1019632ac118814717be29745b68b1506ce1f5421580a710021ffc3a98831108625aa429c00f0405067e1d083ab082e0c3c345409d87420eac20b809d0d1504f6211861b033d02de319813d016d056e0ad9108906720cc0ea81cf143520ce52281c9152120be1f291f090572bb4377420f945e083c51e47d595ce17ae0f68b1486cf324c5ef4365959620ec3d242b98866032c52e8b150846029c1e981ed06ca2f1c4a688010ffe20c4421896b05721d247e2436581962c540f683d314ba029c2118a0b140e10cc229863120d61c343d386ff0e920ae4415882f10663ebc42187d506ce0674429834307ea17ac83a822507c222e41db8857155502ee21d80bb187e0b6409481eb06c902de05b81a694e70b4419e41b983722db252ac809141b0a4421087c28ddf10c486046c395da) (ReplayFast.packedGroup 6 0x48140a44a5d8862069225bc4c70a2e1a4c25b80010931293e3c58d28948b2c2412882451ce528f60ea86b6945f192422a81c2945700bc349849a94470ddc65a4a1b886a3f345da8734907b104c20783b6865f20f41974a1784e60b2c61a4a0b8d8e42c2384c51d006a1c2473e46bf8d7e1f124e0ce771d1208dc690496d856a34aa385c6f10e1525ae240905e807f00fc889494d9116195a49fc4330f4924ae8698656870f10d40fc8386923b10d42088bf4921b117c32791310386056406d48e388c21eca46cc6cd21f11bf638686fc905f20bc26b84d11e85066630f819890c73624610485b847e238a0b7c44d02dd056e1f1815a90af0a7c5f340e7806e039a429c02d00f1212e1228dfe9083189c8fb483f8076471a213c427125501d603a920084031a7c10043818702470c1bf419d884e067241dc9070ea22462284c0d1188d120600a800b01790ef624083bd1a1603fc6c243cf8a7a0f3a1cdc39b0a12342c0868de29067355c2648d58905f3d1c2658f4a901f3d6c2658f608fff35446a584c91a991f5633484c08f9310e43d547ad8a3a36823b0c1e30ec10bd668f8e9d048a3a1a09cc1391f45094e12982f48ec3079c16d47418c22183c5c947238dfe000a377cdf7094e3c0435583848d8b18d47ff809712391b0e352911f0e451ab6350917685fb075c0e88a1685f310e491b87aa820b0be4356908f020a043c68042f985fa0be2129c2530d8608fc12a8d408d87094c6a1823b1ab90e0e21b8c9b07060e040f181388c6f18cc2a0442983c610a22f5c32b064e257a2d3c3470abb11741db41698d5205a2284c39b01e603ec69344af9d963b3c3c78ea8893f33a473b44738b4e3962215cbfb08c6175c0e1442983ca0a0a1fbce77056a3ab21eac6a7094d0f3e35384ae878b11743ba87e4877b03cc0768cfe8763377475480ef1b350eae0358041011d06de40381b68737376c8458e9a86870d1c8a2431f97c22112187c30f06860c7c11c825119f50d0e1878259048633ea18fcd35048a3b92187c30f063e08d41268cfa863f3c9411b8d5c861f3bfc77482411a710bf617e8da101fe349a17ec107021a33fa17cce9b183a347a17ac2f51e2e3c6c12c8d3e85eb0bd46a882431a910bd612282411e790b4e26086750b190ae611a8e74852703444c04221886e062c7f7880f082d078633a86690ec5071e3608a7a837718e42de41b98e0610a441f41798d0219dc3be416f8c82053c0dd41638d0219bc3b4412b88c60ae2065cf1123ba478a045c5fd2426022a05dc62d20ea1e9a057c7550255027606586ee804f009c04e80bb02c5009e0e380af08c2009c05d83f7067e2fdc60c40af804e02ec5fb81c7013a06e417a82211f5202bc1e281e10ec215ec1f68f3a815f06e404e82f51f52071c01380bb04420ec40c5843b1fde2fdc3b0857b03c20a4c17c8ccd10663c448f1921d1ffe383c8158b61221605e40b780af0fe60b4c67042f5813a06e401380bb17ee078417a42f9804e02ec5fb8ccd06ae419a17acfa90735078604e81b915da0782149c3d307aa2d42110cad1039e299a0f0c0bb199906e601380bb038e2eac5738aab07ee2db458a8449079e23b442e8faf05f102ee22b920508ae027421880bb08f9051e3b387f5034902ee2f583c1028e115c01381c715562f3c06982930c9641c43da87270ede06e419980ba8373115c0e3814715562f3c06985eb0782027421880270526192c3da907116da12e45ea8755031606e47f7833b0faa1cc439982ff016a105c392842b10a637f20dcc0e324d60bf484f90cf0f65051e1f085ea824b37943c28dea81772af45a18a9f15ce2aac18f8b8716da113c17a834510963e6a05ac18b0e81009e0e3809d0316009c190882f03c22ffc230884908760a5c20b80bb028e063c0fc8fd9016a22841d8831d07d20e5434e8c628177009c41781e108c202740c58bff08760a5c20b8343038e2aac110832116da04943da87b30c6e1c9c5d583f710b62f3c0dc841b1012203406988410fa602ec0d98bc6824b0784230818b17fe10ec14b84170aba2db44b6832110922aac3a2842b003a0474092909f187e306c3b0857b0f5a1cc45fc88630a1e1a9438a860b0c5e0c3c0e78bcf01a60eaa187c8d9175a2e8c3ab8e3085271ffc5c34221804e0c8404e818b08ba08840f08bff087625b414b87c9082e1cc41a78ccd1e22478c3528c42844310c48ed4027813a20bc0138163827e48746664027813a062c0e386c302c6127c21f8f1123c61a9442b822104620c3c172846110921ecc1498417052e0c3441984731c2a3804262808d0d8a343402b8215104e441c0418027005a48bc6f7430f953e11cc0468d0d153e30647ff810b1812383a110c0e308c2212418787b282c720bc04e8ccd087e18d47e4809d105e333478891e30d4a11740c5843f1fde18d436181c707c6088410d883b0fe60ef464e87e517f2058c628850890770f8c35287790eea20ec3b483ff028206b2110c09d038e1b0c4178ccd1e22478c1f180e3153e11cc046890d0fe61bcc8b2916104420a2a486c6a50eea179c3b4430f861e105c149c55d052520be361809d086243123a0c635194d1b0e04e849f087e18d47e4809d093e3c448f186a5087e062c41788570d8611843d986f305fe1ccc20b874118851b0e361809c90af027424f843f1e22)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4a50ac6d10f521bcc3d949f580e240da4f5ced11bd603d469741b78c7a06dc32b49e78daa0c1444d8228938f0d0c3be46f58dea026c2874013802627aa486c013121904e600981388707004c1c142f980260be24bcc0131935088600982208177004c05d495b80262d820aec01302b925160098bf881b7004c06d439580260e52496c013186d24560098c48921f004c5f948038026200a483c013246d239e00991109077004c85c480f802641d23d9c01320d11a160098684804b004c012471b89aa37c235fc4850d7d1c2635d8057049a00b43848f0901061a3c8b887da8e13015c126802d21f91a0616890d08cfb010c2544677805a015404143318662023a337c239005a129444682e520a50e9e18183a68c6f1ae45a8462b8d2600ec15792508b671d540fb440795820f2c56142f597722d5c5ad41798822101c1bf415580260554056402185ea0084694823d1d1d008612b823f1a39004e01085e1002605e22a1c893110505e632381788a83191c3d84021804216ca247c24d0c5505e63db87b108ba05e2246c45d0f6d122e6508f2888f3193c838447388ae11e21a4ce931dbe0bbc6f54195885e4842010c021004e2f7c54283e100262b6a0b1c4570f6505262299008822b1a4c3844023899a13646b24021802641ca00dc5190a2e3692009c0130a86004c2b18021172a487c00d402180262dd44f3401b8cfa19bc37f871b0c4a15040018b6880270d24011801b022a058c2d986770cde12342458be70c8e11cc2f486e520f6004c312865b0c6e3e1c7bd84c91f21004e0098021017a05220b1c01b0692004c010816317ce11cc05e819488e7189c5f484090f51058e01185b2822b193c407401b869219f4337871d02c6307438f80230b661bfc33b848d0036004c245802117d2487c00185b1214615dc473925b186224b408a41638cfa19bc61f871e804711cc0b18349004642ac1a4816308e6009c4838979122a123c3fe88af13ea18ec5ff448fa4662452011d049004625140cac67d0cde1c7432381490c4a196c31b8ecc829319f4337871d091e122c0ca40238cfa19bc38e9049091e122c48780270c8e008c0a481959fae151c31b83a8829319f4337871d2092006c01086250cb618dc6df80df01d638b2011c4570026008c0a4867d0cde1c743408c1d0c4a196c31b8dbf0ec6395c7ca8195107518de5ea8a1488e718dc33e8677138e11cc316920b01161bfc0018c3912b5271e5ef85e5004d243e32881d7121d25165ef80268c6f191c013867d0c9e17e40b18457069219bc31b89c70e3a10cc23e8321122a27d44a2897901a630624e3c013091e122c01080bd0a8d18de33e866f0e3e482c5ef4163869219f4337848f09162fd461e86370e3a3c444e3853702c530f621884570692004c01080c1240e069261cc3350e692fd65f380270af6403429c91e317bf1eec50a434986922f7c22b867d0cee1cd4199901897bf0d245f385b2938f16bc90e47ad8bc20aac89745b39872009a1a4c67d0cee24541a480270c2a075c3dd8a15087a1cd44fa863b17fe22bc3fe888106ae0a5c48a8013004202fc4f380a90d6e2fb420f86ff187a271a1a4c67d0cee1cd44fa801b004216cc60e80df069116ce33e866f0026122c01086250c4e196c05f89e70e362fd42484349983a2da44a28bdf0691124675b87ad1d9911ce247848b0922054423985b288f310cc23c4c3f8c621c7261ec33305bd11de21884768a87150c0134c398f82271a483c6150c1e241a61ac4d11acd308e32b8c21910a22c260ec18d19ed306630a81d711a12b6e22b90710f66192c0bc4807900e195a419c457082d203e7e08c19159d166630d8ada8337066c402859885e320cc4078d5c81af0a4406b82f0983710fc0d64c198cee1a043be8c1588c60aea419c83309a2135c7ab45b38c5a16ca605ceb50b763afa1cec345078e1dc41ce4c099df23bb411e8d3c8fff1b943ff48a191422aea0d9c1b3202a1fea2a1c56d13e9150633e866f091e122c2a0854305a21c725ffc1d70cad2fde070913097d3189c5b443bba00208ac1dd8be897eb004c0108915017e07544e383331fd92f9e0c5862916d12f7e4a281c912292f564f3870312f12f3e22a91ca97773d3477982b51b6911b65dd846d08de3cda5ddcea508d63a5a544c69515112eae157887897470abc5554b9d88be0aea48cc5f91f45243e48787bb12312e56312923a925b034c4964b9389ae33422c8c5910fd52df622f81c296eb15a44fa451b8a363aea5b4c6471fad12762c9849c9187135c34688c291370e8c44d4b5d8cd219cc38f482f80aa20ba5a8c68f0dc120be016824d01051ffe41787fe834714640d14aff8d262bfa123c695048d2d2626391371be12d0e323857c848f0abc12390909497013c5259122967f091402b86088a9b01742a690a695ff00d457f48c3917a22ec45f9013212a441c35c802f22ce230c5838b030932160431f85c18a0e185c2e04b3b80b200ac0414b31809646ea595c24122dd230e02a8ae88e9b230c3a68704964b1a3426b9166963f1e040494b19a0ee282a58ac8bf220e2ba257fc51d09312ba626b881895cf178487b4ad18ba20b3a55ec3d70aee38da555c6c7046606247dc8878953f10cc3d34a9180d209a40474a89855e424253dc05b047e0b9c3044a6780d2010412f808e8293) (ReplayFast.packedGroup 6 0x37a2149c011003e03746d380bd06b2322c149843f083b10847f74293803e00441d8801901ba369c05e838306b23ac460e841d08b22f8c6f4842907a20a4c4934429924603444bf441d803e004400c838306b2078c7418eb11916079c0f48417034239241ae841c87630f8c0a243398bd60b9c4c042b98ea628420b2c9630ea625ea0a2c97501ba079c0f48165057230440a2895108a2105c219842d07bd051606e81450572366c60881650cf219c434181e908ca0cac6cc833908b224b421484390f850ae60b281450cf219c40f2801103ce006434181e903c6007c05e818b057239dc1d883590672116449683b90442068421f894f1c7e0d8c86d8eb087633a54195895108a211da15cc011003e02f40c58165028a19e433881e700321a0c0f481e30572254419583b11cea1f1c0af847508b224b411081a1129e0d7471e47c783ca07a41db90d708b611d64a58be3116a246a1d8c011003e02f415c89510672062c1d8843708530f444a743b188b23fba15cc45123d505960a280dd0022007c1948165017a062c15c8c3706810ae615c8bf882cb07940f18d951b2e08d46cd414581ba0ec460881450652257c23a8340828b03741d88c1102ca19e4338868303d2252c22c892d028a10cc4a8832b19d505164ae842907b20512214c0dd07620f7e4a7895d0ce21a0c3b287531b4d0ec6008801f017a0d641d8843f08520f7a3e1c7bd12b910a6008801f017a0d64194834112bd10764c887bd13490ec6008801f017a0d640c586790ce21a0c0f4841d0652257c1d88338883b062c0b286790ce21a0c0f4894b076311644964359831630da0b2c0dd0022079c0f4801f05ca0c8c0b280bd03160d642288431082d0d66008801f01ba0b941918165017a062c14883c103ce07a419c895f18de31cc4a8841d088e23b442e8851228a078c73a81a1086e38f41ac894e82cb30446cc84750671037605183b112ea02ac06e8a2902ca3ffc21883df92ba05163de895081bb10a44ba80a701ba028c22e87c31fde0514477843113021f1c8988921089223b442e8faf180626120a2c0dd085225d405380ab06461f1c898881107be051406888f381aa24ca408d1310146377407480d11a42239461c892e8f8f006400f80e08f8706345f186bd18ea08ac13d8bee885311644ba80a7014619c40f281e703c610a43b5831b1ffa3ffc488442992ea029c05580dd0762028c33f867103c61f0c3e380c901d244c41a082a71ffe1c741fb827b08511f1e06e87c710220f8c6ee48118032007c2f880de8f8f0ec44ba80ab06821f0e19a8a290862059206ec0dd12e91dae2ae8e81055a3a7a2aec2b5056239d2221cc6b056a0ea2214c96d1a350a9e47280d311fd06d600c80ad1fdd05960518a290f8e255a0a2c33d1bb503761e081e50ed603742d383b11452029c0f281e9117223940f1814b02ca242432082a706fe05140b689030852157407481b510161f4422183b90ede3f4a2aecbef1fde110e228842188b20cf2153c0a7087210b448b87bd11e9037606e8175078207940f4855c81bb0f040f281e90aba0ec43b58a29014e23cc06e81e5078210840f488b911ca052c0b289090c8223dc15a82a706aa0d7422181711a25110e47280e9036a202447281870cfe19c44088c33186237a46f387c30e3a110c3d08fee9023006440848f78032078c00f89da81bb078c0f283c103d222e400c801f06be0d8468d8e3901d2375c06e817111ed1dae05191fb204e3ffc3b58995134a1d544ff49958146409c8fd83c103ca07a445c80ab0032078c00f8999132a30e44edcd1b01d2037c6eb4995932a1d5c4ed4c3983ca07a43199101035605b44e0c403076d26661af875113311dae05191fb0ce21a0c7ff90270ed619fc0f18e83056a1c7476d43b193820ec261bc45108623fba1d8c97506520ec44af8bf8876331541d84c1d83ca07a445c43b1876208c41f0834088eb114423a8fee92bf079474381e31cea08dc0bf8d1e90930cb4192896712be114c4244bf983ca078c73b8e8904663a524e0c1e503d20f0445c8231002200640f181e51976023c051801f138208c4008801903c6079465d808f003e08d41278e8f09fe3a3407780df1bb10ae60f281e305723a1a4e0ce73048639fc27f807901be361a1d8c23101460794008801903c6007c24f89c1011e13fc06f83b097eb243c3f94bf3843641625f4c56d15412f9e00a800b017d2f560a783c70ee211347e14b8b8f2618643f14b878f7a2dda56dc45f1fbd06ce0d986b68abf18fc2b584b30abd1bf614f86fc8df7300c2b686fa935b0c9c67941a9935a2e1c0d48a8b8f822dda4d6c62903522ddc4d687bd1716191c107843f23c62a2c56181cf08c22c847ff91e10cba2e0c29c8b7f0c2e2b6a0d4cbd51e2248741b889ad0c6a3f2c21881a91ffe3c448f1818b08ae11f420b923522a20bfc14f87b311c52f7e50a87b497ab2e2c90487bb170d2dd62188629072e2dd47d14bb98f762e2a5cac7770ee61a125baca2f002629825b4c56d17012d8632384570f69071632481c496b7192c3d84adb8bc217a42f28b8516f62e0c2c0849516b6165456d888e96b71d243a8875517162d2c5abc4390f4d2b6e7d78f0b17012b0e32386270f6a28543db419b8c3604bc0cd4013812e01140094ac18c4e192421f8fa3072e48f47ef81c3012e)) (q (ReplayFast.packedGroup 6 0x392c8858ee08be7152c378886711921caa2f5d0ff1dbe3acc132824f1d0a01042ec809309ee13f475f8ed10a2e1e3c770910b231e0dec1b78e4b1f4200e41518e53201e11da2f3cea31dce27aa2efc10d1a5d177600590368b63026c2958f0c8b3f1a7c34e87a28a6312ac8bb85310a4e167c30545998d921ba22aec24b2499153623087b4885315b42144427889a109a297c12f0b3114260c68c98893b00e424e44778d12046a228c4d317250a9631e82a485270a4c560403f8a0200fa21bc27f24a910ae266854c8843107c51e440d881a24520d4c1a9147d0ee629786f48763139c46d436788962bda19cc63f0be50cc62198840827310dc09c41fb883607ea152c1d105490bf6327842a84031a7410042ef887a2b52124c64b1cbe1bf45ca422b8c962e543da41e98c9610cc22b81e797be41c20dac3230a1106860f381e91065060e1dc89c281bb017c8908edf222a3b52028c6ff23c5006600c829308c6037400c8fff004e028c14980510bba11840c18fa90aba11da0c1c05100323ffc2d8829308c229cc5f180dd0bba092412d8dda80332444008801f03ce068400c845f03d2063420b843d017a014406e8183036a17c417e8d9880330bbc02880dd030606d400c8941122227c4224841f131208ac37d401980a2249c47a80dd0306006400f83390662037c65289b6834306845f180dd00a2060c19c825b1222361417ec0a90457029c11542ef81ba009a0c1c36703b23de2028c3b1084210cc06e805108a63fbc177818318010bbe02882ef00a60cd4008801f017a10cc2298fef0cf219c40f281e318d6304451486e711990bbe229833308a1014606e802708ae0142115c9e306ae25d20c1c1d703a22392045cc6d18620bbc643405188663fbc2fe842117c6004400c83392416022c23e847b04561bfc028827b03060bf4626891a8ba702a428445b1a3c60ce223bc9c31282262c193850888530c8c06a8c1884b7096c4a0435988461ada06ec0dd087e0d6478843b188ae0a4a1acc6710d06488c41b4331814e02a44b3835713650a9e32387b68443163447041b58022007c1908477049210a405f40dda156191c1ac83b10cf21a0c11081b5087a03742f0877c836b0a9c3238359243e0ce41d886270cf219c400886830f521e9c55885b10ed206d42ed9226854f191c1ac921f06720ec431386790022079c34184390f522ac42d89181044206d420789c70bbe17242948578836b191c00c801f01be19fc33c801103ce07a420b81b50f6e0eec63c8c1118621cd447e90e9054e263c198896888ef079c0f1832108ee092421e82d888ef079c0f1843305b2014a1d8c3b1159e174c23b4421831a10822eec5dd124e076449d45dd83a2073c4de455d8ae2278a284c0c501a2319a24dc43506fd11de33c86831f1e1df456744758b02066a1edc3db17e5116e2ae8d95055e3662213c14f19e10f7e223842685d70bbc1758f1887731ef4508428f8c6a306a124c3b91385031631e81d10a11014e22b801103ce00640f4801f00a610cc1498417000602b437f906b0189014e029816582fe11fa029c28f08fa11fc216805302ca19c40f2868303c61d94124895882cb05941f086790ce21a0c0f1879b134a1d543bf878b06c627fc2f385dd0dd61df4789416582ca05f40f281e30f3626944ae81ed1c9e393411e8d14849330241248f1d046e35521e4c4d320050a3e0018fef08b60a3a029c1e503c6014a147c477051e10c4216868307920ca44e688488793004400f80bd14520f7a147c4310022007c05e842d08ea0fac147868303c636947568e810ed60f244b1835f1db511de33f86710e3a3a7a22dc0031fde10b42188011003e02f433886830eca11d422d81030572371a23ac67f0ce21c7222dc6710d061d9415c8f5288a3079c0f4842f0ec21c8c20b42b985722682214c719087a1d82210c45508663fba124c2490466351a1d8c6490032007c87d81c308be03821acc67f0cf21ed41ac87b0844308841d88926883b29145848e8f046e39fa1dcc32b12e90ec60ea88e4870725040e4891086b3118439a43398022007c05e8357214908860e781c911e9051630b8507237d03760f281e903c60ec4110874901ba11741db814502da0e120a2c14513410a4e0c5843f1fdd068600c801f17ed051606e8175076207940f488b90442078c86b8be3028a068412dc0d101a626120d0c1e3076208840f281e921ae2f8c0a288f3124105166ee835f1bad03760f1814503ca0ec414482210462037400c838b034236546cb8d9b19fe1a641af802d03ee204c7db8fe31656367c4678da8834305141d882210e92004400c801f017a0e0c4d081e303ca0a0c008801f017a0a4c0d0835904b506863a9818b0cf219c434181e903c6116419a89c907a239dc4968363034238fa149c18b087e0d6420e422188ba088212dc1e503c60cf4141422185260ec40a2823101ba19c40f2801103ce1a0c0f481e3003e0e2c1dc83b7044202f46ca8d971822366c12d858f0b5e16ac6c78d9d1b221a6c28a881310363edc4378fe30936367c26285d6844307941d881e90772062c338801103ce00640f4801f0442105c21f90da85270ec406e801103ce00640f481e3003e369c6458eb11d0602f41ac838305263a8419c8417034239241ae89630656264219cc1e51d22116c22c8be30672) (ReplayFast.packedGroup 6 0xc474980ed1b5201b48148ec880db010c0188e93049622cc0498a89102642542158ed1114e2a44355823280bb1abc027802b1db2323c0798d2f00da097c0348a4b02763b2436a805d1dbe155453384c5214e03b443b8da911961f3c397809280db03cc69786af00563b647498a65104e21ec0368ec908563b4427988a7026501b6270806d1d6600ac06e8ed880db09d41d5406381e634ba015c0631d4600ac6f5806d1da24714099c0ed1b5101b60158deb00c603ec751406389ea018c4278d2e80c700ac031806c81cb03d46f540639bd610dc0318d2e80db01ec4f54063a38a03a46d4402b9c96018c036806500de399c6978e93022e00ac0728e85028a3a8c005827321660d4c8c182a30926024c27a912907ae37dc2cc8ee10b1e144476f86910266046c46287ee828b043416e8ed080c7018c74284f507ae16ac770814504ee1e34759414589ea1bb2043c1011da1018e0318e931dce3a8c0438ed1238a13c46d480ff1a5e09b40218c94810f018c7498ee71d46021c0868d2f04da413a043cee71d4613e42ef406380c63b247df80871da1018e0188ea300c634bc11b86a1191e021c76891c509e236a40a2809303ea204c7db831705ca15f40708659001a14c20a2c4f1209903960188ea300c634bc11b802d0d42002c0368e6709ea1ca489491771c963b842c78144810f00c475180611db2018c697823702a609f47598087098a133c76488d7060e1ca42e885b51dbe392c0e38e66810f018476c80311d46018c697815304fa3acc11b802d00ae020c3ed87d9102a3edc84a91b51dc2021c72591c309be3b2441483171e1e025c072408780c23b640188ea302a609f475980631a5e00b402b823701061f6484a87db102a0d740fb865f0d2a234c04982e5010e3b24787854b031109ee86a8da882a7018476c84f502a50396172854b1b523b7c0728e6d0125054e0308ed900623a8c0318d2f046e054c3508c8f12a604046d48049012e14ec8bb84ab004a14b42c3860b20ca235c764882910261ca42d58e4b0347039c77041538d42133c6ea8ec880c7019413f88b680c300c475181a31b5201240308d2f00ca018c262815284670254759406380ca00c4751804904721aec34786e1117a22ec40a8fb722e63b24270808f04f63acc781919900c501860d18da900623a8c04b8ab9012608e434780c9191a324401684d9163a2cfc45e88bb05ca20547db888d03ee0acc154884b00c20a5476441a38346040469741a380ca13dc02180311d46054e047827b1d66037688b80958f1e3b82031ce4b02da399a018c0951a5e018c76480dd1d7e0f3402184e100d60c840f5820d006103760a980dd1da1054e22d8deb012a34bc0318ec90466054c76f8307098a13b40d18ed91b521aec893415388b637ac04a8d2f00c63b2411986c1097a068c6d491271db213b40a944bd80c63b2404a8d2f00d61314269903d1db1037622d8deb0076025469780631d9208cc7df83b11db2157444688131f6e037425e8e668abb0a8c15782ad012636a429c910488b7018c76480951a5e01ac19081eb041a03b46d4803d01f63b44273903f006106c67688fbf0961025604a845b1db102562ae8ebf0d36015c0318ec90d76135c31580950ff2024c17281b11dbd157602b80631d9208cc22d8ed90d7615748908a651dbe37ac18384db03e5157601688211f6e20542db8c0f151213146d488b3012512c60798dea88b7018c76480f31bd63efc0f9c10d1da1025611986bb09ae12947db85b680c7025403181f31a5e133c2658ed11d7e0b768e284be83e7018c26280950d8e08cc0f98ebf00761a6c2638ed102fe3acc16e8821102a46745448879236a36a404982a31dc214e45ae8fbc85bb46640ba8e6683e702543508063098a010c8bb858f046605d488b87291cce3b847258167806e051608b816680c7025419081eb00c634bc0f98ed109fe051475f8949238a024c16e845b160905160318d2f09620512031c10d1da2018c25fc0ff1b5106267368ede80c700b404a8233238a3afc34d80631026219c0798a8921222ad46f58093054614441ba40638d8e018c7db821503120b946f5809701c620a410cc06d2275025676c84bf043234bc07f809484333b6425f86c703e63b442ae8218897f3b643638233064207ac10684c509a213342648d2f1da23afc10c80430062303c03288131bd63edc0c442199db20c840f5820d1b52025426284d1099234bc75f803d0a6a00c45f39051203a18bc21d85ad1f4502566d4868f0d8e018c1198c8d192212fc697802d0b6e3edc10c84a51bd60b9404b80e100da025473345b78d1e44fa25fc68f0d8e08cc89f837b9f6e45cc5328dea83e71b1c119902d1bd607cc76c868f0326157445d91731b5107ce119902d1bd601940838da9007a45cc4098867107e3afc27c88b3116e024c140869515120abc759803703e6392c1af91c31dc1054e25f814582ea3b240bf8e670d3608cc6468c911d66076c53c838f10422c6480988150b6e16e41bc8ab51756054c2b4814486eb4344390923d0185001e11883751c96001c7708a9715960dec1b78eb31f4212de12c8d2e800f00e435a868d09061d443a587530cce001c0994375a2161fd47708375092f1e3c75940058a2e1bc435a84d30d1a120c2a585f3096e394c55a849710ea001401c8e850e9a))) (q (q (ReplayFast.packedGroup 6 0x3a4c02b802b1d7e00bc8de82771c9600f4751823d01061f6c80987e11dc2288c25f403d806e3acc50b926f010e36a201bc0131d26015c0158ebf005e090401b90fd00263a4c120805700563afc017803d008b0254438403d808a3b2401e8f071ccd00f60228ec9007a3a140098e930482015c0158ebf005e0e3c8cc88a304261b0424c82e51dbe39b40498aff0a2e36a47688a171f7e03962588ea2808b004c749824100ae00ac75f802f008a21f404ac7df010501160098e9304823f8c1c5831705ca076c7338a0b1e1e16d402280931cda0d245fd87ec808b18fc0158ebf005e32346488693145612642c085c0807b004c749824100ae00ac75f802f191a324434d8037091e392c01e87db0fb2404c40a8fb7212a2ad41bc887903ee46d430b835506b6011476880951f7e3b2418b8fe314163c3c148838d0b0218fc2838312812b3b8434f82a300563afc55a851106f242547db80131d261a6c0ef8483191a32446f5809522da024c57f82a90e0236a4828903f1d921b1c18b8a0b0f8a0bb42c088590e7502567498edf069246b2022c02b1d7e2ad428880131d2600c475181010e3636a404980450d02039201ec0131d26015c0158ebf006e090440c403780563afc26284cb1d921b347de878d1dc1004e0158ebf006e09b41338d2f1d46004c26584d503623b22009c0951c9600dc1308e8504da34bc1358eb304ce3a8c0f280ff1b52004c3ed881501ce00f2009c0f3105e004a073c02b1d7e00dc1308e8504ce3a8c1368d2f01fe36a4017826b1d6608c4123887901260a8c29c8375096102560158ebf006e09b4697826b1d66099c75182611d0a08c404a881b220e03cc6f580e71d923efc01e40e789962cea01bd10d006d02561268514806f00dc01eced11a5e04342f34037807a36a401b8deb012a03bc7684095886e03b47514037807a36a40158ebf191e461c742869b0d9e00dc7258ee70b523a8c76f81071da213fc50f80930a3a39f4463886f22061274770403d807a1404889403fa1fe3b7a01bc037007e34ba01bd10d1da2039c6f58ee7027500ae01580370129018613f82791d4600c4742403780c200dc27b8d2e81cf03d47684037805600dc04ac7291db100de04a8ed1006e3a4c07a8deb00de039c09dc10d1d4502562778060806f018403d80951d0a13bc01b4095812a00ac3578b3104de04ec751409580c213140158eb302a61c247518e85042a36a4165837d0129004e73380131bd5054e03084ef03e5039e015804d191e039c12c82511d66097474240e780c2039c76f830509de3b4407a8deb020209ea073c0e71d920164030802b0b5a13bc768815702021a246d483cf0125039e26e806081bb08c412b8acd1d45018601591c31dc21e3c759817d005500de768806113d500ae01b8eb3005601763c88ed8806f0174751802b1db200dc027c6b902a63b2201bc05d1d46323c06e8e9304c605fc69780371d0a013c357825d0f9a01bc6d4806781d237aa01bc0dd1d260174751826302fe34bc0158ed90d1e09440338da903462b3476f80e7006e13742778ec91da201640ab40e780563b6402e8ea302fe34bc1288e4b04d213643fb8ed1102a14d4073891f1dc100de02e8ea301ba3a4c131817f1a5e068c5668edf00563b6412880671b5222cc04986f10d1e392c01b81dd12aa2d4445e8815230a039c0fb87371dc20d4c355926c834700ac76c82511c9601bc03b80731bd63b2473384d101ea19dc76887db09de205489481a280cf017475180dd1d26098c0de8ee1222e34bc03382330cee03a47338deb196e0e9a033c05d1d4600ac76c8e4b04d213643fb8ed1102a019a134c4c504c613447649011232e23744c18e66838f16d44b840dd838e3a140158ed9047203740bf8d2f046619dc0bb8e66846700ac76c868f1b6d0856277808681bb071c74280dd03d705fc69740dd898a00ac76c8239041a015c26884d91d923b4406e800d0016012447e8da900ce204c7db821505ca03841a440679c96039c0fa8ee100ce024a06ecc8f1566024c06e82a3056a36a445385350cd2407482890410b4a0eb426040dd9566024c0158ed90472392c01b820d191e223440988171f6e231410a82e503d63b7c1a4847701ba144433484aa83d71b4c39a90f90cd6173429841c780ba3a8c027854f1dc206f601581898f163b620a9c6bb0d6a3a4c76f8077028b098c5664063a0523a4a02ec0631d0a051427b805d1bd60194027808f00563b640a291171dc2018c7428275092d051669780631d0a04ee08680ff1da247346d440dd89b60e22036c7911d65018e02e8deb00563b6472580370496018c09d80930d4e01b445e8815181e22346d482a3009214f4868406d9a5e3b64125806d01ba3b22099c097014901b60188e931db2092c0f583210db604cc03686db00de07942d484a10de60a341d1822b203d04ee69780311d263b64125803703d60c84544881b102a441c45e80dd1d921b6c0998b510cee1ad47338edf0b5230a42504133898a0e2206ec4d10c6d018e0188e931db2092c0218063102a22f40998ec90d7203745a88eb3098a09a464a413380de22a2031c24b181e22345448da90546024c29e910480bb00ac76c805d1d0a1a3c125806301e634bc27084f31d923b4421581bd032501b676f86b516a1018e02e8e8500563b64725803700c6) (ReplayFast.packedGroup 6 0x14fc09c400180263b640028e930d7600a4751800700ba00ac75f868d0dc229ec45e88bb1bd6404c0328aff1b5245cc04b8ec909ce3b447298001232a1822002c0131db2017400286b9006d0016002800700ba00ac75f80131db21a3437090031176144484a80631da2145c2d180931b5213ac764842b1bd6449c88282d71d0900160098ed900563afc01a8039007636a47258e8504be442c3e78ee10126001424b4029800e00ac75f80131db21a34014809300c63b4428b803f079200e40bd8e4a807f004c76c86bb0d6a00fc749402980ba00542ec8e8500ce3b7c87f8e9300c2004c76c86bb00563afc003805d00ee3b840148e4b09d63b24215816d1bd644ec93540778de600ac75f803b0d4a001c0158ebf00263b6434690030b4614446d482d10e3d019e0158ebf0bb23a14003805d00263b6434686b50dc222ec84a80631da2168c6d491271bd63fd401b406389fa0172003c0070126018c03b8d2e80c7019c749823100263b64647825704b209447518eb300c63a1203bc0131db203bc003809300ce3a4c11880131db2323c2ec87cf0d5201040b48ea31b52082416a82c504aa3acc665889b01da301c1888dea80cf004c76c8245047208fc6978e850bb23a8a003c23100263b640158ebf000e3a8c12b823f049609546978e931d0a3acc0028da901da04546f585a91dbd001602e8c8f038208b476f8005006f13ac764400580ba001400ac4fd1da100160098ed90056001475f400780263b640038e93048a090c04a8d2e800f08c402e802b1d7e004c76c80071d0a094469790ff09d613f476f8ec9000a3b42003c05d006e08c40158ebf00263b643468c8f002a2b3476f86f104ba011c6d48aff0a3a21ac436886f118a1fc408d87050546001a01bc0131db23acc2f584b6802b08c40098ed900563afc6478015001601bc03480771bd634bc76482591d6629ac03382cb057a36a44f3803715fd019e5358203040e0dac334866b05f608a4150889a80c71aa41668493040a0034005837306d612b417d86730542226c113405580563afc0098ed900aa2ba202ec0131db201b40338ec9020e018c0158ebf00263b64346805d1a5e051477080dd202604ec0498aff1b52054c37088bb1f6e2b5c0178c5b0a222c942c7881501ca3a14315887903ee3a8c151870306a6098c5de857f1d260cc433740e580ce3b240158ebf00263b6402e8d2f028a3b8406e90130276024c57f8da902a62b5c592858f06ee09bc91a80e482a7004c76c823104b209447598a231d0904ee0a28ee1027636a40098ed900563afc02e8d2f005e03748098c5b0a222c942c782e31ffe02a452641458026062209dc05d1a5e04ec0098ed902a63a140a2806c82a700ac75f80131db21a3402e8d2f005e03748098c5b0a222c942c7881510f207dc151835323b103961c480e480c7004c0318ed8820f004c76c802b1d7e0174697802f01ba404c62d8511102a3b4428c8e531b52024c09d87910f163acc77081451d0a21e408382a30f3e1e840a940638d76018a0a9c9eb1856030a0a2c37707fd04ee0098ed9046204ea033c0131db200ac75f805d1a5e1ae40a98ea300ce3a4c122814482a7004c76c86b900563afc02e8d2f04ae051684280591629019e0098ed900da0174697805900263b640158ebf005e03748098c5b0d1a098c0a28edf00ce3b440ab85191ca6054a033c26300263b640158ebf00ba34bc01780dd2026316c2888b250b1e20540c981a31b5206c433080668363004c76c802b1d7e0a8c1668e8504a221e20d1c26305a215fc5ae83410e4241448be83d90661064e2b180131db200ac75f805d1a5e00bc06e901318b6144440a80930a262bfc6d4878b1dc2288c742825110f20a8c0dc80c323c62b620a2c26300ba34bc0098ed900563afc01780dd2026316c2888b25102a323c36a8145060a08a400a800b073e0e8c0c9809315fe36a415f80c0832700ac75f802f00263b643468c8f0de6124c46a8e851dc209442d941539b52024c09dc2510f9e3a1206ec05d1a5e004c76c8c8f104221d409d8ea3032608c412c824504a23acc7498e8520523b240d18edf01ba054c00a800b227229ac460889a8347323c7fa8deb060601bc25d825c80ab015c02a8e932022399a0c9c13b1d4622f40158ebf00263b643c88eb3009e42120a9c0131db20b9418284a51d25013e009804f1db104ee45e802b1d7e017469780131db2095c88e80f31dbe37ac1838ec90d724212083d013102a2ad41bc88790a22163c15186c281df3a14127809481cf004c76c86bb00563afc34681931176168c1bd8da880bb017404ac17f1d650176009805c810f1aec01590851d7d01860158ebf00263b6411c86bb226500f645f9084806f443c76f4013806e34bc28086ed006e34bc00980611d2500de0098e9300563afc01b8eb3007a132c26a8ec91da249bc75180311d0a1a8c531403d806e3acc0098e9300563afc01e8e85006208dc751827d24de3b440808da9010e3b7c04a8dd51d92152c34b8b4905ca024c168833a812b004c74986c1046e00ac75f869b005e077c241869d0d3e024c770871b0a2e1bc4433886b10e21f1446283010e0a1d3c0fb4087806e3acc0098e93007a3a140188ea324de3b4413e823700563afc3648ded212e024c376866b0e3613a443381d31d9100f601b8eb30026)) (q (ReplayFast.packedGroup 6 0x3ebc60189f683c7081c32b41538c1e18e42418489090e054c3f5888f0405064e0c386390c661e4c3098193029e14dc3c987bf03c610c415590df135204a40e941e3937605844c9415d8312057450741a188be01840df415d8312057432081e3127905760c4863302ba06820b0c7930906122424386190eae05820aec18909061224242843109723f2c1558fa313f6267c4d58129084a1d5c1a2815d111e225444b87d70b7e16f41c98368842b06240138639042a089e3e089c4842b478c24184b9243a3ffc90d81290a7a085411381d313f9089e63d865519a5085663b8655199d074e2418489090e183c0e94209890a121c2ab88870cad00ae22a802a840f15b44fb41f38c9e0042035c06b0faa426a0f2c4550056437a0f1c0c70e4e2b3c3b781890912121424389ef0c7e16f444e87d318d215820d0c7bd137d06260f985e103120684904890a8363120c2448487040d06860f9920903e641cc39381b116c21dbc10489010313078c10a81a10c36120c244818903c908560f981a10bc204bc8c0899c83cb07940f185e103e641cc39381b1111227b424284870ab6190c0649131127107960f185e103e642ac50290730e4e06140d881a1091212142438b8b1112155c4f641e383c619040d0861b030a07cc2418489090a42ac5b0876f0b7a054c44c87931122165c8c0812f134d078e0d881f303c607cc53080c9034212140d88487145e052c272861b090612245b0876f0b8622644488597025e46044cb41e3a0e62d84393876f041224d20d8c5630362183440f41b18bc217a40d889d30ac607cc8558b61103e275c3b786290f2623e40c281e502a506c62b1881f0c5218940d8862703e6078c10a863f0aca27a45b087930ede054a10ac6250ade27620f1c5e113be15944f641b1830a23ec2b281e2834306c44e285e5034108262448485090e18fc2ab83ef0b79054e244848502a506868558b610ede482448281a108ae06148c0899b14021e4c2f089f9091212143928753041224dc3208152841317a4323848503d23e3c4d48ca1078e3d920a8c6590c52437c200818b20e616c40a842078c2e14842a1859684071dfc2ca41f3836227120f1c1851201064e2448485032506c60f181b113c907ae1d986e483d344c418382fc83cf486c90f41e38c4a191c0f384650bd2120c3de865d13e6284c1ab921b122607540f189432262118c06385e5194243d409d846c83cf17a44ea41e58c7e273a0f1c56b03c505b64a3816d13ed078e224816d81a605b20a9c15321e1072e0e58426836317a428881c10361074e8c88596838315e490f41bd8bba12a20dcc46101b506c63de8a1283471d540cd41a18c42186c500419382a622642df41899122165a0c1c43f01b505b624284870c8640bc6014169890a121c2b4855882c33b742fb415d8b3617b42ce415782ae03540688aa082af2ce40698a7481830b0c0604153890e12243f1414588b248a200dc07111ad005600a801a8277189c09c87a90f46100c21c86ab219a2b1209cc53307a904863cc83530ea61c94758411d887e1b12008c457086618c4008411b88163fc202dc2e700b6084a008c01103cd045600881e8820f004411540ef80220922073c01117e903960088b9481bb004450a40db80222b0a05dc01116e902d6008890c812b004417c4087802228da041c011017501de00880b480db00444ad406780220572031c0111289018600880da80bb004448740558022241a029c01111cd013e0088802807f0044407403d80221eca01bc0110d0900960088024806b017c8aa402fa3121e9a015c5f903850066324922c8023004400c8182802300448638052803f3bac00f8f33046e35f200fc2510472351200dc01b1b390056248801b0a35004600c818300221a0c00a8a0700560e0c3248a2f1f8205848978b60802b075c0158910802300640c180190ce20044341801f002a10b4218842f05721d9448880bd12ea029c6d34015803219fc33c86710d0606840c6840f005e0ccc1c8825b002900be0c5867f0ce200440f1801f0e3a02f44ba8443182100ae0c58431034100a623082a6802b30c47f740138c621eaa003c1ff12f100161458041050900060098ed900da004c76c802b1d7e000426b81ea8003004c76c806d002601740158001002a140c0028ea31a5e001c01488bf220e0152014c01300560014751804f1d7e001c8428ed8802b0004697802b1d7e00bc00a8ec900b2001c04180131db2005476486b900563afc003910700790056271805c800b000469781f3000a3a4c00380011a5e00ac75f802f005203cc6f5806f00263b6445e901318b6144440a81e5191e005457f8bab1b523a1404b90bb008e038422f80db217e0304185843b082e048408e80319232070a00ac0930ac6001474980011a5e00ac75f802f005203cc6f580131db222f48098c5b164a22ec84a805d191a32440188edf0d6a005430b8b03160e154c2a8858101fe46fa018c6d5062a4592014c00700263b640158ebf000234bc02e868d0dc21ae476484e303e500160008d2f00ba04347688005002b138c7644005800234bc0098ed900563afc0038c8d1922230c0098ed9000e021a000c05d002a000404980291d46001474980311d0a01040f180131db21aec003802b1d7e168c073885b1b523b246f5809707fe0b5c035910521ba) (ReplayFast.packedGroup 6 0x83c09582151626296c20c843916d602bc2f28bd2815f0f4447580af0ffa0fd46094209816200fc0f38226807f089c0588ba9178a2f3428385690412296c05484210c3e20043fe87e9110a217c4d6852316821bfc3138647037248943d18439087a1ccc3988b6b162600fc1e888ed17a60fd40574209887e06e41048250838317a40e042519e22478c12a922104a109561e8922316d509468f091d9243a2bb40be8e9483e3083c05841ef905a106c22382911fba28320d6c1ef03e206b20fdc14b03f509363a181230b19092e38a870f006d04865a08a5b178a04845544227804e1f045d440b197ba02c41138247842a0c8485b8246842b0854589422781620c84863822684930d141e380ae848f2b941948b12848b2d041918b1284832d041928ae484670ebc3a286d88063056409a8030842b0cac5d4420996820c9c5d441e5a00e1e0a090c1d10ae2174a058cbdd0466089c1048453016207940908fad0bca08540e48aa88243179419a903315522dac5728bd3024207241e980af07c20d145c2412195522dac57281c9024108fe3369054847b2f9c85d4233844e07941048649045b114c2f8822b994211fa104c22703ca08ac8398b61230217a4368873501c606242f2866b200e082439286e507c238d43c88e1a8457089c11581e4822710bc19b811284571154324907321c62d82058c1e5044e02c452d422981c6388200cc0190bd215e2113c7bd175108563928ea104131d4c3a88b6682a718f40a941b1a3e6182a0d6c1ad036106260c48a7101aa2a72103d1592465080e15e82c9082d07963dd8bda82430f4c09041e38cea19ec39a8bfa83a72f346018aa88013002440941bb886a0e1c19f82de8057247450d4009805600220d8c02b0ccd06b601587ca834b1bfc5f64015802a124206bc32301ad064e3f3881c831303440698b3482db40747808fa680c3018481841699782271a0aec56d1799054e31d8a9c82a3118c0c6843308f2273487591ab159d02c66e484010c52062c323907316c2207c2d8815123ea182a055c45f15b6070c0ac8060810710f406d406d8c921154219848a80d71b5c0ae40518c96160c31687a30f521d742018409020e1be43db402b815600ac0eb89f300d61c9c01580ab0c2a18ec028406b80d605a4055802b00da115c23c8163020e039c3b78943140626bc0e680b080db02ac01581d7032605a483881630bf2192c803920b00da1bfc38680ab005627944f9886112ed01ae0c98169031200ac05586150906121c0b68083153e24fc2fc86ff20e2147c393887f202a01aa041c66b032619a40b48433010602ac4fe802b030a120c02a86ab1346054c097865303a6314c0be8a84832702ac3dd8a12831327cc2b680aa82db05a405589e50f76284c21986310e261ea20b4c22701550586316803f0f45057680f84c300e21a2a058c0ab0c72122424280b082a700ac24481a2828318b43d387a3080a1c4c386805d01ce1614031411d8b121d1a05ac08902b6021401240b1829e2f9483685c4805700ac055c189141100ae05a8a130056244c31a8115044d00ae0158a0280d727cc24284870c76155a028c56d041100ae489806b0056047402891e1016101460c489e1091212140289015112e27bc31f81690b7e032406980d5029624f482b898680a318d4241848710fe223c0a080ab00a105060c48483091204a40a0859713f50476035802b02ba487431c802b090612242428129028202c44ee8597111e224444b88af0b7e052c0a9865703b207444da893110560474830415d80d618e401584830912121424385710c2248740948141027e3ffc0518521036221fc44188851336225c42183f107fa06ec78887490f0e0da2055c189014602ac0d6843b12e5054e2b689d8805700ac05ac1890f76009a015c1890906122424289e9141e15c431c8611016a04a40a08a010b2e06c44478891014602ac44b88af12fa16fc32b843b029607640e881ab139600ac4a340b58312283c30886390ae2120c24380b514ba272c0ec8657115e220429080ab12fa10ec0d240b58312283c30886390ae2120c2448485090e028c290887f1102225c45785bf0cae052c0ec81d1139607944a340b1831202c44fd861713c102c6307861113b90146028852480d708540ae806b016212e43df89c4816302c40d7806b097205744e581d1089227dc2b6816c816301ac05a80b1128d02d603584b902ba02c43df8928816302dc058902680d7057431c8153016a18cc0358937016e1efc4dd900b016302c4033913a80d7057431c8153016a184c31c86330906122424284870a6e02dc3df819300d6264c49290df201604a405881e3132d01ae30986390b6a120c2448485084a05843ab86550b2a224c46f879d0dfe1c946778ce719b614d42938c4100d6309c07e8c048327184c2418485032605843ab8c7718fa322435591d08327120c244899321be04a44cb85970ada24aa05ac633128e280429b8fa9016e269c4be81931362080c4e581d906560f0c877885d08c602d441a884706ce2632101c0b70c1e18cc2418489090a121c86f900b025202c44fb81e38b2e019c2b6888f20c2405406485588327183c2418489090a121c91889f7019215b42ac88890fa6224445885970cae04a40ec90df1395054e0ae81931402074430781870c72054c1fc81e3115a)))) (q (q (q (ReplayFast.packedGroup 6 0x46040d941bb829e0dba060c3dd068e10e40c5813f051e0d0c1bf9093013203020d9c7c1164d004600887c116363dbc5934169911648ca008c0110056031c56786d118aa46da008c1690f8206ec14d896f0c9e031c898814103de1c9c06480b1083218e4008836906f610a40eb81b306050bae3dd8b6e80230a6c008836906f610a4175437b8f7628ea14dcaf3146610a45a641bb82d21f0404e820f03750a663a88a34851705d4145406b80d644f45fd41698532305421a81688533118c90287c10c9e118c62e8a47173e10a4580416988c606340638acf0f061b4414d816881430a6405042fd8ada2d8a170c56d14a50b762b682fc83df063423180c7159e44c40f7913a824f10140934285801e002c0b542258882105a0f7d0eb07c90676178907a806f1b4401b41978bfa180c1bd896082c30f541704151880a27020a0c1512261047608e81410e1a1c4c3ac806301cd017631883dd068e01743e48a2706fa0b7202ec43908c21d7c02e41438a5e46a40a1411d90ae05040b0875d01df1ccc07340e58a1a009206ec7fd033a065c2f781ee812b02543868713050a03943ad811c812b18c43e48857012a1d7c39980ee80bb1d6c02e806320b21bf4112805480bb18c406e86fd00b90df6386871300b90dee06e87b4809710fc31a91e7009505be8d1906d02dd050e2119118827b04f4402852e826f04dc0a18024834716040d1437983fe00921bbc7b70f6a474c36887830efa172437c43758872036a1b9c43d03710b8671b82e086df11343b88cec86db1eec52f436b96e612cc5b843698f762d921b3cb0117e22e7a0bcc2bd02f10d6e368816886ab0a7418943518f822e5a1a4c7c1148d0cc63e08b9e860f1f0458041ed83da0c1a096c0c3025909a63e98268865f29b43818aae84d3034c134431388b242ba137c63523c62d7413743118f822a4a183c7551d050c0e3dd8b0c86032c441248afc85fb18ec32b42fb8f762c5a175c7bb15f50ba631a811485cf0b9c1758e0f05d2381217cd03b1b410b9e7a78f2f05ce38ba120c1d1048108ee01c91b281ff03fc11d42698ace09a2057c459015d0bbe21a91ce85db1a747fb41ab8356333216fc1cf193d0486015812085bb11641ed41b583a206d216bc1c913110b2e30a8bfe80ef10fc03b426f887201543d3423b964e0c8c58040ff864e0cac578405b81fe3482025c20b0096011c14740518476016a015c0511ce200aa017d1e30c6a00ba125c5350d6100ae2f1802a842b15b43dd8bd0805701440158357042a19442be826f05aa25bc071821f01a2378a015c051005647f2017c02f049509a631d8f9680570b2c02880e308aa19340c68b37085e0b0c73587b50eee1bcc1348455031a10bc23d8c57005508e66f78e110472380216ac7bb168d0b2e02882150ca215ec12c8bcf02ae378a162c7bb17b10b0e3c1922a857f1eec57542b380061af437f925e85531d5455342a78d3a42b213bc411024e20ea130ce191e7603cc6ad405b85ce0e3c197805a84bb0a2c1d9825b851609dc14142439bd23a840798d2c846b127c11a8243197108d673f82351d1d093e03c825b049e08d4796425b9ece08e4791408f84b60aa2020c29719ca023c0208cb0848318f440380c483771eec5aa405180a20d5c0d5c7c1057d014610a865103561f0413082bf0c5a0144177870f0e2a041c230857b056506ae10a865104b215ec3e082bf0c9606ac66e824103760acc64083952449090615f874104b2062c10791e3054e09720d5c7c11cd60afc10a82c3048210f4325818b0c6a478c30583b9035506ee0c680c7072a06ea0d2c885034a1e92104c15704110976549825d05710b0e5a98ba5148e09245bb42bf8f762eba12ec63d100d06ee0c68435018e2b3c898846317fa1ddc30090bf14360a6c37982e104ba06ea15ccb27018a2a4a159c0e301aa378a13dc56d173d035606a827b1519035606980d514dd0aa621a8fd0854f192c3878715072a039472f42a18bf618120ddc36f03750a56193832d157d0a1e1938a30812b18c404a41998c2a061431d86b70152141c0cc83f30b222192142c06301dd09ee0688b22848310f42fd85890f4e09043d442778d461b9213ac327167909be2b685731765095612a80b3004909a63b9826906a22ed407242698cd219b433583512111098e8738b550ea22d3a130c571172d0976208836c84b71c5c388803684ab095401242598ada15c45df42579aee114461a8f7084ab20ec0504251a0520c1c7fc42418e2a1da210acc15042a089e0eb81d11439085660a821503a241e410fc7bb155d085660a81d903a22a4a090c03f1ce207c401f821508ae2bbc05883570482048210acacf018e1b4401f8455031a02c42198c55139a48548218745210e24fa104c0e31bc507c6058803f03d33c4431a920b0d4a12e47e587690e7a487421982ab06e2402c0c581d308a611f401782ff02c5074e8a888328383087c143415d82ba2f6a01fc03f03822ea40e78aa8838300fc0f881d3044e02c40e085e9042a3e3c5c6921f159e031c898913b03d217945f086d121ea05d409d87fe8383089c0e080b083a7075452d41c186ae0702057c21b07c61f9201fc0b1007e2ea40578aa90892074c4048faf0ffa21741048a5b083e0d5c10a8b1308e223ac1e88bd320fe2daa057cba9007e02c4113862705de) (ReplayFast.packedGroup 6 0x74402583510c22017422480670692030404a8a8b060e06dc0904067889200f420f82d70661017601e804b06a2184432881ab00560bbc0d7805d03163c448f1813f0ebe0a3c04a806705a20b1c12081b308c20e5418e40958ca200f40d5802b05de3c443ad91e303160d4421c82a3054a09bc0658b5d03660a7c65189c711c5017601e8651035600ac177907f174a012c1a886110872074431e83490152017403381210482195c0d988ad115e118414b8faf0ffa2204059831317ca06645b9405d8ca20744151812c80971f04328803d035600ac177835720fe074431e8ba50c1e019c0b48349027e0a3c05181b50366025402e803f0096195a033c307007b115c902803c809722b44578faf0ffa2f940d4923315f900f601e842f009600ac5409047002100f601e804b00560504540404b80ce39c401e81e9009600ac51c82fd0c7a05a2033c03d005606cc033835716be15c4308824080cf115c01e843300cd012e0158af8807b00ac175402f8c222bd461082dc805700bc328802b0356083c01e834903ae048430a830724661ff445782dd066100f631c802b0ca206ac017820f069218540eb803d06ae0d442b8894d06b100f631c802b0ca206ac017820f013a0d22017c651005606ac0628f1123c61a9401e8461005e041c01f402f807a1184328802b0356031478891e30d4a0c440e883530f820e745bb804b052e1c3c077802e809709ec32881ab23c61bfc18881d10c7a012c1a8861118460d9a025c3070ca206ac02583110662034c2308f1123c61a9421f818b023a0df43b488e3015e416c1a08cc115a643ac1868329047100f601580c9007e048473580ff067a0c443e0803d164e034414d40c980560c4432881ab01920d5c1a885710c221f041208b268193194401581ab018a478c18881d10f820e7418382b9164e2ddc152880d01a2113c1a8883906fa0c0c39387f2818b00ac1a486510622074431e81ab018a0d5c1a8825906b21ff445782ca818b18f404ec7c104f605a4183403d8622061c3e08b77060e0ae409b8b2680570d4c22b803d031a027456780c70da2031489d9131033e03242198a85242a07bc20b88730056417449f40c983ae0db2062c03d0192031406781210281033e01e80c903e610cc56780c70da2063422b85b5200e2f843be873d0e8a24fc20b871f05824852064c03d0192033c17d842f06664302067c03d06a602741b6861524661ff445787bb05ba2f42064c353007a02741b68acf018e1b44393864f031a115c16a80c5177222ac06482fb005610bc5f0877d0e8a044c7948417218e0afc6608173057a1072064c44b068a108c0c29233014e0a4419187fb100229fc41a88310bea1e543cb830305e60adc06480cd019e077c108868b035a052c08c40c598aa00f6062803d01ae41e411340d7807a39c4062803d06ae194412c857b041100f622b80c5016610cc1a9803d242a483c11386351e22478c7d18fff0d4a0dc420b86f720fa0bfc0b1873d09721da201ec0c5023600f40f48a1c807b00f408d80c503520e7406b8a5b14a604548fe8fdb0c621c9c406826914a1039e22b806681af0ba40f8403d807a046c0628353241a194417080e70af6294406182f8807b046c01e920d143900f6071811b018a055c22b80b308660d4c32880d70e4e41c40b185f90ef22a7c905803d06fa1f7437b82590af643642398e190b5e0cec3c88dd11c560d74139807881af035c9068a2c81af483452980d71461046e08d8a6d24661ff4457861505ba2a8208dc0c50c7a046c31e8147029204543168631060209640b44147873a2da40a34149979a2e1458982071fb5051e31e839d02d22bf208dc147018a0d4c07386510af60964735861506a6046c0a48169162505260d181691621046e7358457016610cc3168a9f24161d743ac8b5d125a1034031816304660e8408d831b0292032419083a506ca23441278ab681cf115c05984330c6241ac08e87130e1a2a7c3b480e720b60bfc90a4147828e03141a981ed02ba054c0e68a6d17d205a20aec6150ca206240ae41ed88ae04548fe862d05861f74379893e82bb09140ae88d1162507361ce8b21039a2bf20a3c0c508664854233833a818b051c22b821f03a2048431e8215018a3bf419983e120322ee41b681ed17c9031610a821f03a218f432882d501c6031406881ed06da3ea462f41ed9f5e22b4165414785f6087c0e8845706a60da41b684310972019c9088725058a0afc0a381ec86d30bec10f863d042a05a20d3c7670fea069a177c7c116a50b3e0b89024837f40dc1678071037d057e3c98757232504de227815e803b007409b410799461cc4083413787d204dc17741cd839a0dea18ac3dd06d108de016823682c340740b0402f887600ba0cbc315240502ce2048196814302cc050419983ae0662017c18b005d08ce2088232870713bc29841a181a6157a01cc44714ed002601c81dd001214520afc34514a9049e0af900480cf450423d40619ed20abc79d4031816e00c40ac806100cd00c622f81a1038604d401885ff024d050e1a283c702850dfe39e866486f7081c5f5436f8ea2290a1b4c347044604dc1aac19106a90d0e0ba913a843b087414441538c72054a11bc057046e3034109416982d20b2a18ac315176230b2181c32321c10a6e0718c3a836f053c0db41b39636)) (q (ReplayFast.packedGroup 6 0x2f1406780bb0022488c5288b9703aa035c5bf80e517861ef42138bc91536118c1ba40d7819e02ec008845d06ea035a073c5e1019d02ee06783530176119407380af03aa294205dc0cf0bc2033c5cb80bb2412294205dc0cf172e33f406780bb16fe3e3c54d8bc50392068a05dcbc501de2a6c05d8a51028603945e140ef873a2f54426889f23462f0c25c81c914a1039e00880cf08ca02bc52880e715363e3c5bf80e504922f0a073c0e707a2106c224847110ba3ebc6018bbe81cf033c195832716162ccc230808301ad03962f280ce81af1ef45e440d18c4e2d5a064cf3520e503160139073066a42ac5a38335066e2bc43cc8457158a48244118a310022474c3c180a70cd61d943a980c9018a369a064c1c9139a29d2062c3370186189424083350c8e0c8432e8dfb0ac6115c7d98b4715e228c40538157032503061978a9a815b28b478a8a50800702b40aa84150812000c37f9266817702ec013406d89f2010c8bb40118022030454080d116de00c40368b528063119406280311471031600880c9002203045408f8f169603445b783cb018a19242da877103aa00045f08463243e44ec06385e902ea32842eb86d116b204ec37282f081a300440608a811f1e19243de8b5312de1154650847f16c241cc2f881e4819702ec05740c58bca0042060c0cb1472072400880c901822d4c0658a390022191c06288090ffa10845af8d37019628e440487fd08422d7c40587d1101a1f4c00886470aee2d8c5ac80d301a21c9c2a0848d0ede2d2c0a78338818b03040628b5281a320343e981a116c500460088b6c819f00445e340c180222db4839872721562dbc5b080c115f210bc73891d30f5903065b18011019628e431080c1100222143fd90151f5e2db432380d31fb618745a58b5f0ef618945b5865d0abe15dc5ac40cb819600645b540cb802217845b640c98bc22daa062c2df16c503060e48f84816f00a40d540b380222eb40e48a49015f18a47e5803081471184562405b84b61bb202cce9500b6366a02ace0901e23522022c055014500b66908e7704623a241418289008a3a9402c802d01663772016ce771a4200b40578ea8805b004401684cf1e1e21d443b8101102a21546cd8049012e2ae4756869521220a8c86885110ae901666908e771d120a0c14480451d4a08c40598ddd00b202bc1848ea90a963aba059c0f501d23aa48e28d9a815f13c482680ae80b3348430080e300b2366c0808ea909e22294057405984324352022c059005a08c426580b3008a2ad2059c231016642543638b030a2215a475484fb0af102ce2658059005a467a057ce771d5a1a540ee91c51b360fdc0fa8813015e3ac435086e512ca1b2c75780010de21ce435f40afa38a366c0fa8817118a1a5448f8fbd0b56144436481e11d5e1e6438540ab815629f43a88a8281571d4c15440a39aaa384c0788242806300640f885e1006102761e38b4c806300c40d540958a6a407203bc26101f60434687406780ce2b8c3a98ac680cf1d443aa8ac880bb043c6e04055821203dc688404f9c123cec07c8e94807b00640f880398bc2009a00cc0192446009a00cc027241200e401880190f7a2dba01cc01916a500c601c8026805719240554019804e482401880270c5200ac2da818b0072191c2308ac50052197400c85e9200e2f847c187330af2021c3728fa9016e14ac286852704163e9c09a817b02fa009410e803d00972bac3de8ad2807b0f4c0ce876c8063009c2f2802b004e00c439286290b6a062c32388f1005219742f487750af2018c7d480b7007a1bb40d3804b1f4e0e5c09a817d080a47cc11180e50c15012e29c824a807b02dc32386290316056c1f1803d0c1614ac286839700960092018c459031610fc8f0921d247a3c448f181350d4a1da41a7905b053a00940be8222803300c400c404b880a088a01ec15b04360f8c1e2858c8057009c904803d0f7a009c911802b16a500f6013922300722dbc015c02b004e16d489d815908c644c431486490316315c60b9027013e182c8f981e30b1900ae01587bd004e4824593802724122a4c0139209004e1794068802700561e641a982630e4a00f407f833d223500f60688ba50c5210ec7d18129009e005c3238641030e16d40c585810c3205bc0af8b870a0a06c4478402b805600f45a3402b807a2abc025841b007a0c9c01581cf17d63ebc42e91468097012c02a8fa90862039a02ac01100960d4c02a8bad152a2ca40688fa901fe0cf42f282630e4a446a02ac04b03ce009a025c04b08620aac02a8011097248245568b4517ae2e24068816e80ab012c21882ab03163c448f18fff243a0dc40e9404b80220d4c01e8bad152a2ca45cc80d10bca17a48738ba70e4a2e440b68495045100f6013835300733ffc8f08f1123c61a9431a818b0c8e487c91a87dd0ed201dc39f85b10a81009e0088026800f0a5c21a8509000e0b62017c43507ba0d5418a83472292088c1bc402b889200e2008c05d005e012c01e802b0ca206ac17783110692076421c8011018e04ac30a841f06621cc439983510d6e015405481a5100100be017805d809600f432881ab041e0c42017c04b007a00ac32881ab05de0c441a484390022031c09581d70e621ccc1a8805501521e9437f802f007a2e7a025c03d009615b4198404b8ca200f40d5802b05de) (ReplayFast.packedGroup 6 0x11bc095405988c22b1481c9001213e06c2003c72501f201748508ece800b009c7c780050642001c01588ab008f118c32485e90686328412e402b852a0482003c0050642001c85b802b15e20ca455f402b86460c9455b400788aa0c840884005804e001c19085e900b2117c0158649008e001202cc8e915b500166508004808f117c32482bb1f1e0ecc02386e48043008419683291601011e5f080a2800f17a40e2845f0576011c05c806b007e1bb4003812700432adc1958ad2800f1bb40e2845f0576011c7c7806b15b6065c06c8649038600ac0658321052e020c60f8021000e023c66f80490af2008a010c6ed007e02e419083ed0bca05d40ce802100b21604033840703360f445104047816239c402340b18bd2117c15d8321202e02c47d68649019606fc09e8ca11df904f63768127002228940d185e515c1049e1948b0f0282034c761405980b2348204ec09d1d72053c761409d82b200c475a407b9b3e05646d1405980f601647538049029e3a92023c1c5173a192409e85e9206e189422f81c300562b6c7c780cb02060424190824702d202e4044817702e2049c0fe80471a0a340c0698469013a0daa093c45f031a0a0c086828d061619b42cf9025024e08920b4c3210c92117c115413d8196030c324845f03860c842f481750af2041205cc0b902d2067a05cc1690242043c08180f70642060c01381c515b62e7406c802b007e04f45698a47173e0ca431f8b01052e001c21a81ff01720b6c05d86ff0c3e141c5f6887f202a15642f480d2827b04840c18b9d007e009c0818011148e04f42f2819c833f0cb40ea8a248307060c09581d5143906765d2832d15c1042e295850e81eb1a7c7fb401b803601b62f480268037006c77b806d00f2054c0a180f480db042c778806d00363bdc29a8dab1cea03f4699817f2269042e00d8ef70062052c07acd331de605fc085406d80da34cc0bf801b1dee03d4778814b1de6042e1df878881eb01b4699817f1dde006c77b91170f1e3be2036c01b1dee056401881431de63bc403c891f1df2006c77b87810341006e07a8d33004e17940368ef102f6393c0ba8e69022e05fc777850100363bcc376823104da3b8c0ed854910423bec82586cb04763ef477c40f581ea01e400d8ef309f6053c77891c51b5603f473a40f5821639d200dc4e91bf234cc07a807902be006c8bd8ef08333002c8bb40f59bf234cc7df81991bdd006e1188f071cd213a46fc819f04d63b8c0ce8efb006a209487983991a66057c07a8ef11bde1ca400d81c71c9d06860988efa833f40a4141419d89d204c207ac28101ea34ca0ccc0f11ce9064e6bf8f9302aa3e320c7c4c1004500be22c802e806f1cf401b418b885e0aaa0c4cb61004d061e1ad87b6830b191c013416d839205b2059c1c9039e0dbc0594183839e04aa0b9ca8d03aa28620b7c14114d105b60ea8a8e82d302bc013412182422b4a018c4d700610206040803080ff01fc01841638ade00c20afc4d500610576269803082b313440184155899e00c20a9c4cd0061053e2658030829713240184149898e00c20a3c4b50061050e26c803082831b7c018412989ea04a200ec017003904fe2ea824c80db1a8403640d181a2009a09bc01111422c0209ac17f1bba3ef43c68de8825b00fc90580b08257291c0e48a92825317941174077850e291a027c077009d04861968325164d047691a903482371bb40114015802a02ea08cc627004d037613c86ec81a712cc01840539776014c6d682af1b79014e15682b11e09008e2818023006100be0c7802e806300c40298b8e815342ac01340a78bb6009a029c039004e014c7c7907b07c211fc90780a706a617945b090730e4a0bd43bc8eb10f223b5c37686e5066a312a029c0a7004e2dec2f290ab00a629340588143176d029e8c08b5880a7014c0188b8e80a74824013403188ca009c0579219149a014c053811d004e11941ab80d3007e046c22386b3160a02a4404885f17d623b454c83d108c60dd401840d3814e2cb41938e6b16f60f2c0538fc7149a107c08e847110be02a60298357160a1ff408e80dd11d600c483f8bb680a702a40298a4d004e2a642318293243102a608c80ba80a704845bd80a70176014c069842110021fa4054811d064e33d45d94053804e014c053811d004e119422e837500621acc5968b0507a20f7a090c41f023a11141e5811b064e11c442f87fd084202ea08dc0a71659034e3de8b2e814f118401380a703064862053ca4d014e2ef4013846106ea2d64090811b089204741e888ed10ba3ebc16f8bb2814f04a42b1811b0242047419580a70326034c5d941298f7a009c90f8bbc82371184013864702420a8c08e87b50ede2a647f487bd177a0dd408d8b5882432c14013846101064862047c2970a120d2c047411d804e119405781d51499046e7c78b7b03f644ea08cc465004e04640578a4c8233112420f82d7176504561eb8380822701cc612821711c647ba07cc0f9002103760c2841b014e0372086c28d23920a0a083ca1d14b6420c0d441018eaa296207cc7530eaa2f62077cd9701d23472016c02d1d4d039e27590f681af0c3c025402381ae095c228802281cb0eb416940d784ae035c26a84c71ae1035e6b484cf1ee5033e098901b0a81004e8d784a91f76004a05dc0cf0176460400840cf81ce))) (q (q (ReplayFast.packedGroup 6 0x164c0b340058dc600140088c4b02622d6c46c401191b21734098854c800b0334371828104fa009c32d859f000a196462587b7081e182c2a0848d0021033601380a307c6014e2f08be0800b1a8c350869d0d3e19ac01582a7000a352c74b80fd1b6500160028053029e3a6407e8db480a7332458b40058036014c0a780048197353c0a78f48817f3e1c0a78d78817b349c0a78ec0817315040518c4a8163348c0aa8eb48143009c34e85630d421b8c0b180bb0c4a44aa04ec09d029205546b5409d9eea057c6b9409b9a460574694409982be3ae2003c0071f1235ec0a78f7c80eb116446e807521ad02462f486470b4e117416781ea811f3e643c88f6c81073e440af8d7c80ef05740188d7880d7406c7c187b880c7040451d405f81ce008202ec07910a600ec6b34007800e3ddc0aa8d6c800f057c003405b82b2349a02ccd611ed605547b14051830e1ed200ac0151a4d008601080511d720524761405182ba054c75a40459d4e3a940a58eaa807f011412140219d823adc0a58eca802317245f040059a020ad46a9400380da009c001832108fe178400c801100061794002832107c205fc1f5907316c2431432380210da22f8480384090cb6418c04385b1077a0bdc4fa91770011006600c81f08023000c190816501ee042400185e10bca0014190803f0dda010423f83c107c205f41f38d1714ae00440978106808305bc0a081c9144900fe0018321216d000e0028027015e0174001402b8136042a00acecb00623ada004c09d0055001e6ba81491af5000e0038003064200541f4800900b203fc0fc8b7904020432004c0270bc2002401f8007002a0fa456280a30a82102c07f86c91f7a2aea01fcbe11fed0026003801507d2009c05785e10bca000c002832116f2002407f4015804e178401f80af0bca001c001832100a201640204009801204141cd805b185e0702004c0a3002a2f84098805f012a00248bb405f813a293c00e405b820a0e6c2408f9d031d01661f1821b15ba016c36586c9028901460088077034609d45d24041804e178401f80af0bca00140088041154a0e745c14041834606a41ce8a1c805f37840ac8de48057348c694814b1a49001e05c80068043191c082839b0cba189411e40078056008400380d1009500ae00180810dda05046944021804e02bc2f085e5000e000c010802b010234b2015c011004200fc0ce8475144900860ce87550021001e0038026802b028c1bf8028800f001c010400985ee0ef2003c5e5000e1c9421e81b90055001e01584350bc21794017846101b60052001c0030012008401584350642001a004c0030172009c2f28003000a0024392804100a23f846f4405181f603b47678da7012a128c376801c8083019c1968262803b3af4763814b1dad0026001802b004e000c1b98020800f11840204003804e0224042817f02ea05ec19085e50bc202bc01f8003000e196c32c801d00b2018c1598051001203b46f083bf029a0492004c23100d6444c0a682791d16390c7318ea71b3e39ec02f8117017e0244004406b80d641bc6cd406b817e0fec04d81b1000201ac169860a80d71e1c753405186420acc0a5806b01da01446d18e65017e0fec2dd809b03620002028c0ed0462444c13c80511b26397472d80c305462aaa028c1470b76000417680511d5a3a245d18e7680a303b402880831c8e2e8c71d4083822e020a028cd951ce611ac06182a300a1020e00485150122033440991791f6e0c5c6cb406b829608c46e98dcb1bba379488982791bb2375c8228fb90a29018e02c8003000e007432c865b0bc200fc05785e502fe05d40028ae700c6052c0358dd31bca16ec09a86cb000101ae069832100d6294c55081571796072c6b78b8080d7034c06a8b9b151a35bc2c081bb06d5018e1908ea71bc231fc076846b1b3e03542958d6f0c16028c0148be10e86018a02cc0850006001c00e86590cb6178401f80af0bca02240bf817502f60164573806b01a63ad46f0853501da367a035c65b00d603b46ee8ddf222e2ac455e846b0f460e141318de880d7196c03591170a6a2ac455e87a3070a03e46d3406b9d4a11ac5cf405986420acc33e8ddf1cc203b46ce80bf07f6026c30580e523e6302a00ec5e1007e02bc2f2817f02f6001402c8ae7003901660698012803b040c07b8dcf1c2e11bc00e8d8b012a387200ec059003a05b202cca43003b164c3c387911c4e38a407a8e24802705cc0e7806a800f000c2f0803f015e02140bf8005206e001c07b810f1c32020c71140078642000c43185e502fe05d40bd805901fe004c04c80a1243e0c8400e808f000e0b8c7d5401d81ba07e439280b0802703fc1908863015e0224042802522f2007400980dd017a487c39240bd9b1a02c625780f901f637a2009c321011e10f438c801305b60a8413b408f8e4a001a02cc32110c602bc2f085e5011205fc0ba817b1ade118490f80590632097c00a800680b30a7414b80bc802b0c7c0514007870a03e46f480fb1d9d000e2f085e5011202140bf80050642038c02c8003011e037c81c90bb213e0a741908647243e001c7ec80b10c161634336823f22ee151400a40b1a43e189433e87210029023e04280af000a043c081803f206e42ec6dd8db90107034c234817300d707245204059800a02142f285e101c6196c32c805880bb) (ReplayFast.packedGroup 6 0x3e229806d00f215e4007842f06663bf40ca829702c2014c0bf811a801f1c84036857908a601e401c818500aa01ac03f8013001e0364015407f830a08b203bc40519b1018e02d81c90155016e03187530531005e74b8e9d02963a62008c05b002d001e0088006803f007c3c8878d0325016e03b815502863b0a00ac01500fe026a00bcec100b63b2a005c017001645dc254866d0a4e32fa018cc8318f2052c0188c7f01ce2fba04cc5f11155024e23f826502a2119a00fc01f01263d7c0a18f60812705640aa8f66810702e4004407f802a050c04c40779a52054c6924051949e34b2024c40b082600d60c28050803f356c6ac81531ab90046058814902be3492006c00f003e00340088079045e01643568049192e0182007c00d003e003c6b98d7902a635f2007c00f028605547c5400f9f2205647c3400d803e0ea401a807101aa0034007853500ee03f46de407782b203f46e1404d80ba01f48ea804d0b5a149c1c1860b0cda047c01c858c801f3b140ac8ed2801b017403e803900f2129c254866d0cd60034007822080e300fc00280b2806b017400f80351afa34ac6b9803d007204b40698a5302821e440ea8adf1abe0fac5cf403580e249bc01a40718006354a01acd5f000a1e1c0494033818a11fa00fc01f019e00cc01a8d7d02621e14049403595a200c4769805d00fa03c407e8e331b8601c406490ba8067033c00f80770105007e06f801f019e3dfa00fc0db1ad6037407080a707ae34ec34785d11a32173c04985c700fe1b741d491631a1240a40198d45003e00d4410881503ee0d4c3c08d8122520472070c0a10b5603846c040db81be036a070c131163d037e01c80790143028481b86690331037603c80390379036e75d803913ea03c470f40d581aa3dfc6b581591ee9035606a8031029635ca06cc4f70cf903567c5814f1af903460688e4480a740a402940d19c86052c72040cf8d9a00ea065c6070195033605980a323a5032e2d088688193063434581c300e227d422f872d0759030602c81911fcd009e8a18026808f011c01340bf95ce009a05ec129004d02e60678026816f032401340a38146009a059c541004d02be09d8026805300a401340ad945e009a052c8f1004d028692e8026813f2744013409d903e009a04bd0e9004d0246839802680ff1914013407d8cb2009a03cc5e5004d01be311802680cb192401340618cba009a02ec65b004d0166312802680af0aac23f866302a1001637680051fed013e02a86ed000a11847fb804f0f6101560f580050dd9014e14b82510631013e3648cf8808f17a42f286ee80230274008403f8d9200ee37680050dc900b675d8ed302963b12015c02b005a3e2c0a48f90805b05740a58f8680573dfc7ba81531ef5006e0b180ba802702b40e480c0800f02f475b40058d4602840098079000a1a8434e869f0dc61a1c11880272286006c133826d205200b40038011102e23143cd802b055e1c1c58b878d0de20a9c027813300b100ae0658f44803708c437180a1000a004c34e869f0d4601e4350866b0cd2191c05f80b9007e011c13f807d0076204c7db802b18962ff43db80e300360b9c07f83171e91011e05c86e3026202e4323869f0026001405086a30d421b8c118802d10263edc0158c4b091a014a01fcf230f1a3cc201dc23100763d647bd8f451efa0abc235835f026d00ee01d887900c246d47a882af1f2900b603c805d000e46d47ac8f5f029e356a015c2e504620c5c0988f5f0f1a3e2200dc4031ea9004e00286a10d3e1b8c2be85790c4a004c00d8047007e00b446c802b1c061e34703402b8cd601bc0788c6d01de00ac1d6402d805a019201fc2672052015c03f80f7007e1e3402a407f80fe347c74c814f1d2d01fe079803f0f1a348202bc0031a1a382c0a78e0c808f1a7c00d8013086e09b40238f1d1c0e03dc7484047800a004c00d843704da1e3478b8e0301ee3a2200dc6e3003610dc34e86a104da011a00dc6e30d3e015c33483890026001400d802d805a01be6a3878d1a8100b60a78f2b0f1a3c8200dc6e30afa1a7435085790c4a00b4052806f018e006a02bc6e300260014350869d0d3e015c032cf1f0f1a3c9a02bc57d228615e4312802d014a099c03780e108fe02da016c09f012e151a009c6e30afa1a7410686a11686004c21b802d008f15f42bc862500ca011c00d402d817217840028be1091a312c0ba8d6e802700b4371857d017215e43128b430262083405f869d0d3e001435186a10cd21a1c118825b016604b45f0838b091a312c17283090be2024402b80130f1a35d2009c6e301a602bc009405780fe03c402b821310422054066814f1c4246d46f940cd9bea03347134091812203440a78e7b019a3b1a068ce791d7a03361af8236816717842be40918f1a34b2016c6e30afa1784371857d041a000c05f80b90af218945a1809102621a7434f9143000a1a8c334812d17c21234625802d086e3ce479f8f4101a61e6c5e8402da286096c01685f1061202cc6af8d591ac61e6c0698aa3039e2e82059c0f1029e385a048c69d0d3e450c00286a11d4a3d7405785e10bca2f84059809118aa02aa05fc00520e6432c625401ba17640e42a3400580060012008c0bf1ef5001613e828101421a8c350869f0dc608c400d80051e8a3d440658f071cde00440be8e548023)) (q (ReplayFast.packedGroup 5 0x1e01c807900da01ac06c80e700e201b401e800f03060082000d13b0026005c000803900b201bc036805d01b2001a00bd13b001e000419f8039030a025c030925500f2004c00b87b1091a0efc5f0909d005d005e03c800f067e05fc1d8801b008a005c2358120805f01b40014019a276004a000d13b00720004009c00f007a060a000d13b011a02fc046817f00f201c400980b30002006c3c3804480270234009807100fa0174007817f02f601e4042808900322f84803909d008a000c19e8271005e07944b080250ed21e3400e40258cea162c04380250a1a15e2017c49b02f210d40244019811a004c038807d00f2117424680190036000e00180168037312c84e401982fe0214044808d001e0cf4132926b076e0d3412a857880270234073801300e20082009c07900d60362003c0070dda017a007c01908fe003c01c801302ea02dc0c580528027006c009806d0072020c03680050311006e00c847f0026003c036807900aa017403e8043003600ec376803f017a1ab439482670cea00cc29381810c02172c045860a803700e4007801b00f201b402a8139013e006403b80570e4a010c04a8013001e016c204804d03022b44071802e80b701e403680550272027c00c807700ae1c9402180950026003c01c847b0556103c02681810fda2b440174057885a0452017c05100f603a4017404380da0064007803902ea010c02b80b680ab01e4036801300d60152003c007019e005202ac0bd01b2037400840138026003c872401b98aa02da009c0a9003200f4007806d00f200e40c280910312115c8c0805523d211fc3928063081210bc19d801b00ba004c28580b723a6182c2e591f30126047c0c040138e42004c047401b80c2016400d872100263e52029c0930675006600783e1007202da007c039003202a4007404180fa14a2007c05308a60b9403680790072003c04d92050e4a00cc0338c5507c201dc03a822300b6417c020406785ca026c019807908a648143928e71001e014c036807f015a019c0bf896b00833f8407c80411d621e4476b404180da01046e280eb1c69019e03c806d007202e402dc72500ce14d402d809d0082371407e8d7e813b3b5c763815900a1016e392805a80cf1c940048063013900ce1f5803280b7016c03380ab01020724028409d813a002203fc07908a6026c90287251ce201f4029806d007205d40bb8ad108fe11ec19a8409031201fc0898be1050a08141c1830f0012019c04ec0411f1a3e040a78d7e8137003c035c0590139014e22982e500da00ec376803f0d9e03147f29210801f39c4007806d0036030c0158da1207602ea015c06d0af1) (q (ReplayFast.packedGroup 4 0x3603e8119027226e429380cb004d002e01c80790006001c0158c55159e063408c813f17c2401c0208027006e031a004cad10011001e003806d0af2003c001800b076a0292005c0790016001c000800302ee01b41eb800d002a0a3400780730a4e025403e805d007202640b583bb0246182a00ac00f0006085c0528112801f01e4036800b07ae0034007800302ee000414480d680170034003807d00ba002c0018177000201b400780090026063462a913108c6031c25083770be20a2c129804a801b001c03e806d009d001e035806d00e2002c0018177000201b403c8023008e001a005c00300da2b42003c725003d000e001800580da01c2001c06d007202e400c8003000201b403c800f00120f5c09c800d015e001404e80510f161e6c6418e7f009a0204722818100960d8c1f48b6e800b1aac3b188450199000e036800100f200e400c801101420052000c1750002000c0328b7c800701b400380010072005c02c801b00f205fc03e80130052000c84e8be100422a1c034883d0015000e01c87af00021cc4368800500fa05fc0bd807921ee00c4068802500060114007830505fe0d041ab804b046a080c16682c9204600b401a801d0f360d845b7402580b20224042802117c200943be4021816a056c8f980c08037028c00040178af2) (ReplayFast.packedGroup 1 0xa001c08c8003000201b4004806100ca2b44009801080130014003800300da000403c803900560034004800b0025)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30938 : (runProg 6 (evenMask 217) (s30938,get4 s30938 0) p30938).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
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
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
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
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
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
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6017 := (m.poolC false [3, 57] [12] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6089 := (m.poolC false [5, 57] [12] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 23] [60] 0 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [60] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 57] [12] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 57] [12] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [12] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6589 := (m.poolC false [34, 57] [12] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6617 := (m.poolC false [39, 57] [12] 0 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h56 h60 h64 h72 h76 h80 h103 h108 h120 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s30938 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3455,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z927,Z4667,Z927,Z927⟩,⟨(R u29 Z1483 29),Z6010,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2319 109),Z7095,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨(R u8 Z160 8),Z3672,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1035,(R (R Z5243 u56 56) u120 120),Z1035,Z1035⟩,⟨(R (R Z1658 u80 80) u128 128),(R Z6318 u80 80),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u113 Z2518 113),(R Z7406 u80 80),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u8 Z366 8),(R Z4159 u103 103),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1179,(R (R Z5460 u56 56) u120 120),Z1179,Z1179⟩,⟨(R u108 Z1864 108),Z6719,(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨Z2744,Z7523,Z2744,Z2744⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),Z4378,(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨Z1355,(R (R (R Z5683 u56 56) u103 103) u120 120),Z1355,Z1355⟩,⟨(R u45 Z2084 45),Z6875,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u60 Z3054 60),Z7756,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3500,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z971,Z5077,Z971,Z971⟩,⟨(R u29 Z1505 29),Z6078,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2339 45),Z7134,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z244,Z3733,Z244,Z244⟩,⟨Z1091,(R (R (R Z5288 u56 56) u103 103) u120 120),Z1091,Z1091⟩,⟨Z1750,Z6382,Z1750,Z1750⟩,⟨(R u113 Z2551 113),(R Z7431 u80 80),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z446 65),Z4198,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1201,(R (R Z5528 u56 56) u120 120),Z1201,Z1201⟩,⟨Z1946,(R Z6782 u80 80),Z1946,Z1946⟩,⟨(R Z2784 u120 120),Z7579,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z714,(R (R Z4454 u56 56) u120 120),Z714,Z714⟩,⟨Z1390,(R Z5730 u103 103),Z1390,Z1390⟩,⟨(R u108 Z2165 108),(R Z6938 u80 80),(R u108 Z2165 108),(R u108 Z2165 108)⟩,Z3202⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3564,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z997,(R Z5140 u103 103),Z997,Z997⟩,⟨Z1552,Z6134,Z1552,Z1552⟩,⟨(R u45 Z2395 45),(R Z7192 u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R Z296 u72 72),Z3800,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1125,Z5340,Z1125,Z1125⟩,⟨Z1815,Z6478,Z1815,Z1815⟩,⟨(R u49 Z2588 49),(R Z7453 u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u76 Z498 76),(R (R Z4238 u56 56) u120 120),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R (R Z1253 u72 72) u120 120),(R (R Z5573 u56 56) u120 120),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨Z1971,Z6807,Z1971,Z1971⟩,⟨(R u113 Z2928 113),Z7640,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z772 u80 80),Z4536,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1413,Z5797,Z1413,Z1413⟩,⟨(R Z2212 u44 44),Z7013,(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u64 (R u60 Z3283 60) 64)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3616,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1019,Z5193,Z1019,Z1019⟩,⟨(R u127 (R u93 Z1594 93) 127),(R Z6234 u80 80),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u49 Z2491 49),(R Z7297 u80 80),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3877,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1146,(R (R Z5399 u56 56) u120 120),Z1146,Z1146⟩,⟨Z1848,Z6578,Z1848,Z1848⟩,⟨(R Z2651 u56 56),(R Z7486 u80 80),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R u76 Z545 76),Z4316,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨Z1323,(R Z5627 u103 103),Z1323,Z1323⟩,⟨Z2003,Z6835,Z2003,Z2003⟩,⟨Z2991,Z7699,Z2991,Z2991⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4603,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u76 Z1445 76),Z5883,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u108 (R u76 Z2275 76) 108),(R Z7073 u80 80),(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,Z3363⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3462,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z933,(R (R Z4695 u56 56) u120 120),Z933,Z933⟩,⟨(R u93 Z1487 93),Z6022,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2326 109),Z7107,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u76 Z181 76),Z3682,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1039,Z5253,Z1039,Z1039⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6337 u80 80),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2523 49),(R Z7412 u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u8 Z370 8),Z4166,(R u8 Z370 8),(R u8 Z370 8)⟩,⟨Z1184,Z5476,Z1184,Z1184⟩,⟨(R u45 Z1886 45),Z6726,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R Z2757 u56 56),Z7541,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4404,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1359,Z5700,Z1359,Z1359⟩,⟨(R u109 Z2121 109),Z6889,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u60 Z3061 60),Z7773,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3506,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z984,Z5093,Z984,Z984⟩,⟨(R u29 Z1509 29),Z6090,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2359 109),Z7143,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R u8 Z262 8),Z3739,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨Z1102,(R (R Z5299 u56 56) u120 120),Z1102,Z1102⟩,⟨Z1760,Z6410,Z1760,Z1760⟩,⟨(R u113 Z2555 113),(R Z7436 u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z459,Z4211,Z459,Z459⟩,⟨(R u8 Z1213 8),Z5540,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z1953,(R Z6787 u80 80),Z1953,Z1953⟩,⟨Z2803,Z7597,Z2803,Z2803⟩⟩,⟨⟨(R Z720 u80 80),Z4487,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1395,(R (R Z5739 u56 56) u120 120),Z1395,Z1395⟩,⟨(R u108 Z2175 108),(R Z6944 u80 80),(R u108 Z2175 108),(R u108 Z2175 108)⟩,(R (R Z3208 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3575,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1001,Z5146,Z1001,Z1001⟩,⟨(R u29 Z1556 29),Z6154,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2412 109),(R Z7199 u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z300,Z3818,Z300,Z300⟩,⟨Z1132,Z5350,Z1132,Z1132⟩,⟨Z1821,Z6510,Z1821,Z1821⟩,⟨(R u113 Z2602 113),(R Z7459 u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z510,Z4254,Z510,Z510⟩,⟨(R u93 Z1286 93),Z5593,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1976,Z6818,Z1976,Z1976⟩,⟨Z2946,Z7652,Z2946,Z2946⟩⟩,⟨⟨(R u8 Z779 8),Z4546,(R u8 Z779 8),(R u8 Z779 8)⟩,⟨Z1418,(R (R Z5812 u56 56) u120 120),Z1418,Z1418⟩,⟨(R u108 Z2218 108),Z7029,(R u108 Z2218 108),(R u108 Z2218 108)⟩,Z3320⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3633,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1023,(R (R Z5204 u56 56) u120 120),Z1023,Z1023⟩,⟨Z1623,Z6274,Z1623,Z1623⟩,⟨(R u113 Z2506 113),Z7308,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u8 Z354 8),Z4126,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1155,Z5410,Z1155,Z1155⟩,⟨(R u108 Z1852 108),Z6606,(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R Z2677 u120 120),Z7495,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨Z557,Z4330,Z557,Z557⟩,⟨Z1330,Z5638,Z1330,Z1330⟩,⟨(R u8 Z2034 8),Z6842,(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨(R Z2996 u124 124),Z7707,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4615,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u76 Z1453 76),Z5958,(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨(R u108 (R u76 Z2286 76) 108),(R Z7079 u80 80),(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,Z3395⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3471,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z954,(R (R Z4714 u56 56) u120 120),Z954,Z954⟩,⟨(R u93 Z1493 93),(R Z6042 u80 80),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2331 45),Z7112,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z194,Z3708,Z194,Z194⟩,⟨(R u29 Z1044 29),Z5263,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6343 u80 80),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2527 49),(R Z7420 u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u8 Z374 8),(R (R Z4174 u56 56) u120 120),(R u8 Z374 8),(R u8 Z374 8)⟩,⟨Z1191,(R (R Z5490 u56 56) u120 120),Z1191,Z1191⟩,⟨Z1924,Z6745,Z1924,Z1924⟩,⟨Z2770,Z7552,Z2770,Z2770⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4426,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1369,Z5715,Z1369,Z1369⟩,⟨Z2145,Z6907,Z2145,Z2145⟩,⟨(R u64 (R u60 Z3070 60) 64),Z7803,(R u64 (R u60 Z3070 60) 64),(R u64 (R u60 Z3070 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3531,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z989,(R (R Z5111 u56 56) u120 120),Z989,Z989⟩,⟨(R u93 Z1529 93),(R Z6110 u80 80),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2363 109),Z7149,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z282,Z3761,Z282,Z282⟩,⟨Z1111,Z5313,Z1111,Z1111⟩,⟨Z1765,Z6430,Z1765,Z1765⟩,⟨Z2574,(R Z7441 u80 80),Z2574,Z2574⟩⟩,⟨⟨(R Z480 u12 12),Z4219,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1228,Z5554,Z1228,Z1228⟩,⟨Z1961,Z6793,Z1961,Z1961⟩,⟨(R u127 Z2828 127),Z7609,(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨Z729,Z4507,Z729,Z729⟩,⟨Z1402,(R Z5761 u103 103),Z1402,Z1402⟩,⟨Z2182,Z6971,Z2182,Z2182⟩,(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨⟨Z88,Z3589,Z88,Z88⟩,⟨Z1005,(R (R Z5161 u56 56) u120 120),Z1005,Z1005⟩,⟨(R u93 Z1580 93),Z6194,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2435,Z7207,Z2435,Z2435⟩⟩,⟨⟨(R u8 Z308 8),Z3830,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1137,Z5368,Z1137,Z1137⟩,⟨Z1828,Z6538,Z1828,Z1828⟩,⟨(R u113 Z2612 113),(R Z7466 u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z533 u12 12),Z4270,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1304,Z5603,Z1304,Z1304⟩,⟨Z1989,Z6823,Z1989,Z1989⟩,⟨(R u60 Z2958 60),Z7664,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R u8 Z786 8),(R Z4560 u103 103),(R u8 Z786 8),(R u8 Z786 8)⟩,⟨(R u60 Z1426 60),(R (R (R Z5833 u56 56) u103 103) u120 120),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u108 Z2224 108),Z7045,(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3333⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3641,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1027,Z5229,Z1027,Z1027⟩,⟨Z1627,(R Z6302 u80 80),Z1627,Z1627⟩,⟨(R u113 Z2510 113),Z7390,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u8 Z358 8),Z4136,(R u8 Z358 8),(R u8 Z358 8)⟩,⟨Z1169,(R (R Z5427 u56 56) u120 120),Z1169,Z1169⟩,⟨Z1856,Z6654,Z1856,Z1856⟩,⟨(R u49 Z2682 49),Z7502,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u108 (R u76 Z595 76) 108),(R Z4340 u103 103),(R u108 (R u76 Z595 76) 108),(R u108 (R u76 Z595 76) 108)⟩,⟨Z1343,Z5653,Z1343,Z1343⟩,⟨(R u8 Z2045 8),Z6850,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R u60 Z3009 60),Z7733,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z901,(R (R (R Z4634 u56 56) u103 103) u120 120),Z901,Z901⟩,⟨(R u29 Z1471 29),Z5974,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2304 45),Z7084,(R u45 Z2304 45),(R u45 Z2304 45)⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3493,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z962,(R Z5065 u103 103),Z962,Z962⟩,⟨Z1500,Z6058,Z1500,Z1500⟩,⟨(R u45 Z2335 45),Z7120,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3718,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1076 93),(R (R Z5273 u56 56) u120 120),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1735,Z6362,Z1735,Z1735⟩,⟨(R u49 Z2531 49),(R Z7425 u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z429,Z4184,Z429,Z429⟩,⟨Z1195,Z5516,Z1195,Z1195⟩,⟨Z1937,Z6774,Z1937,Z1937⟩,⟨Z2780,Z7570,Z2780,Z2780⟩⟩,⟨⟨Z693,Z4442,Z693,Z693⟩,⟨Z1380,Z5723,Z1380,Z1380⟩,⟨(R Z2159 u44 44),(R Z6934 u80 80),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3158,Z7834,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3540,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z993,(R (R Z5123 u56 56) u120 120),Z993,Z993⟩,⟨(R u93 Z1533 93),Z6122,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2383 45),(R Z7188 u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z292,Z3773,Z292,Z292⟩,⟨Z1118,Z5330,Z1118,Z1118⟩,⟨Z1789,Z6458,Z1789,Z1789⟩,⟨(R u49 Z2578 49),(R Z7447 u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z491,Z4231,Z491,Z491⟩,⟨(R Z1248 u72 72),(R (R (R Z5562 u56 56) u103 103) u120 120),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z1966,Z6800,Z1966,Z1966⟩,⟨(R u49 Z2895 49),Z7634,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z748,(R Z4524 u103 103),Z748,Z748⟩,⟨Z1408,Z5772,Z1408,Z1408⟩,⟨Z2207,Z6984,Z2207,Z2207⟩,(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3596,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1009,Z5176,Z1009,Z1009⟩,⟨(R u93 Z1590 93),Z6210,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u108 Z2466 108),Z7285,(R u108 Z2466 108),(R u108 Z2466 108)⟩⟩,⟨⟨Z340,Z3866,Z340,Z340⟩,⟨Z1142,Z5380,Z1142,Z1142⟩,⟨Z1837,Z6554,Z1837,Z1837⟩,⟨(R u113 Z2616 113),(R Z7477 u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u76 Z539 76),(R (R Z4298 u56 56) u120 120),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨Z1315,(R (R Z5613 u56 56) u120 120),Z1315,Z1315⟩,⟨Z1999,Z6830,Z1999,Z1999⟩,⟨Z2978,Z7689,Z2978,Z2978⟩⟩,⟨⟨(R u8 Z797 8),(R Z4591 u103 103),(R u8 Z797 8),(R u8 Z797 8)⟩,⟨Z1440,(R (R Z5848 u56 56) u120 120),Z1440,Z1440⟩,⟨Z2241,(R Z7069 u80 80),Z2241,Z2241⟩,Z3351⟩⟩,⟨⟨⟨Z139,Z3647,Z139,Z139⟩,⟨Z1031,Z5235,Z1031,Z1031⟩,⟨(R Z1654 u128 128),(R Z6310 u80 80),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2514 113),(R Z7401 u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u8 Z362 8),Z4151,(R u8 Z362 8),(R u8 Z362 8)⟩,⟨Z1173,(R (R Z5439 u56 56) u120 120),Z1173,Z1173⟩,⟨Z1860,Z6681,Z1860,Z1860⟩,⟨(R u113 Z2719 113),Z7509,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u76 Z605 76),(R (R Z4356 u56 56) u120 120),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1349,(R Z5664 u103 103),Z1349,Z1349⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z6858,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨(R u127 Z3043 127),Z7742,(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩,⟨⟨Z920,Z4651,Z920,Z920⟩,⟨(R u29 Z1476 29),Z5990,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2313 109),Z7089,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3456,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z930,(R (R Z4679 u56 56) u120 120),Z930,Z930⟩,⟨(R u93 Z1484 93),Z6014,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2321 109),Z7096,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R Z165 u12 12),Z3674,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1036,Z5245,Z1036,Z1036⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z6326 u80 80),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2519 113),(R Z7408 u80 80),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u8 Z367 8),Z4162,(R u8 Z367 8),(R u8 Z367 8)⟩,⟨Z1180,Z5464,Z1180,Z1180⟩,⟨Z1867,Z6720,Z1867,Z1867⟩,⟨Z2754,Z7531,Z2754,Z2754⟩⟩,⟨⟨Z618,Z4388,Z618,Z618⟩,⟨Z1356,(R (R Z5689 u56 56) u120 120),Z1356,Z1356⟩,⟨(R u109 Z2110 109),Z6876,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u60 Z3056 60),Z7761,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3501,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z979,Z5083,Z979,Z979⟩,⟨(R u29 Z1506 29),Z6082,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2356 109),Z7137,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z247,Z3735,Z247,Z247⟩,⟨Z1095,(R Z5290 u103 103),Z1095,Z1095⟩,⟨Z1751,Z6386,Z1751,Z1751⟩,⟨(R u113 Z2552 113),(R Z7432 u80 80),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4202,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u8 Z1204 8),(R Z5534 u103 103),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z1948,(R Z6783 u80 80),Z1948,Z1948⟩,⟨Z2785,Z7580,Z2785,Z2785⟩⟩,⟨⟨Z715,(R (R Z4455 u56 56) u120 120),Z715,Z715⟩,⟨Z1391,Z5733,Z1391,Z1391⟩,⟨(R u108 Z2166 108),(R Z6940 u80 80),(R u108 Z2166 108),(R u108 Z2166 108)⟩,(R (R Z3205 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3566,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z998,Z5141,Z998,Z998⟩,⟨Z1553,Z6138,Z1553,Z1553⟩,⟨(R u45 Z2397 45),(R Z7193 u80 80),(R u45 Z2397 45),(R u45 Z2397 45)⟩⟩,⟨⟨(R Z297 u72 72),Z3811,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1127,Z5341,Z1127,Z1127⟩,⟨(R Z1817 u103 103),Z6482,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2589 49),(R Z7455 u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u76 Z499 76),(R (R Z4239 u56 56) u120 120),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1254,(R (R Z5577 u56 56) u120 120),Z1254,Z1254⟩,⟨Z1972,Z6812,Z1972,Z1972⟩,⟨(R u113 Z2933 113),Z7643,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4538 u56 56) u120 120),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1414,(R (R Z5798 u56 56) u120 120),Z1414,Z1414⟩,⟨(R Z2213 u44 44),Z7022,(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3617,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1020,Z5196,Z1020,Z1020⟩,⟨(R u127 (R u93 Z1595 93) 127),Z6246,(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u49 Z2494 49),(R Z7298 u80 80),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3881,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1147,Z5401,Z1147,Z1147⟩,⟨(R u108 Z1849 108),Z6582,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2670,Z7489,Z2670,Z2670⟩⟩,⟨⟨(R u76 Z546 76),Z4318,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨Z1327,(R (R (R Z5628 u56 56) u103 103) u120 120),Z1327,Z1327⟩,⟨Z2030,Z6836,Z2030,Z2030⟩,⟨(R Z2993 u124 124),Z7701,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4606 u56 56) u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u76 Z1447 76),Z5907,(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R u108 (R u76 Z2277 76) 108),(R Z7074 u80 80),(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,Z3366⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3463,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z934,(R (R Z4696 u56 56) u120 120),Z934,Z934⟩,⟨(R u93 Z1489 93),Z6030,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R u109 Z2328 109) u125 125),Z7108,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩⟩,⟨⟨(R u76 Z182 76),Z3684,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1040,(R (R Z5254 u56 56) u120 120),Z1040,Z1040⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6338 u80 80),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2524 49),(R Z7414 u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u8 Z371 8),Z4167,(R u8 Z371 8),(R u8 Z371 8)⟩,⟨Z1186,(R (R Z5477 u56 56) u120 120),Z1186,Z1186⟩,⟨(R u109 Z1905 109),(R Z6733 u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2759,Z7542,Z2759,Z2759⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4406 u56 56) u120 120),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1360,(R (R Z5703 u56 56) u120 120),Z1360,Z1360⟩,⟨(R u109 Z2128 109),Z6892,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u64 (R u60 Z3063 60) 64),Z7782,(R u64 (R u60 Z3063 60) 64),(R u64 (R u60 Z3063 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3527,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z985,Z5097,Z985,Z985⟩,⟨(R u29 Z1510 29),Z6094,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2360 109),Z7146,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u8 Z263 8),Z3756,(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1106,(R (R Z5303 u56 56) u120 120),Z1106,Z1106⟩,⟨Z1761,Z6414,Z1761,Z1761⟩,⟨(R u113 Z2556 113),(R Z7438 u80 80),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z465,Z4212,Z465,Z465⟩,⟨(R u8 Z1215 8),(R Z5543 u103 103),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z1954,(R Z6788 u80 80),Z1954,Z1954⟩,⟨(R (R Z2808 u56 56) u63 63),Z7602,(R (R Z2808 u56 56) u63 63),(R (R Z2808 u56 56) u63 63)⟩⟩,⟨⟨(R Z721 u80 80),Z4495,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1396,(R (R Z5743 u56 56) u120 120),Z1396,Z1396⟩,⟨(R u108 Z2176 108),Z6947,(R u108 Z2176 108),(R u108 Z2176 108)⟩,(R Z3209 u125 125)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3577,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1002,(R Z5149 u103 103),Z1002,Z1002⟩,⟨(R u29 Z1564 29),Z6178,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u127 (R u109 Z2420 109) 127),(R Z7200 u80 80),(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩⟩,⟨⟨(R u8 Z302 8),Z3821,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1133,Z5353,Z1133,Z1133⟩,⟨Z1822,Z6514,Z1822,Z1822⟩,⟨(R u113 Z2603 113),(R Z7462 u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z512,Z4258,Z512,Z512⟩,⟨(R u93 Z1287 93),(R (R Z5594 u56 56) u120 120),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1983,Z6819,Z1983,Z1983⟩,⟨(R u60 Z2947 60),Z7654,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z780,Z4547,Z780,Z780⟩,⟨(R u60 Z1420 60),(R (R (R Z5819 u56 56) u103 103) u120 120),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u108 Z2219 108),(R Z7038 u80 80),(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3635,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1024,Z5208,Z1024,Z1024⟩,⟨(R u64 Z1624 64),(R Z6294 u80 80),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u113 Z2507 113),Z7312,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u8 Z355 8),Z4130,(R u8 Z355 8),(R u8 Z355 8)⟩,⟨Z1158,(R (R Z5413 u56 56) u120 120),Z1158,Z1158⟩,⟨(R u108 Z1853 108),Z6610,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R Z2678 u124 124),Z7496,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z564,Z4334,Z564,Z564⟩,⟨Z1335,(R (R Z5639 u56 56) u120 120),Z1335,Z1335⟩,⟨(R u8 Z2037 8),Z6843,(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨Z2997,Z7708,Z2997,Z2997⟩⟩,⟨⟨Z883,(R Z4625 u103 103),Z883,Z883⟩,⟨(R u76 Z1456 76),Z5962,(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨(R u45 Z2297 45),(R Z7080 u80 80),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3401⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3488,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z957,(R (R Z4715 u56 56) u120 120),Z957,Z957⟩,⟨(R u93 Z1494 93),Z6046,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2332 45),Z7115,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3710,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u29 Z1050 29),(R (R Z5264 u56 56) u120 120),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1712,Z6350,Z1712,Z1712⟩,⟨(R u49 Z2528 49),(R Z7421 u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u8 Z377 8),(R (R Z4175 u56 56) u120 120),(R u8 Z377 8),(R u8 Z377 8)⟩,⟨Z1192,(R (R Z5495 u56 56) u120 120),Z1192,Z1192⟩,⟨Z1930,(R Z6749 u80 80),Z1930,Z1930⟩,⟨Z2777,Z7555,Z2777,Z2777⟩⟩,⟨⟨Z671,Z4427,Z671,Z671⟩,⟨Z1370,Z5718,Z1370,Z1370⟩,⟨Z2156,(R Z6917 u80 80),Z2156,Z2156⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7805,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3533,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z990,Z5116,Z990,Z990⟩,⟨(R u93 Z1530 93),(R Z6111 u80 80),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2364 109),Z7158,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z283,Z3763,Z283,Z283⟩,⟨Z1113,Z5317,Z1113,Z1113⟩,⟨Z1770,Z6434,Z1770,Z1770⟩,⟨Z2575,(R Z7442 u80 80),Z2575,Z2575⟩⟩,⟨⟨(R Z483 u12 12),(R Z4222 u103 103),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1229,(R (R Z5555 u56 56) u120 120),Z1229,Z1229⟩,⟨Z1962,Z6794,Z1962,Z1962⟩,⟨(R u127 Z2831 127),Z7618,(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨Z745,Z4518,Z745,Z745⟩,⟨Z1404,(R (R (R Z5764 u56 56) u103 103) u120 120),Z1404,Z1404⟩,⟨Z2187,Z6972,Z2187,Z2187⟩,(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3591,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1006,(R (R (R Z5168 u56 56) u103 103) u120 120),Z1006,Z1006⟩,⟨(R u93 Z1581 93),Z6195,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u64 Z2445 64),Z7209,(R u64 Z2445 64),(R u64 Z2445 64)⟩⟩,⟨⟨(R u8 Z309 8),Z3841,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1138,(R (R Z5369 u56 56) u120 120),Z1138,Z1138⟩,⟨Z1830,Z6539,Z1830,Z1830⟩,⟨(R u113 Z2613 113),(R Z7474 u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z534 u12 12),Z4274,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨Z1307,(R (R Z5604 u56 56) u120 120),Z1307,Z1307⟩,⟨Z1994,Z6824,Z1994,Z1994⟩,⟨(R u60 Z2959 60),Z7679,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z787,Z4567,Z787,Z787⟩,⟨(R u60 Z1428 60),(R (R Z5839 u56 56) u120 120),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u108 Z2225 108),(R Z7053 u80 80),(R u108 Z2225 108),(R u108 Z2225 108)⟩,Z3335⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3642,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1028,Z5230,Z1028,Z1028⟩,⟨Z1637,(R Z6303 u80 80),Z1637,Z1637⟩,⟨(R u113 Z2511 113),(R Z7398 u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u8 Z359 8),Z4138,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1170,Z5432,Z1170,Z1170⟩,⟨Z1857,Z6658,Z1857,Z1857⟩,⟨(R u113 Z2708 113),Z7503,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u76 Z599 76),Z4351,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1344,(R Z5655 u103 103),Z1344,Z1344⟩,⟨(R u8 Z2048 8),Z6851,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R u127 Z3037 127),Z7735,(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨Z905,(R (R (R Z4635 u56 56) u103 103) u120 120),Z905,Z905⟩,⟨(R u29 Z1472 29),Z5978,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2306 45),Z7085,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3418⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3495,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z967,Z5068,Z967,Z967⟩,⟨(R u29 Z1501 29),Z6062,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2336 45),Z7125,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3719,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1077 93),(R (R Z5281 u56 56) u120 120),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1736,Z6366,Z1736,Z1736⟩,⟨(R u49 Z2532 49),(R Z7426 u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z434 65),Z4190,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1196,(R (R Z5517 u56 56) u120 120),Z1196,Z1196⟩,⟨Z1940,(R Z6779 u80 80),Z1940,Z1940⟩,⟨(R Z2781 u120 120),Z7572,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z694,Z4443,Z694,Z694⟩,⟨Z1382,(R Z5725 u103 103),Z1382,Z1382⟩,⟨(R Z2160 u44 44),(R Z6935 u80 80),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u64 Z3169 64),Z7835,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3542,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z994,Z5125,Z994,Z994⟩,⟨(R u93 Z1534 93),Z6123,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2384 45),(R Z7189 u80 80),(R u45 Z2384 45),(R u45 Z2384 45)⟩⟩,⟨⟨Z293,Z3793,Z293,Z293⟩,⟨Z1121,(R Z5332 u103 103),Z1121,Z1121⟩,⟨(R Z1812 u103 103),Z6462,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2579 49),(R Z7448 u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z492,Z4234,Z492,Z492⟩,⟨(R (R Z1250 u72 72) u120 120),Z5567,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨Z1968,Z6801,Z1968,Z1968⟩,⟨Z2916,Z7635,Z2916,Z2916⟩⟩,⟨⟨Z750,Z4527,Z750,Z750⟩,⟨Z1409,(R (R Z5779 u56 56) u120 120),Z1409,Z1409⟩,⟨Z2209,Z7001,Z2209,Z2209⟩,(R u64 (R u60 Z3276 60) 64)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3613,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1016,(R (R Z5179 u56 56) u120 120),Z1016,Z1016⟩,⟨(R u93 Z1591 93),Z6214,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u108 Z2472 108),(R Z7293 u80 80),(R u108 Z2472 108),(R u108 Z2472 108)⟩⟩,⟨⟨Z343,Z3868,Z343,Z343⟩,⟨Z1143,Z5385,Z1143,Z1143⟩,⟨Z1845,Z6557,Z1845,Z1845⟩,⟨(R u113 Z2617 113),(R Z7480 u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u76 Z541 76),(R (R Z4300 u56 56) u120 120),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨Z1318,Z5615,Z1318,Z1318⟩,⟨Z2000,Z6831,Z2000,Z2000⟩,⟨Z2979,Z7691,Z2979,Z2979⟩⟩,⟨⟨(R Z800 u12 12),Z4594,(R Z800 u12 12),(R Z800 u12 12)⟩,⟨Z1441,(R (R Z5853 u56 56) u120 120),Z1441,Z1441⟩,⟨(R u108 Z2269 108),(R Z7070 u80 80),(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3352⟩⟩,⟨⟨⟨Z141,Z3649,Z141,Z141⟩,⟨Z1032,Z5236,Z1032,Z1032⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z6311 u80 80),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u113 Z2515 113),(R Z7402 u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u8 Z363 8),Z4155,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1175,Z5441,Z1175,Z1175⟩,⟨(R u108 Z1861 108),Z6682,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u113 Z2720 113),Z7510,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u108 (R u76 Z606 76) 108),Z4362,(R u108 (R u76 Z606 76) 108),(R u108 (R u76 Z606 76) 108)⟩,⟨Z1351,(R (R Z5668 u56 56) u120 120),Z1351,Z1351⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z6860,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨(R u127 Z3044 127),Z7743,(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨Z922,Z4655,Z922,Z922⟩,⟨(R u29 Z1477 29),Z5994,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2314 109),Z7091,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3458,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z931,Z4687,Z931,Z931⟩,⟨(R u93 Z1485 93),Z6017,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2322 109),Z7099,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u76 Z175 76),Z3675,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1037,Z5247,Z1037,Z1037⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6330 u80 80),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2521 113),(R Z7409 u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u8 Z368 8),Z4163,(R u8 Z368 8),(R u8 Z368 8)⟩,⟨Z1181,(R (R Z5469 u56 56) u120 120),Z1181,Z1181⟩,⟨Z1871,Z6722,Z1871,Z1871⟩,⟨(R Z2755 u56 56),Z7534,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4390 u103 103),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1357,(R (R Z5694 u56 56) u120 120),Z1357,Z1357⟩,⟨(R u109 Z2115 109),(R Z6886 u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u64 (R u60 Z3057 60) 64),Z7770,(R u64 (R u60 Z3057 60) 64),(R u64 (R u60 Z3057 60) 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3503,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z980,(R (R Z5084 u56 56) u120 120),Z980,Z980⟩,⟨(R u29 Z1507 29),Z6086,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2357 109),Z7139,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u8 Z251 8),Z3737,(R u8 Z251 8),(R u8 Z251 8)⟩,⟨Z1096,(R (R Z5294 u56 56) u120 120),Z1096,Z1096⟩,⟨Z1756,Z6402,Z1756,Z1756⟩,⟨(R u113 Z2553 113),(R Z7434 u80 80),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z452 65),Z4203,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u8 Z1207 8),Z5537,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z1949,(R Z6784 u80 80),Z1949,Z1949⟩,⟨(R Z2786 u120 120),Z7582,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R Z718 u80 80),Z4462,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1393,(R (R Z5734 u56 56) u120 120),Z1393,Z1393⟩,⟨(R u108 Z2173 108),(R Z6941 u80 80),(R u108 Z2173 108),(R u108 Z2173 108)⟩,(R (R Z3206 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3570,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z999,Z5143,Z999,Z999⟩,⟨(R u29 Z1554 29),Z6146,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2409 109),(R Z7196 u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z298,Z3813,Z298,Z298⟩,⟨Z1128,Z5342,Z1128,Z1128⟩,⟨Z1818,Z6486,Z1818,Z1818⟩,⟨(R u49 Z2590 49),(R Z7456 u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u76 Z501 76),(R (R Z4240 u56 56) u120 120),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u29 Z1255 29),Z5579,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1974,Z6813,Z1974,Z1974⟩,⟨(R u113 Z2934 113),Z7644,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4539 u56 56) u120 120),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1415,(R (R Z5803 u56 56) u120 120),Z1415,Z1415⟩,⟨Z2215,Z7024,Z2215,Z2215⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3620,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1021,(R Z5200 u103 103),Z1021,Z1021⟩,⟨Z1606,Z6262,Z1606,Z1606⟩,⟨(R u49 Z2497 49),(R Z7301 u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4122,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1148,(R (R Z5404 u56 56) u120 120),Z1148,Z1148⟩,⟨Z1850,Z6586,Z1850,Z1850⟩,⟨(R (R Z2675 u120 120) u124 124),Z7490,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R u76 Z548 76),Z4319,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨Z1328,(R Z5630 u103 103),Z1328,Z1328⟩,⟨Z2031,Z6839,Z2031,Z2031⟩,⟨(R Z2994 u124 124),Z7702,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4607 u56 56) u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1450,Z5935,Z1450,Z1450⟩,⟨(R u108 (R u76 Z2281 76) 108),(R Z7076 u80 80),(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,Z3392⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3464,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z936,Z4702,Z936,Z936⟩,⟨(R u93 Z1490 93),Z6034,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2329,Z7109,Z2329,Z2329⟩⟩,⟨⟨(R u76 Z187 76),Z3691,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1041,(R Z5260 u103 103),Z1041,Z1041⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6341 u80 80),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2525 49),(R Z7415 u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u8 Z372 8),Z4170,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1187,Z5479,Z1187,Z1187⟩,⟨(R u109 Z1906 109),Z6736,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2768,Z7543,Z2768,Z2768⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4415,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1365,Z5711,Z1365,Z1365⟩,⟨Z2133,Z6893,Z2133,Z2133⟩,⟨(R u64 (R u60 Z3065 60) 64),Z7784,(R u64 (R u60 Z3065 60) 64),(R u64 (R u60 Z3065 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3528,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z986,(R (R Z5098 u56 56) u120 120),Z986,Z986⟩,⟨(R u93 Z1527 93),Z6102,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2361 109),Z7147,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z267,Z3758,Z267,Z267⟩,⟨Z1107,Z5305,Z1107,Z1107⟩,⟨Z1762,Z6418,Z1762,Z1762⟩,⟨(R u113 Z2557 113),(R Z7439 u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z476,Z4216,Z476,Z476⟩,⟨(R u8 Z1218 8),(R (R Z5547 u56 56) u120 120),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z1957,(R Z6790 u80 80),Z1957,Z1957⟩,⟨(R (R Z2809 u56 56) u63 63),Z7606,(R (R Z2809 u56 56) u63 63),(R (R Z2809 u56 56) u63 63)⟩⟩,⟨⟨Z722,(R (R Z4498 u56 56) u120 120),Z722,Z722⟩,⟨Z1400,Z5745,Z1400,Z1400⟩,⟨(R u108 Z2177 108),Z6950,(R u108 Z2177 108),(R u108 Z2177 108)⟩,(R u127 Z3254 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3578,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1003,(R (R Z5153 u56 56) u120 120),Z1003,Z1003⟩,⟨(R u29 Z1565 29),Z6182,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2421 109),Z7202,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u8 Z303 8),Z3823,(R u8 Z303 8),(R u8 Z303 8)⟩,⟨Z1134,(R Z5355 u103 103),Z1134,Z1134⟩,⟨Z1824,Z6534,Z1824,Z1824⟩,⟨(R u113 Z2604 113),(R Z7463 u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z528,Z4260,Z528,Z528⟩,⟨(R u93 Z1292 93),(R Z5600 u103 103),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1984,Z6820,Z1984,Z1984⟩,⟨Z2952,Z7655,Z2952,Z2952⟩⟩,⟨⟨Z781,(R Z4558 u103 103),Z781,Z781⟩,⟨(R u60 Z1422 60),(R (R (R Z5824 u56 56) u103 103) u120 120),(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u108 Z2220 108),Z7039,(R u108 Z2220 108),(R u108 Z2220 108)⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3637,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1025,(R (R Z5218 u56 56) u120 120),Z1025,Z1025⟩,⟨(R u64 Z1625 64),(R Z6298 u80 80),(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u113 Z2508 113),Z7314,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u8 Z356 8),Z4132,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1165,Z5422,Z1165,Z1165⟩,⟨Z1854,Z6614,Z1854,Z1854⟩,⟨(R (R Z2679 u120 120) u124 124),Z7498,(R (R Z2679 u120 120) u124 124),(R (R Z2679 u120 120) u124 124)⟩⟩,⟨⟨(R u76 Z593 76),Z4336,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1341,(R (R Z5643 u56 56) u120 120),Z1341,Z1341⟩,⟨(R u8 Z2039 8),Z6845,(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨(R Z2998 u124 124),Z7724,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z894,(R Z4627 u103 103),Z894,Z894⟩,⟨(R Z1461 u124 124),Z5966,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u45 Z2298 45),Z7082,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3413⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3489,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z959,(R (R Z4716 u56 56) u120 120),Z959,Z959⟩,⟨(R u93 Z1496 93),Z6050,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2333 45),Z7116,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z218,Z3715,Z218,Z218⟩,⟨(R u29 Z1056 29),Z5266,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1723,Z6354,Z1723,Z1723⟩,⟨(R u49 Z2529 49),(R Z7423 u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z406,(R (R Z4176 u56 56) u120 120),Z406,Z406⟩,⟨Z1193,(R (R Z5499 u56 56) u120 120),Z1193,Z1193⟩,⟨Z1931,Z6750,Z1931,Z1931⟩,⟨Z2778,Z7559,Z2778,Z2778⟩⟩,⟨⟨Z682,Z4434,Z682,Z682⟩,⟨Z1374,Z5720,Z1374,Z1374⟩,⟨(R Z2157 u44 44),(R Z6932 u80 80),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z7809,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3536,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z991,Z5120,Z991,Z991⟩,⟨(R u93 Z1531 93),Z6114,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2365 109),Z7160,(R u109 Z2365 109),(R u109 Z2365 109)⟩⟩,⟨⟨Z290,Z3765,Z290,Z290⟩,⟨Z1114,Z5318,Z1114,Z1114⟩,⟨Z1774,Z6450,Z1774,Z1774⟩,⟨(R u49 Z2576 49),(R Z7444 u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u76 Z486 76),(R Z4223 u103 103),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1232,(R Z5560 u103 103),Z1232,Z1232⟩,⟨Z1963,Z6795,Z1963,Z1963⟩,⟨(R (R Z2836 u103 103) u120 120),Z7625,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z746,Z4519,Z746,Z746⟩,⟨Z1406,Z5769,Z1406,Z1406⟩,⟨Z2189,Z6973,Z2189,Z2189⟩,(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3594,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1007,Z5173,Z1007,Z1007⟩,⟨(R u93 Z1582 93),Z6198,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u64 Z2455 64),Z7230,(R u64 Z2455 64),(R u64 Z2455 64)⟩⟩,⟨⟨(R u8 Z310 8),Z3854,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1139,(R Z5374 u103 103),Z1139,Z1139⟩,⟨Z1831,Z6546,Z1831,Z1831⟩,⟨(R u113 Z2614 113),(R Z7475 u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z536 u12 12),Z4275,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1309,Z5606,Z1309,Z1309⟩,⟨Z1996,Z6826,Z1996,Z1996⟩,⟨(R u60 Z2962 60),Z7680,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u8 Z791 8),(R (R Z4575 u56 56) u120 120),(R u8 Z791 8),(R u8 Z791 8)⟩,⟨(R u60 Z1431 60),(R (R Z5843 u56 56) u120 120),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2231,Z7054,Z2231,Z2231⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3644,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1029,(R (R Z5231 u56 56) u120 120),Z1029,Z1029⟩,⟨Z1643,(R Z6306 u80 80),Z1643,Z1643⟩,⟨(R u113 Z2512 113),(R Z7399 u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u8 Z360 8),Z4146,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1171,Z5434,Z1171,Z1171⟩,⟨(R u108 Z1858 108),Z6674,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u113 Z2713 113),Z7504,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u108 (R u76 Z600 76) 108),(R (R Z4354 u56 56) u120 120),(R u108 (R u76 Z600 76) 108),(R u108 (R u76 Z600 76) 108)⟩,⟨Z1347,Z5658,Z1347,Z1347⟩,⟨(R Z2051 u56 56),Z6853,(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨(R u127 Z3038 127),Z7736,(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨Z906,(R (R (R Z4636 u56 56) u103 103) u120 120),Z906,Z906⟩,⟨(R u29 Z1473 29),Z5982,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2307 45),Z7086,(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3422⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3496,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z968,(R (R Z5069 u56 56) u120 120),Z968,Z968⟩,⟨(R u29 Z1502 29),Z6066,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2337 45),Z7128,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3721,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1082 93),(R Z5286 u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1737,Z6370,Z1737,Z1737⟩,⟨(R u113 Z2549 113),(R Z7428 u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z440 65),Z4194,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1198,Z5522,Z1198,Z1198⟩,⟨Z1943,(R Z6780 u80 80),Z1943,Z1943⟩,⟨(R Z2782 u120 120),Z7575,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z695,Z4447,Z695,Z695⟩,⟨Z1383,(R Z5727 u103 103),Z1383,Z1383⟩,⟨(R Z2162 u44 44),(R Z6936 u80 80),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3183,Z7844,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3545,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z995,Z5133,Z995,Z995⟩,⟨(R u93 Z1535 93),Z6126,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2386 45),(R Z7190 u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨(R Z294 u72 72),Z3794,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1122,Z5335,Z1122,Z1122⟩,⟨(R Z1813 u103 103),Z6470,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2586 49),(R Z7450 u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u76 Z496 76),Z4235,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R (R Z1251 u72 72) u120 120),(R (R Z5568 u56 56) u120 120),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨Z1969,Z6803,Z1969,Z1969⟩,⟨(R u113 Z2921 113),Z7637,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z767,Z4534,Z767,Z767⟩,⟨Z1410,(R (R Z5784 u56 56) u120 120),Z1410,Z1410⟩,⟨(R Z2210 u44 44),Z7004,(R Z2210 u44 44),(R Z2210 u44 44)⟩,(R u64 (R u60 Z3277 60) 64)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3614,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1017,(R (R Z5183 u56 56) u120 120),Z1017,Z1017⟩,⟨(R u127 (R u93 Z1592 93) 127),Z6218,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R (R Z2485 u80 80) u128 128),(R Z7294 u80 80),(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨(R Z347 u72 72),Z3875,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1144,(R Z5391 u103 103),Z1144,Z1144⟩,⟨(R u108 Z1846 108),Z6558,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2628,(R Z7481 u80 80),Z2628,Z2628⟩⟩,⟨⟨(R u76 Z543 76),Z4306,(R u76 Z543 76),(R u76 Z543 76)⟩,⟨Z1321,Z5620,Z1321,Z1321⟩,⟨Z2001,Z6833,Z2001,Z2001⟩,⟨Z2989,Z7694,Z2989,Z2989⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4595,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u76 Z1442 76),(R (R Z5858 u56 56) u120 120),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u108 (R u76 Z2272 76) 108),(R Z7071 u80 80),(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,Z3357⟩⟩,⟨⟨⟨(R u8 Z147 8),Z3651,(R u8 Z147 8),(R u8 Z147 8)⟩,⟨Z1033,Z5240,Z1033,Z1033⟩,⟨(R (R Z1656 u80 80) u128 128),(R Z6313 u80 80),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u113 Z2516 113),(R Z7403 u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u8 Z364 8),Z4156,(R u8 Z364 8),(R u8 Z364 8)⟩,⟨Z1177,(R (R Z5450 u56 56) u120 120),Z1177,Z1177⟩,⟨(R u108 Z1862 108),Z6683,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R Z2731 u125 125),Z7514,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R u108 (R u76 Z607 76) 108),Z4363,(R u108 (R u76 Z607 76) 108),(R u108 (R u76 Z607 76) 108)⟩,⟨Z1353,Z5675,Z1353,Z1353⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z6869,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨(R Z3049 u124 124),Z7745,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨Z923,(R (R Z4659 u56 56) u120 120),Z923,Z923⟩,⟨(R u29 Z1478 29),Z5998,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u109 Z2317 109),Z7092,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3460,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z932,(R (R Z4694 u56 56) u120 120),Z932,Z932⟩,⟨(R u93 Z1486 93),Z6018,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2324 109),Z7104,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u76 Z176 76),Z3680,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1038,Z5248,Z1038,Z1038⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6334 u80 80),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2522,(R Z7411 u80 80),Z2522,Z2522⟩⟩,⟨⟨(R u8 Z369 8),Z4164,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1182,Z5474,Z1182,Z1182⟩,⟨(R u45 Z1873 45),Z6723,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R Z2756 u56 56),Z7540,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4403,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1358,(R (R Z5698 u56 56) u120 120),Z1358,Z1358⟩,⟨(R u109 Z2116 109),Z6887,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u64 (R u60 Z3059 60) 64),Z7771,(R u64 (R u60 Z3059 60) 64),(R u64 (R u60 Z3059 60) 64)⟩⟩⟩,⟨⟨⟨Z35,Z3505,Z35,Z35⟩,⟨Z983,Z5088,Z983,Z983⟩,⟨(R u29 Z1508 29),Z6089,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2358 109),Z7142,(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R u8 Z261 8),Z3738,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1101,Z5296,Z1101,Z1101⟩,⟨Z1759,Z6406,Z1759,Z1759⟩,⟨(R u113 Z2554 113),(R Z7435 u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z455,Z4210,Z455,Z455⟩,⟨(R u8 Z1209 8),(R (R Z5538 u56 56) u120 120),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z1951,(R Z6785 u80 80),Z1951,Z1951⟩,⟨Z2787,Z7594,Z2787,Z2787⟩⟩,⟨⟨(R Z719 u80 80),Z4463,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1394,Z5736,Z1394,Z1394⟩,⟨(R u108 Z2174 108),(R Z6943 u80 80),(R u108 Z2174 108),(R u108 Z2174 108)⟩,(R (R Z3207 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3572,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1000,(R (R Z5144 u56 56) u120 120),Z1000,Z1000⟩,⟨(R u29 Z1555 29),Z6150,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u127 (R u109 Z2411 109) 127),(R Z7197 u80 80),(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩⟩,⟨⟨(R Z299 u72 72),Z3816,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1131,Z5345,Z1131,Z1131⟩,⟨Z1819,Z6494,Z1819,Z1819⟩,⟨(R u49 Z2591 49),(R Z7458 u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z502,Z4247,Z502,Z502⟩,⟨(R u93 Z1281 93),(R (R Z5582 u56 56) u120 120),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1975,Z6815,Z1975,Z1975⟩,⟨(R Z2942 u125 125),Z7646,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z776,(R (R Z4540 u56 56) u120 120),Z776,Z776⟩,⟨(R u60 Z1417 60),(R (R Z5807 u56 56) u120 120),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u108 Z2217 108),Z7028,(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3632,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1022,Z5203,Z1022,Z1022⟩,⟨(R u64 Z1621 64),Z6270,(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨(R u49 Z2505 49),(R Z7305 u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z352 u103 103),Z4124,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1154,(R (R Z5408 u56 56) u120 120),Z1154,Z1154⟩,⟨Z1851,Z6589,Z1851,Z1851⟩,⟨(R (R Z2676 u120 120) u124 124),Z7493,(R (R Z2676 u120 120) u124 124),(R (R Z2676 u120 120) u124 124)⟩⟩,⟨⟨Z551,Z4326,Z551,Z551⟩,⟨Z1329,Z5632,Z1329,Z1329⟩,⟨Z2032,Z6840,Z2032,Z2032⟩,⟨(R Z2995 u124 124),Z7706,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4608 u56 56) u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u76 Z1451 76),Z5954,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u108 (R u76 Z2283 76) 108),(R Z7077 u80 80),(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,Z3393⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3465,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z941,Z4703,Z941,Z941⟩,⟨(R u93 Z1491 93),Z6038,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2330 45),Z7110,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R Z190 u72 72),Z3707,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1042,Z5261,Z1042,Z1042⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6342 u80 80),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2526 49),(R Z7417 u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u8 Z373 8),Z4172,(R u8 Z373 8),(R u8 Z373 8)⟩,⟨Z1190,(R (R (R Z5484 u56 56) u103 103) u120 120),Z1190,Z1190⟩,⟨(R Z1920 u103 103),Z6737,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2769,Z7544,Z2769,Z2769⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4416,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1368,(R (R Z5713 u56 56) u120 120),Z1368,Z1368⟩,⟨Z2136,(R Z6902 u80 80),Z2136,Z2136⟩,⟨(R u60 Z3067 60),Z7789,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3530,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z988,Z5110,Z988,Z988⟩,⟨(R u93 Z1528 93),Z6106,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2362 109),Z7148,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z281,Z3759,Z281,Z281⟩,⟨Z1108,(R (R Z5308 u56 56) u120 120),Z1108,Z1108⟩,⟨Z1763,Z6426,Z1763,Z1763⟩,⟨(R u113 Z2558 113),(R Z7440 u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z478,Z4218,Z478,Z478⟩,⟨(R Z1223 u56 56),Z5549,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨Z1960,(R Z6791 u80 80),Z1960,Z1960⟩,⟨(R Z2810 u56 56),Z7608,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z724,(R (R Z4499 u56 56) u120 120),Z724,Z724⟩,⟨Z1401,(R (R Z5748 u56 56) u120 120),Z1401,Z1401⟩,⟨(R u108 Z2178 108),Z6951,(R u108 Z2178 108),(R u108 Z2178 108)⟩,(R u127 Z3255 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3581,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1004,Z5160,Z1004,Z1004⟩,⟨(R u29 Z1567 29),Z6186,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u127 (R u109 Z2424 109) 127),Z7203,(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩⟩,⟨⟨(R u8 Z306 8),Z3825,(R u8 Z306 8),(R u8 Z306 8)⟩,⟨Z1135,Z5358,Z1135,Z1135⟩,⟨Z1825,Z6537,Z1825,Z1825⟩,⟨(R u113 Z2605 113),(R Z7465 u80 80),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z531,Z4262,Z531,Z531⟩,⟨(R u93 Z1293 93),Z5601,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z1987,Z6821,Z1987,Z1987⟩,⟨Z2953,Z7663,Z2953,Z2953⟩⟩,⟨⟨(R u8 Z785 8),(R Z4559 u103 103),(R u8 Z785 8),(R u8 Z785 8)⟩,⟨Z1424,(R (R (R Z5828 u56 56) u103 103) u120 120),Z1424,Z1424⟩,⟨(R u108 Z2223 108),Z7044,(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3639,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1026,Z5224,Z1026,Z1026⟩,⟨(R u64 Z1626 64),(R Z6301 u80 80),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u113 Z2509 113),Z7335,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u8 Z357 8),Z4134,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1167,Z5426,Z1167,Z1167⟩,⟨(R u108 Z1855 108),Z6617,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R (R Z2680 u120 120) u124 124),Z7501,(R (R Z2680 u120 120) u124 124),(R (R Z2680 u120 120) u124 124)⟩⟩,⟨⟨(R u76 Z594 76),(R Z4338 u103 103),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1342,(R (R Z5648 u56 56) u120 120),Z1342,Z1342⟩,⟨(R u8 Z2043 8),Z6848,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨Z2999,Z7725,Z2999,Z2999⟩⟩,⟨⟨Z900,(R Z4631 u103 103),Z900,Z900⟩,⟨(R u29 Z1470 29),(R Z5970 u80 80),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2300 45),Z7083,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3491,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z960,Z5057,Z960,Z960⟩,⟨(R (R u93 Z1499 93) u125 125),Z6054,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u45 Z2334 45),Z7119,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3716,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1070 93),(R Z5269 u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1733,Z6358,Z1733,Z1733⟩,⟨(R u49 Z2530 49),(R Z7424 u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u1 Z408 1),Z4182,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1194,(R (R Z5504 u56 56) u120 120),Z1194,Z1194⟩,⟨Z1936,Z6758,Z1936,Z1936⟩,⟨Z2779,Z7567,Z2779,Z2779⟩⟩,⟨⟨Z692,(R Z4439 u103 103),Z692,Z692⟩,⟨Z1377,(R (R Z5721 u56 56) u120 120),Z1377,Z1377⟩,⟨(R Z2158 u44 44),(R Z6933 u80 80),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7810,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3538,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z992,Z5122,Z992,Z992⟩,⟨(R u93 Z1532 93),Z6118,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2382,Z7165,Z2382,Z2382⟩⟩,⟨⟨Z291,Z3767,Z291,Z291⟩,⟨Z1116,(R (R Z5323 u56 56) u120 120),Z1116,Z1116⟩,⟨Z1788,Z6454,Z1788,Z1788⟩,⟨(R u49 Z2577 49),(R Z7445 u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u76 Z488 76),Z4227,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1238,(R Z5561 u103 103),Z1238,Z1238⟩,⟨Z1965,Z6798,Z1965,Z1965⟩,⟨Z2893,Z7633,Z2893,Z2893⟩⟩,⟨⟨Z747,(R Z4522 u103 103),Z747,Z747⟩,⟨Z1407,(R (R Z5770 u56 56) u120 120),Z1407,Z1407⟩,⟨Z2204,Z6974,Z2204,Z2204⟩,(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3595,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1008,(R (R Z5174 u56 56) u120 120),Z1008,Z1008⟩,⟨(R u127 (R u93 Z1583 93) 127),Z6202,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R Z2457 u44 44),Z7267,(R Z2457 u44 44),(R Z2457 u44 44)⟩⟩,⟨⟨Z320,Z3861,Z320,Z320⟩,⟨Z1140,(R (R Z5378 u56 56) u120 120),Z1140,Z1140⟩,⟨Z1834,Z6550,Z1834,Z1834⟩,⟨(R u113 Z2615 113),(R Z7476 u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R Z537 u12 12),Z4278,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨Z1310,Z5610,Z1310,Z1310⟩,⟨Z1998,Z6829,Z1998,Z1998⟩,⟨Z2965,Z7688,Z2965,Z2965⟩⟩,⟨⟨(R u8 Z792 8),Z4583,(R u8 Z792 8),(R u8 Z792 8)⟩,⟨(R Z1434 u12 12),Z5845,(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨Z2235,(R Z7068 u80 80),Z2235,Z2235⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3645,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1030,Z5233,Z1030,Z1030⟩,⟨(R Z1653 u80 80),(R Z6309 u80 80),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2513 113),(R Z7400 u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u8 Z361 8),Z4148,(R u8 Z361 8),(R u8 Z361 8)⟩,⟨Z1172,Z5436,Z1172,Z1172⟩,⟨(R u108 Z1859 108),Z6678,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u113 Z2714 113),Z7506,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u108 (R u76 Z601 76) 108),(R (R Z4355 u56 56) u120 120),(R u108 (R u76 Z601 76) 108),(R u108 (R u76 Z601 76) 108)⟩,⟨Z1348,(R (R Z5659 u56 56) u120 120),Z1348,Z1348⟩,⟨Z2067,Z6857,Z2067,Z2067⟩,⟨(R u127 Z3042 127),Z7738,(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩,⟨⟨Z907,(R Z4643 u103 103),Z907,Z907⟩,⟨(R u29 Z1474 29),Z5986,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2312 45),Z7087,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3424⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3498,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z969,Z5073,Z969,Z969⟩,⟨(R u29 Z1503 29),Z6070,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2338 45),Z7132,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3722,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1083 93),(R Z5287 u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1749,Z6378,Z1749,Z1749⟩,⟨(R u113 Z2550 113),(R Z7429 u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z441 65),Z4196,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1200,Z5527,Z1200,Z1200⟩,⟨Z1945,(R Z6781 u80 80),Z1945,Z1945⟩,⟨(R Z2783 u120 120),Z7578,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z696,Z4451,Z696,Z696⟩,⟨Z1388,(R (R (R Z5728 u56 56) u103 103) u120 120),Z1388,Z1388⟩,⟨(R u108 Z2164 108),(R Z6937 u80 80),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3201,Z7846,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3547,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z996,(R (R Z5134 u56 56) u120 120),Z996,Z996⟩,⟨(R u93 Z1536 93),Z6130,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2393 45),(R Z7191 u80 80),(R u45 Z2393 45),(R u45 Z2393 45)⟩⟩,⟨⟨(R Z295 u72 72),Z3799,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1124,(R (R Z5336 u56 56) u120 120),Z1124,Z1124⟩,⟨(R Z1814 u103 103),Z6474,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2587 49),(R Z7451 u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u76 Z497 76),Z4236,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R (R Z1252 u72 72) u120 120),Z5572,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨Z1970,Z6806,Z1970,Z1970⟩,⟨(R u113 Z2927 113),Z7638,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z771 u80 80),Z4535,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1411,(R (R (R Z5792 u56 56) u103 103) u120 120),Z1411,Z1411⟩,⟨(R Z2211 u44 44),Z7011,(R Z2211 u44 44),(R Z2211 u44 44)⟩,(R u64 Z3280 64)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3615,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1018,(R (R Z5188 u56 56) u120 120),Z1018,Z1018⟩,⟨(R u93 Z1593 93),Z6222,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2490 49),(R Z7295 u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3876,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1145,(R (R (R Z5393 u56 56) u103 103) u120 120),Z1145,Z1145⟩,⟨Z1847,Z6570,Z1847,Z1847⟩,⟨(R u60 Z2648 60),(R Z7484 u80 80),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u76 Z544 76),Z4314,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨Z1322,(R (R Z5621 u56 56) u120 120),Z1322,Z1322⟩,⟨Z2002,Z6834,Z2002,Z2002⟩,⟨Z2990,Z7697,Z2990,Z2990⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4599,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1444,(R (R Z5864 u56 56) u120 120),Z1444,Z1444⟩,⟨(R u108 Z2273 108),(R Z7072 u80 80),(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3359⟩⟩,⟨⟨⟨(R u8 Z154 8),Z3671,(R u8 Z154 8),(R u8 Z154 8)⟩,⟨Z1034,Z5242,Z1034,Z1034⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z6314 u80 80),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u113 Z2517 113),(R Z7405 u80 80),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u8 Z365 8),(R Z4158 u103 103),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1178,Z5459,Z1178,Z1178⟩,⟨Z1863,(R Z6716 u80 80),Z1863,Z1863⟩,⟨Z2734,Z7516,Z2734,Z2734⟩⟩,⟨⟨(R u108 (R u76 Z611 76) 108),Z4370,(R u108 (R u76 Z611 76) 108),(R u108 (R u76 Z611 76) 108)⟩,⟨Z1354,(R (R Z5676 u56 56) u120 120),Z1354,Z1354⟩,⟨(R (R Z2082 u72 72) u120 120),Z6871,(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R u64 (R u60 Z3053 60) 64),Z7754,(R u64 (R u60 Z3053 60) 64),(R u64 (R u60 Z3053 60) 64)⟩⟩,⟨⟨Z926,Z4666,Z926,Z926⟩,⟨(R u29 Z1479 29),Z6006,(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u109 Z2318 109),Z7093,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3454⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30938 ok30938)
