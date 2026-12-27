import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s42644 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3547567) (lf 9076861011850404134926) (lf 57349)) (node (lf 100616656707719) (lf 109961631989776) (lf 100616656707719) (lf 100616656707719)) (node (lf 1153027620231151800) (lf 139649520484396) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 132506789159081) (lf 1130517865612050452) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 13355901063) (lf 107213926793232) (lf 7305793448880598712356) (lf 13355901063)) (node (lf 61026049777679) (lf 117661435002896) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344827939109294114947084) (lf 139650057355316) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 17114718383) (lf 1071947981182058534) (lf 17114718383) (lf 17114718383))) (node (node (lf 5435957263) (lf 107213927809068) (lf 9076897063737167347768) (lf 5435957263)) (node (lf 6936804533563976614036) (lf 900814494077648926) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 999917328870719638) (lf 1080981572004216908) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 9372058511608756486326) (lf 140754334384208) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 10478164998020038606868) (lf 12214362166) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1548459) (lf 12886278208) (lf 1548459) (lf 1548459)) (node (lf 1990885) (lf 738675560435449868) (lf 1990885) (lf 1990885)) (node (lf 3514795) (lf 6789068428839538032652) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597575) (lf 3359067) (lf 9076626827968315326484) (lf 1597575)) (node (lf 128104447402121) (lf 98967321214992) (lf 128104447402121) (lf 128104447402121)) (node (lf 125907571875973) (lf 963870387492798510) (lf 125907571875973) (lf 125907571875973)) (node (lf 62129722712141) (lf 882790749182656534) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 9597722763) (lf 14361845776) (lf 9002947946860493013028) (lf 9597722763)) (node (lf 3154485265) (lf 918826693429919772) (lf 3154485265) (lf 3154485265)) (node (lf 8707854107422429315212) (lf 138550679928886) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 141303419363561) (lf 1062950677531951160) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1946329107) (lf 783720904101576748) (lf 9076861061328427384936) (lf 1946329107)) (node (lf 93696104730988573316399126) (lf 963875883977277470) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1827027) (lf 139654889193596) (lf 1827027) (lf 1827027)) (node (lf 2056427) (lf 140754334613612) (lf 2056427) (lf 2056427))) (node (node (lf 12819095695) (lf 123158390112320) (lf 12819095695) (lf 12819095695)) (node (lf 4362575917) (lf 1753256) (lf 4362575917) (lf 4362575917)) (node (lf 7047258181) (lf 1071941932861472780) (lf 7047258181) (lf 7047258181)) (node (lf 3424537) (lf 9002749775282748817420) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4630683653) (lf 3309933) (lf 9076536757075279380502) (lf 4630683653)) (node (lf 15772000427) (lf 918828887084204048) (lf 15772000427) (lf 15772000427)) (node (lf 15503909063) (lf 1008918478394589230) (lf 15503909063) (lf 15503909063)) (node (lf 139104396091565) (lf 140754333909014) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 112710479093899) (lf 783715955829489692) (lf 1153022670817132582) (lf 112710479093899)) (node (lf 7717969971) (lf 963869286773194780) (lf 7717969971) (lf 7717969971)) (node (lf 1071978771065159878) (lf 15033958464) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 16443662515) (lf 1062957274601717828) (lf 16443662515) (lf 16443662515))) (node (node (lf 118208171532435) (lf 1080971124496269356) (lf 118208171532435) (lf 118208171532435)) (node (lf 7010591510958326464662) (lf 1135024764445753374) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101304989) (lf 698139315229851656) (lf 15101304989) (lf 15101304989)) (node (lf 14093884496544902529086) (lf 5460875831733246869512) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 352291) (lf 13691805772) (lf 352291) (lf 352291)) (node (lf 12684992669) (lf 963865989312004140) (lf 12684992669) (lf 12684992669)) (node (lf 16443547813) (lf 1130504671069667342) (lf 16443547813) (lf 16443547813)) (node (lf 3309861) (lf 9076861010750892507148) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2617319431) (lf 3506557) (lf 7305658340891777351716) (lf 2617319431)) (node (lf 130303739076749) (lf 109963377033232) (lf 130303739076749) (lf 130303739076749)) (node (lf 8560226109437932765320) (lf 900819993112264756) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 13503584177088541540398) (lf 1130537657895387172) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 9961448974183116652550) (lf 783715955963707422) (lf 8781587028970692018232) (lf 9961448974183116652550)) (node (lf 93091568025198314593222676) (lf 123159664885788) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16174948553) (lf 16107765872) (lf 16174948553) (lf 16174948553)) (node (lf 8523800691) (lf 1071965573368102982) (lf 8523800691) (lf 8523800691))) (node (node (lf 466967) (lf 1080971124630487086) (lf 466967) (lf 466967)) (node (lf 532537) (lf 109962841096238) (lf 532537) (lf 532537)) (node (lf 15101321425) (lf 1062934733338279944) (lf 15101321425) (lf 15101321425)) (node (lf 141304224686273) (lf 8781478916191355863048) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 99517413499013) (lf 138552827732092) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953575583) (lf 9371810775139363586092) (lf 12953575583) (lf 12953575583)) (node (lf 15638257831) (lf 1130538755930636302) (lf 15638257831) (lf 15638257831)) (node (lf 3424565) (lf 7305649321597894688782) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 90119) (lf 3293509) (lf 1153003977911222292) (lf 90119)) (node (lf 127005875364007) (lf 92369580179472) (lf 127005875364007) (lf 127005875364007)) (node (lf 680003) (lf 1144031964640034860) (lf 680003) (lf 680003)) (node (lf 1049465172316979368) (lf 1130533258775068692) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1140924423) (lf 100066497314832) (lf 9002893903664964468772) (lf 1140924423)) (node (lf 131403384971407) (lf 1835024) (lf 131403384971407) (lf 131403384971407)) (node (lf 130305886871693) (lf 1135030263480287284) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129856946257) (lf 1107976778201088038) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 5435957257) (lf 100066833752118) (lf 1153049061109858372) (lf 5435957257)) (node (lf 9002857884217955877012) (lf 7084333437505344225310) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076798001593970114710) (lf 1135030265090900044) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 974953) (lf 1130534363923857512) (lf 974953) (lf 974953))) (node (node (lf 14832345237) (lf 1080963977066709046) (lf 14832345237) (lf 14832345237)) (node (lf 1564843) (lf 1144019869743693888) (lf 1564843) (lf 1564843)) (node (lf 1990887) (lf 828747552983023628) (lf 1990887) (lf 1990887)) (node (lf 3211529) (lf 6051207673089068548108) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1335443) (lf 3514795) (lf 9002947938064399990804) (lf 1335443)) (node (lf 128105521160329) (lf 112161460944912) (lf 128105521160329) (lf 128105521160329)) (node (lf 1026930679425286276) (lf 105564793733166) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 62129722466349) (lf 936833944711200790) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 7453250302387237781643) (lf 131952334995472) (lf 8781695104366632828964) (lf 7453250302387237781643)) (node (lf 7583686673) (lf 1144006674798854172) (lf 7583686673) (lf 7583686673)) (node (lf 14027415695) (lf 1135024766056366134) (lf 14027415695) (lf 14027415695)) (node (lf 132507057856721) (lf 1098979474550980664) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 99516339626117) (lf 864785697394393132) (lf 9076897092324469669996) (lf 99516339626117)) (node (lf 105015777091751) (lf 1080973872335814686) (lf 105015777091751) (lf 105015777091751)) (node (lf 1728715) (lf 1135039061855010928) (lf 1728715) (lf 1728715)) (node (lf 14020088513050138345532) (lf 1130538762373087342) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 12953313437) (lf 1144019866924638272) (lf 12953313437) (lf 12953313437)) (node (lf 4094074909) (lf 17047027838) (lf 4094074909) (lf 4094074909)) (node (lf 7315693605) (lf 1107970729880502284) (lf 7315693605) (lf 7315693605)) (node (lf 3473693) (lf 7231952416195958210572) (lf 3473693) (lf 3473693)))) (node (node (node (lf 11074084997) (lf 3342703) (lf 7674674279463350894614) (lf 11074084997)) (node (lf 1417261) (lf 1080958476085461008) (lf 1417261) (lf 1417261)) (node (lf 114912455614661) (lf 15033810990) (lf 114912455614661) (lf 114912455614661)) (node (lf 130307497500845) (lf 1130504672546062372) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 112711552835717) (lf 109964250284060) (lf 1153052357631524902) (lf 112711552835717)) (node (lf 12282388627) (lf 1008906382558543900) (lf 12282388627) (lf 12282388627)) (node (lf 1071978771065127054) (lf 123159665180736) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 9224480056519836713138) (lf 1098986071620747332) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 118209782210711) (lf 810743601377476654) (lf 118209782210711) (lf 118209782210711)) (node (lf 9076653869361651826838) (lf 1144037461258649630) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1826911) (lf 747682759421771784) (lf 1826911) (lf 1826911)) (node (lf 141304358953199) (lf 1152999579059339272) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1400995) (lf 1753155) (lf 1400995) (lf 1400995)) (node (lf 4362592311) (lf 900818893063749676) (lf 4362592311) (lf 4362592311)) (node (lf 7449944167) (lf 1130512367651176462) (lf 7449944167) (lf 7449944167)) (node (lf 3227943) (lf 1153056753933271052) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4764852231) (lf 3408255) (lf 9002758795676143108132) (lf 4764852231)) (node (lf 1062944631225090188) (lf 109964048203792) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1679563) (lf 918844287226576948) (lf 1679563) (lf 1679563)) (node (lf 140203907735783) (lf 140754334023716) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10671480971) (lf 918823944785068062) (lf 8707908139066776682552) (lf 10671480971)) (node (lf 99517816152213) (lf 1080987066341130268) (lf 99517816152213) (lf 99517816152213)) (node (lf 132506252353741) (lf 131955758268528) (lf 132506252353741) (lf 132506252353741)) (node (lf 140204310421719) (lf 1107994370387132486) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 466953) (lf 864790095440904244) (lf 466953) (lf 466953)) (node (lf 106115288703145) (lf 1080959579355742254) (lf 106115288703145) (lf 106115288703145)) (node (lf 17248821457) (lf 1098963530357309448) (lf 17248821457) (lf 17248821457)) (node (lf 1157564759124345024) (lf 9002947931467330224136) (lf 1157564759124345024) (lf 1157564759124345024))) (node (node (lf 8412490009117514285188) (lf 138553498820732) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 17114325175) (lf 123158725492780) (lf 17114325175) (lf 17114325175)) (node (lf 16577781959) (lf 1130485979774369812) (lf 16577781959) (lf 16577781959)) (node (lf 3424567) (lf 8781388847497343172622) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1106053) (lf 3227975) (lf 7305649324896429572116) (lf 1106053)) (node (lf 8486285992611741450374) (lf 819741997224149008) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1728707) (lf 9372026947921477763116) (lf 1728707) (lf 1728707)) (node (lf 7449976939) (lf 1130538756333289492) (lf 7449976939) (lf 7449976939))) (node (node (lf 92368171745412) (lf 13423370256) (lf 8560181053094384680996) (lf 92368171745412)) (node (lf 131404458745999) (lf 131955757547536) (lf 131404458745999) (lf 131404458745999)) (node (lf 130306960629957) (lf 1008911881861595190) (lf 130306960629957) (lf 130306960629957)) (node (lf 7584211025) (lf 882806692436803640) (lf 7584211025) (lf 7584211025))) (node (node (lf 10134659219) (lf 112163273637964) (lf 1153055658313941062) (lf 10134659219)) (node (lf 65424767508519) (lf 900818892124225566) (lf 65424767508519) (lf 65424767508519)) (node (lf 778315) (lf 1835222) (lf 778315) (lf 778315)) (node (lf 7852597305) (lf 1130538761970434152) (lf 7852597305) (lf 7852597305))) (node (node (lf 1302559) (lf 1144014369366499382) (lf 1302559) (lf 1302559)) (node (lf 1466523) (lf 15034024104) (lf 1466523) (lf 1466523)) (node (lf 1925315) (lf 891797947766325260) (lf 1925315) (lf 1925315)) (node (lf 3178765) (lf 6125057699778824273932) (lf 3178765) (lf 3178765)))) (node (node (node (lf 872488965) (lf 3178857) (lf 9076861015148939018260) (lf 872488965)) (node (lf 8560118005452542083208) (lf 131952670539792) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 179225160597510) (lf 9371810776238875213870) (lf 179225160597510) (lf 179225160597510)) (node (lf 132507057873101) (lf 1062934734277804054) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 24740957921293) (lf 139648916504592) (lf 9076861023945032040484) (lf 24740957921293)) (node (lf 7583834129) (lf 7527046286976412385308) (lf 7583834129) (lf 7583834129)) (node (lf 16040730767) (lf 1144037462869262390) (lf 16040730767) (lf 16040730767)) (node (lf 1085498367919587536) (lf 140749837656120) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 98966046916740) (lf 918828892922937388) (lf 98966046916740) (lf 98966046916740)) (node (lf 135802102669479) (lf 1008918477320847390) (lf 135802102669479) (lf 135802102669479)) (node (lf 1663131) (lf 1144046261780856944) (lf 1663131) (lf 1663131)) (node (lf 141304224653533) (lf 140754334679156) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 12886196380) (lf 1638595) (lf 12886196380) (lf 12886196380)) (node (lf 8389107741) (lf 139652339400830) (lf 8389107741) (lf 8389107741)) (node (lf 15906709733) (lf 698139315632504846) (lf 15906709733) (lf 15906709733)) (node (lf 3408159) (lf 9076626823570268815372) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13221601413) (lf 3449251) (lf 1153035863883120662) (lf 13221601413)) (node (lf 7315234829) (lf 918829986595848208) (lf 7315234829) (lf 7315234829)) (node (lf 114912455614601) (lf 1080981569990950958) (lf 114912455614601) (lf 114912455614601)) (node (lf 8855504637150434525356) (lf 1130512369127571492) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 918828891447050372) (lf 1080953531236483100) (lf 9002893914660080746552) (lf 918828891447050372)) (node (lf 1482805) (lf 13423050780) (lf 1482805) (lf 1482805)) (node (lf 184723389906960) (lf 1080987068757049408) (lf 184723389906960) (lf 184723389906960)) (node (lf 139104664461493) (lf 140750642962500) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 963870386419851410) (lf 109964250431534) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 3825655861) (lf 918828893258481708) (lf 3825655861) (lf 3825655861)) (node (lf 17114603743) (lf 882790748243132424) (lf 17114603743) (lf 17114603743)) (node (lf 9408965512754617893054) (lf 8781316786604770230280) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 10773348923200854310916) (lf 16107044931) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 4228309039) (lf 1008905284120641580) (lf 4228309039) (lf 4228309039)) (node (lf 7449927751) (lf 1130531059349127182) (lf 7449927751) (lf 7449927751)) (node (lf 3391789) (lf 8559955861018387841038) (lf 3391789) (lf 3391789)))) (node (node (node (lf 9597689991) (lf 89620666875920) (lf 7305739405685070168100) (lf 9597689991)) (node (lf 1433647) (lf 1144019866924613648) (lf 1433647) (lf 1433647)) (node (lf 1663115) (lf 1135017069340753972) (lf 1663115) (lf 1663115)) (node (lf 140203907735727) (lf 891803996086911014) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 11745222791) (lf 123158389833758) (lf 1153049060304551992) (lf 11745222791)) (node (lf 103916265447573) (lf 774711505488019486) (lf 103916265447573) (lf 103916265447573)) (node (lf 14430134419) (lf 1135039060915486832) (lf 14430134419) (lf 14430134419)) (node (lf 140204310323383) (lf 1044949473161969744) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 253979) (lf 117659825102900) (lf 253979) (lf 253979)) (node (lf 105565532897448) (lf 12080971828) (lf 105565532897448) (lf 105565532897448)) (node (lf 942181) (lf 140747891343368) (lf 942181) (lf 942181)) (node (lf 1157563658807279808) (lf 6051171644292049518604) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 10846928735012479320070) (lf 1135039058432458864) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 9371810785588483047582) (lf 112161729380396) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 7584161895) (lf 1130494775867523092) (lf 7584161895) (lf 7584161895)) (node (lf 3440955) (lf 1153012773601722382) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1597573) (lf 3178833) (lf 1153012774004375572) (lf 1597573)) (node (lf 92919941079177) (lf 10603446288) (lf 92919941079177) (lf 92919941079177)) (node (lf 11953940561512599404548) (lf 98967723868206) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16040943819) (lf 1130493676490096662) (lf 16040943819) (lf 16040943819))) (node (node (lf 109962438189190) (lf 1335312) (lf 1153030367264423972) (lf 109962438189190)) (node (lf 1071961176664260750) (lf 963857192145109020) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8707854109071898132676) (lf 1008918478931460150) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7584161873) (lf 936849887965347896) (lf 7584161873) (lf 7584161873))) (node (node (lf 14161207443) (lf 131954482937968) (lf 8781713142954398154832) (lf 14161207443)) (node (lf 93696104730989123407855654) (lf 100066161770526) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1810643) (lf 16913268860) (lf 1810643) (lf 1810643)) (node (lf 1040507) (lf 1099008061853302892) (lf 1040507) (lf 1040507))) (node (node (lf 86441664369572064459407374) (lf 12885450816) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 2056347) (lf 13691584588) (lf 2056347) (lf 2056347)) (node (lf 8929278100447367282850) (lf 1044920335097200652) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3211535) (lf 7674584201973245181964) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1409392645) (lf 3342697) (lf 6125057705276382412822) (lf 1409392645)) (node (lf 3154485291) (lf 810742494416699408) (lf 3154485291) (lf 3154485291)) (node (lf 15503794375) (lf 123158725509166) (lf 15503794375) (lf 15503794375)) (node (lf 139104396091621) (lf 1098963531296833558) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 80999653353768227677749252) (lf 878288799225069596) (lf 1153055656032239652) (lf 80999653353768227677749252)) (node (lf 1369155863667130384) (lf 95667980976156) (lf 1369155863667130384) (lf 1369155863667130384)) (node (lf 16040845511) (lf 1080973874617516096) (lf 16040845511) (lf 16040845511)) (node (lf 1990771) (lf 936856485035114564) (lf 1990771) (lf 1990771))) (node (node (lf 2080563219) (lf 117659288231980) (lf 2080563219) (lf 2080563219)) (node (lf 135801968418967) (lf 138549069316126) (lf 135801968418967) (lf 135801968418967)) (node (lf 6241755165) (lf 630578716434595848) (lf 6241755165) (lf 6241755165)) (node (lf 9445872513900345000124) (lf 5534653800828964536328) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 15033958558) (lf 131954818703472) (lf 15033958558) (lf 15033958558)) (node (lf 16980123837) (lf 1144046258022760560) (lf 16980123837) (lf 16980123837)) (node (lf 16443613413) (lf 1130493675953225742) (lf 16443613413) (lf 16443613413)) (node (lf 3522847) (lf 8707800028486463782924) (lf 3522847) (lf 3522847)))) (node (node (node (lf 7231862348606289805445) (lf 3391869) (lf 1153052356557783062) (lf 7231862348606289805445)) (node (lf 130303739125925) (lf 1080959575597105168) (lf 130303739125925) (lf 130303739125925)) (node (lf 128106595131529) (lf 1135030263077634094) (lf 128106595131529) (lf 128106595131529)) (node (lf 1957999) (lf 1130533259848810532) (lf 1957999) (lf 1957999))) (node (node (lf 1171471) (lf 1144003926019784732) (lf 8781541992974418231352) (lf 1171471)) (node (lf 64324987297813) (lf 15033663516) (lf 64324987297813) (lf 64324987297813)) (node (lf 14027432137) (lf 9372026958916594040896) (lf 14027432137) (lf 14027432137)) (node (lf 134706416615604) (lf 1044943975603830854) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 3825393685) (lf 11677491246) (lf 3825393685) (lf 3825393685)) (node (lf 466999) (lf 1080958479844114476) (lf 466999) (lf 466999)) (node (lf 14967038111) (lf 936833943771676680) (lf 14967038111) (lf 14967038111)) (node (lf 141304358904033) (lf 1153003977105915912) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 125905692598437) (lf 17046986878) (lf 125905692598437) (lf 125905692598437)) (node (lf 8523341871) (lf 1008906383632285740) (lf 8523341871) (lf 8523341871)) (node (lf 6912794663) (lf 1130534357884059662) (lf 6912794663) (lf 6912794663)) (node (lf 3211569) (lf 1153003977508569102) (lf 3211569) (lf 3211569)))) (node (node (node (lf 10134610055) (lf 11275624464) (lf 8781478931584518651940) (lf 10134610055)) (node (lf 7449468967) (lf 15034023952) (lf 7449468967) (lf 7449468967)) (node (lf 59928820162573) (lf 1008918478797242420) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040943791) (lf 1044926383417786406) (lf 16040943791) (lf 16040943791))) (node (node (lf 1140973581) (lf 1134993975838007326) (lf 1153051259327840312) (lf 1140973581)) (node (lf 103915996881045) (lf 117659019755550) (lf 103915996881045) (lf 103915996881045)) (node (lf 118211661586583) (lf 131955086458956) (lf 118211661586583) (lf 118211661586583)) (node (lf 1144050111280365750) (lf 1071971070926241872) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 1269899) (lf 1135006073083625524) (lf 1269899) (lf 1269899)) (node (lf 417835) (lf 109963377967158) (lf 417835) (lf 417835)) (node (lf 843811) (lf 639588121155059724) (lf 843811) (lf 843811)) (node (lf 3219847) (lf 9076437672385918910476) (lf 3219847) (lf 3219847))) (node (node (lf 88859811120685952352403462) (lf 1144052854756982908) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 17248559295) (lf 9371864818334892130348) (lf 17248559295) (lf 17248559295)) (node (lf 128108608430249) (lf 1130511268542185492) (lf 128108608430249) (lf 128108608430249)) (node (lf 3375425) (lf 9076626824669780443150) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 90117) (lf 3178821) (lf 1153052356020912142) (lf 90117)) (node (lf 127005875314855) (lf 10469212176) (lf 127005875314855) (lf 127005875314855)) (node (lf 565315) (lf 123159665016876) (lf 565315) (lf 565315)) (node (lf 1080992019110461640) (lf 1044920335634071572) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 13356032135) (lf 95668450738192) (lf 7674728330355460833316) (lf 13356032135)) (node (lf 91277957943849737030778894) (lf 123158993141776) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 100344827939109294114897932) (lf 123159665082420) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9372026984762366017710) (lf 1130534359494672422) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1140957193) (lf 95668786282531) (lf 1153055657374416952) (lf 1140957193)) (node (lf 9002857885867424759972) (lf 94568603549726) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1108007568553951382) (lf 1135024767532761164) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 7986913385) (lf 1062977065811017832) (lf 7986913385) (lf 7986913385))) (node (node (lf 10478164998020038606860) (lf 117659959320630) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1548443) (lf 117660630450240) (lf 1548443) (lf 1548443)) (node (lf 1876163) (lf 1130493675819008012) (lf 1876163) (lf 1876163)) (node (lf 3547567) (lf 7674512144379207122956) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1204363) (lf 3391835) (lf 1153022669609173012) (lf 1204363)) (node (lf 101716168319113) (lf 100066832859152) (lf 101716168319113) (lf 101716168319113)) (node (lf 1026932878649893058) (lf 1008906383766503470) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 68726792478797) (lf 1130511268676403222) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 11476770955) (lf 14362894352) (lf 9076734923155465437220) (lf 11476770955)) (node (lf 7583686701) (lf 11275567132) (lf 7583686701) (lf 7583686701)) (node (lf 8707854109071898083468) (lf 139650191573046) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507192074449) (lf 1130533261190987832) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 29139004465171) (lf 878297596391964716) (lf 9076897090125446414440) (lf 29139004465171)) (node (lf 101717107957927) (lf 13423067166) (lf 101717107957927) (lf 101717107957927)) (node (lf 1827019) (lf 131956429471856) (lf 1827019) (lf 1827019)) (node (lf 2072701) (lf 1099009161364930670) (lf 2072701) (lf 2072701))) (node (node (lf 14966579343) (lf 1080969474624847936) (lf 14966579343) (lf 14966579343)) (node (lf 4362575901) (lf 1835176) (lf 4362575901) (lf 4362575901)) (node (lf 7047258149) (lf 1130534357749841932) (lf 7047258149) (lf 7047258149)) (node (lf 3375389) (lf 9076536751577721241612) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4630814725) (lf 3162479) (lf 1153011674626949142) (lf 4630814725)) (node (lf 11745452171) (lf 11543085072) (lf 11745452171) (lf 11745452171)) (node (lf 14430036103) (lf 8855355985369596788782) (lf 14430036103) (lf 14430036103)) (node (lf 132507057627309) (lf 747687708499165220) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 112711552835723) (lf 878297595318222876) (lf 1153029267886997542) (lf 112711552835723)) (node (lf 12282405043) (lf 1008905283046899740) (lf 12282405043) (lf 12282405043)) (node (lf 999913480043151502) (lf 131954281152576) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 16577880275) (lf 1130533261996294212) (lf 16577880275) (lf 16577880275))) (node (node (lf 118209782145171) (lf 1135001675037114412) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076653869361651925158) (lf 1144031963700510750) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16980353229) (lf 698140414741495816) (lf 16980353229) (lf 16980353229)) (node (lf 14093884496544902398014) (lf 5534662808028219293704) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 417827) (lf 117661435715660) (lf 417827) (lf 417827)) (node (lf 16980091053) (lf 1008901985585709100) (lf 16980091053) (lf 16980091053)) (node (lf 15369543845) (lf 882790748645785614) (lf 15369543845) (lf 15369543845)) (node (lf 3326245) (lf 1153051256375050252) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4764803079) (lf 3539325) (lf 7674593222366639472676) (lf 4764803079)) (node (lf 130304812884109) (lf 918834384642424848) (lf 130304812884109) (lf 130304812884109)) (node (lf 1044945627757707400) (lf 963870387895451700) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 140203907735787) (lf 1107975678689460260) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 9961448981879765196810) (lf 810737553727979550) (lf 9002947957855609290808) (lf 9961448981879765196810)) (node (lf 101716973740197) (lf 1080981568782991388) (lf 101716973740197) (lf 101716973740197)) (node (lf 16175079633) (lf 16913072252) (lf 16175079633) (lf 16175079633)) (node (lf 8523800679) (lf 1130534361642156102) (lf 8523800679) (lf 8523800679))) (node (node (lf 3825377289) (lf 1135002774548742190) (lf 3825377289) (lf 3825377289)) (node (lf 106115288719541) (lf 918829992770109486) (lf 106115288719541) (lf 106115288719541)) (node (lf 17248821471) (lf 1130533257969762312) (lf 17248821471) (lf 17248821471)) (node (lf 141304224555201) (lf 9002839845076273135624) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 125906229502117) (lf 139652339359870) (lf 125906229502117) (lf 125906229502117)) (node (lf 17114341567) (lf 918844286689706028) (lf 17114341567) (lf 17114341567)) (node (lf 16577847527) (lf 140747891392526) (lf 16577847527) (lf 16577847527)) (node (lf 3506485) (lf 7674584203072756809742) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 286727) (lf 3342661) (lf 6125057704176870785044) (lf 286727)) (node (lf 127005338427527) (lf 774706000279355408) (lf 127005338427527) (lf 127005338427527)) (node (lf 1614019) (lf 1080987067414872108) (lf 1614019) (lf 1614019)) (node (lf 1080992019110232232) (lf 1071941933398343700) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 1188959098322862084) (lf 105564055535632) (lf 9076680879959936892964) (lf 1188959098322862084)) (node (lf 105015105872015) (lf 16107044880) (lf 105015105872015) (lf 105015105872015)) (node (lf 130306155323589) (lf 1144037462735044660) (lf 130306155323589) (lf 130306155323589)) (node (lf 7584211053) (lf 1130538757541249062) (lf 7584211053) (lf 7584211053))) (node (node (lf 10035389073414974177288) (lf 105564391891008) (lf 9076861041537218084932) (lf 10035389073414974177288)) (node (lf 9002857885867424645268) (lf 95668115193886) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 778333) (lf 1144037464345657420) (lf 778333) (lf 778333)) (node (lf 7986815033) (lf 1099005862830047336) (lf 7986815033) (lf 7986815033))) (node (node (lf 14832345229) (lf 1135007172595253302) (lf 14832345229) (lf 14832345229)) (node (lf 1564827) (lf 112163609182284) (lf 1564827) (lf 1564827)) (node (lf 1892547) (lf 1130504670935449612) (lf 1892547) (lf 1892547)) (node (lf 3227913) (lf 6789077436038792790028) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1597587) (lf 3162467) (lf 1153035863748902932) (lf 1597587)) (node (lf 828755251310133384) (lf 1376272) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1026932878448541828) (lf 963875885051019310) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 68726792233005) (lf 1130517865746268182) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1155085) (lf 131954482479120) (lf 9003056033251550101540) (lf 1155085)) (node (lf 4362444817) (lf 6420241642551826022428) (lf 4362444817) (lf 4362444817)) (node (lf 14966988999) (lf 1144031965311123510) (lf 14966988999) (lf 14966988999)) (node (lf 141303419347153) (lf 1130537659237564472) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 810733704834072708) (lf 109962706837548) (lf 1153056760375722092) (lf 810733704834072708)) (node (lf 105015777091735) (lf 1135017067864358942) (lf 105015777091735) (lf 105015777091735)) (node (lf 2056403) (lf 1144046261109768304) (lf 2056403) (lf 2056403)) (node (lf 114852565098911132447113276) (lf 140753461534830) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 15100797085) (lf 112163609141324) (lf 15100797085) (lf 15100797085)) (node (lf 8389107765) (lf 15034138792) (lf 8389107765) (lf 8389107765)) (node (lf 7852564549) (lf 1130538755796418572) (lf 7852564549) (lf 7852564549)) (node (lf 3490077) (lf 7674674273965792755724) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13221568645) (lf 3482023) (lf 9002839852772854530070) (lf 13221568645)) (node (lf 3020251173) (lf 1144008871808172048) (lf 3020251173) (lf 3020251173)) (node (lf 128106595147973) (lf 131953073193006) (lf 128106595147973) (lf 128106595147973)) (node (lf 139104127393965) (lf 882795697320525860) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 112711552966797) (lf 10940022812) (lf 1153055656166457382) (lf 112711552966797)) (node (lf 16308953267) (lf 105563585773596) (lf 16308953267) (lf 16308953267)) (node (lf 1071978770662473870) (lf 1080981571198910528) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 2007157) (lf 1130537660042870852) (lf 2007157) (lf 2007157))) (node (node (lf 118209782145159) (lf 819750800632234030) (lf 118209782145159) (lf 118209782145159)) (node (lf 9076653868811560468630) (lf 783720904437121068) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8523603999) (lf 1130494775062216712) (lf 8523603999) (lf 8523603999)) (node (lf 141304358953183) (lf 5534689829625983565832) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 1466531) (lf 1835171) (lf 1466531) (lf 1466531)) (node (lf 4362592303) (lf 7527082324569524437036) (lf 4362592303) (lf 4362592303)) (node (lf 7986815079) (lf 936833944174329870) (lf 7986815079) (lf 7986815079)) (node (lf 3309863) (lf 6051198666989325418510) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2617434119) (lf 3441023) (lf 9076545771971115532324) (lf 2617434119)) (node (lf 1062952877763674252) (lf 12885426192) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 15772262603) (lf 13423247412) (lf 15772262603) (lf 15772262603)) (node (lf 16175194343) (lf 1130504672680280102) (lf 16175194343) (lf 16175194343))) (node (node (lf 11745222795) (lf 10940039198) (lf 8781695115361749106744) (lf 11745222795)) (node (lf 134702322573477) (lf 1135030261869674524) (lf 134702322573477) (lf 134702322573477)) (node (lf 132506252353737) (lf 138552828035196) (lf 132506252353737) (lf 132506252353737)) (node (lf 140204310421687) (lf 1130538759688732742) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1261038683465875464) (lf 12080930868) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 864792845495992488) (lf 864790095776448564) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1153045214564942032) (lf 1130537656016338952) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 1157564759124213952) (lf 1153035862943596552) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 8412526037914533249156) (lf 138553499082876) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12819226783) (lf 1080973873275338796) (lf 12819226783) (lf 12819226783)) (node (lf 16577781927) (lf 738675560972320788) (lf 16577781927) (lf 16577781927)) (node (lf 3522871) (lf 9002749776382260445198) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1138821) (lf 3293511) (lf 7674584206371291693076) (lf 1138821)) (node (lf 8486322021408760414342) (lf 864777994168942608) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1613893) (lf 9372080991117006307372) (lf 1613893) (lf 1613893)) (node (lf 16040960235) (lf 140747891441684) (lf 16040960235) (lf 16040960235))) (node (node (lf 109960357789828) (lf 112155286593552) (lf 8707755005684329529380) (lf 109960357789828)) (node (lf 855780147877691534) (lf 139653010145296) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 121509793800333) (lf 13423263798) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129722695761) (lf 1130511270958104632) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12013707411) (lf 1597608) (lf 8707908152260916215888) (lf 12013707411)) (node (lf 65424767508503) (lf 98966650126366) (lf 65424767508503) (lf 65424767508503)) (node (lf 778267) (lf 16107880560) (lf 778267) (lf 778267)) (node (lf 958521) (lf 140754334580840) (lf 958521) (lf 958521))) (node (node (lf 10551816850382935736334) (lf 109964049014848) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 2056371) (lf 131954818482288) (lf 2056371) (lf 2056371)) (node (lf 1925283) (lf 1130512367516958732) (lf 1925283) (lf 1925283)) (node (lf 3195149) (lf 6789140486433576091660) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1409359877) (lf 3211625) (lf 1153052356423565332) (lf 1409359877)) (node (lf 1044936279962468488) (lf 138549740404752) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1468229558381068294) (lf 918844286823923758) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 132507057873069) (lf 1130533258909286422) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 42333143965709) (lf 139646432993296) (lf 1153051257985663012) (lf 42333143965709)) (node (lf 1369129474180087824) (lf 94568469331996) (lf 1369129474180087824) (lf 1369129474180087824)) (node (lf 16040681671) (lf 9372026953419035902006) (lf 16040681671) (lf 16040681671)) (node (lf 1153054011731837136) (lf 140754334187576) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 810733704834072708) (lf 918841537910636588) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 135802102669463) (lf 14362591262) (lf 135802102669463) (lf 135802102669463)) (node (lf 9224371956932425629850) (lf 1144052858850623612) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 141304224653501) (lf 140754334695542) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 15033680028) (lf 14362935331) (lf 15033680028) (lf 15033680028)) (node (lf 12953559221) (lf 131956429095024) (lf 12953559221) (lf 12953559221)) (node (lf 16443580645) (lf 698140415144149006) (lf 16443580645) (lf 16443580645)) (node (lf 3440927) (lf 1153022669072302092) (lf 3440927) (lf 3440927)))) (node (node (node (lf 11074183301) (lf 3187075) (lf 1153049058022850582) (lf 11074183301)) (node (lf 59926403915789) (lf 11677319184) (lf 59926403915789) (lf 59926403915789)) (node (lf 128106595147913) (lf 1135024765519495214) (lf 128106595147913) (lf 128106595147913)) (node (lf 9298240007368015970476) (lf 1044925283906158628) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 918828892453707914) (lf 1080949679992627228) (lf 1153029269094957112) (lf 918828892453707914)) (node (lf 31339638464533) (lf 112160655638556) (lf 31339638464533) (lf 31339638464533)) (node (lf 1513271052884082704) (lf 1135030264285593664) (lf 1513271052884082704) (lf 1513271052884082704)) (node (lf 138554908754148) (lf 140754334285892) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 963870385950048390) (lf 918829992434565166) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 3825655861) (lf 11544100908) (lf 3825655861) (lf 3825655861)) (node (lf 15101321375) (lf 1130511267736879112) (lf 15101321375) (lf 15101321375)) (node (lf 141304359002353) (lf 1153002877594271752) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 10773348927598900822020) (lf 16107724912) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 4228309023) (lf 8855247897879028072492) (lf 4228309023) (lf 4228309023)) (node (lf 7449927719) (lf 1062934733740933134) (lf 7449927719) (lf 7449927719)) (node (lf 3457325) (lf 6051207674188580175886) (lf 3457325) (lf 3457325)))) (node (node (node (lf 10134560903) (lf 85766403489808) (lf 7674674287159932289060) (lf 10134560903)) (node (lf 3154468903) (lf 112163608428560) (lf 3154468903) (lf 3154468903)) (node (lf 1679437) (lf 1144024268595511348) (lf 1679437) (lf 1679437)) (node (lf 16175194287) (lf 1130512369261789222) (lf 16175194287) (lf 16175194287))) (node (node (lf 11745353871) (lf 1080953531370700830) (lf 8781713129760258621496) (lf 11745353871)) (node (lf 101716973625493) (lf 819747501761806366) (lf 101716973625493) (lf 101716973625493)) (node (lf 16309182611) (lf 1144052857240010876) (lf 16309182611) (lf 16309182611)) (node (lf 140204310192311) (lf 1130531063778312272) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1286299) (lf 123157383241780) (lf 1286299) (lf 1286299)) (node (lf 105565532881064) (lf 117659825143860) (lf 105565532881064) (lf 105565532881064)) (node (lf 827459) (lf 140754333794312) (lf 827459) (lf 827459)) (node (lf 3162371) (lf 6789041407241773760524) (lf 3162371) (lf 3162371))) (node (node (lf 10847144912193109418018) (lf 1135039060579942512) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1581121) (lf 963882481986666540) (lf 1581121) (lf 1581121)) (node (lf 1621357445551800420) (lf 828747553519894548) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3506491) (lf 7674674275065304383502) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1138823) (lf 3211601) (lf 7674674278363839266836) (lf 1138823)) (node (lf 128104447402149) (lf 117658347618320) (lf 128104447402149) (lf 128104447402149)) (node (lf 1459221259480481796) (lf 963869287981154350) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040943787) (lf 747682760361295894) (lf 16040943787) (lf 16040943787))) (node (node (lf 109962438189188) (lf 548880) (lf 8560226089090658467876) (lf 109962438189188)) (node (lf 1071961176664227982) (lf 1008893188418813980) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8117504253868195217548) (lf 14362787894) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132507192107241) (lf 1130517868027969592) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14161436819) (lf 138549740724348) (lf 9076861048134287851600) (lf 14161436819)) (node (lf 93696104730989123407855638) (lf 963870386419056670) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1810635) (lf 17047486590) (lf 1810635) (lf 1810635)) (node (lf 2072827) (lf 1130537662727225452) (lf 2072827) (lf 2072827))) (node (node (lf 10671546511) (lf 117660630409280) (lf 10671546511) (lf 10671546511)) (node (lf 9224227824150015983770) (lf 117661435756620) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1876069) (lf 1130531059214909452) (lf 1876069) (lf 1876069)) (node (lf 3244303) (lf 8560027917512914272268) (lf 3244303) (lf 3244303)))) (node (node (node (lf 2483134469) (lf 3178861) (lf 7231862349700968775702) (lf 2483134469)) (node (lf 90068884478223274941366282) (lf 819749693805658128) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13490512007) (lf 1080973873409556526) (lf 13490512007) (lf 13490512007)) (node (lf 132507057823949) (lf 1130537656955863062) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 81000833945388945089052676) (lf 92369916755996) (lf 7674674288259443916838) (lf 81000833945388945089052676)) (node (lf 1369155863667114000) (lf 963865988238262300) (lf 1369155863667114000) (lf 1369155863667114000)) (node (lf 14966907023) (lf 112163071557696) (lf 14966907023) (lf 14966907023)) (node (lf 7986913395) (lf 1130517868833275972) (lf 7986913395) (lf 7986913395))) (node (node (lf 3691241495) (lf 123156846370860) (lf 3691241495) (lf 3691241495)) (node (lf 105015642742935) (lf 139648580960286) (lf 105015642742935) (lf 105015642742935)) (node (lf 8389369885) (lf 698134917183275016) (lf 8389369885) (lf 8389369885)) (node (lf 9445872513899808129212) (lf 6789032397843495747592) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 15033958556) (lf 138551888470140) (lf 15033958556) (lf 15033958556)) (node (lf 12685058221) (lf 7084333445201925619756) (lf 12685058221) (lf 12685058221)) (node (lf 15906676933) (lf 747682759824424974) (lf 15906676933) (lf 15906676933)) (node (lf 3178789) (lf 9076734909961325903884) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1105927) (lf 3416479) (lf 1153055655092715542) (lf 1105927)) (node (lf 130303739125901) (lf 1144009971319816208) (lf 130303739125901) (lf 130303739125901)) (node (lf 128107132035209) (lf 1144037462332391470) (lf 128107132035209) (lf 128107132035209)) (node (lf 69826572574767) (lf 1071946881670430756) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 25840603766799) (lf 1144021518205829148) (lf 1153030368606601272) (lf 25840603766799)) (node (lf 93089501971846011145191444) (lf 131951865233436) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 15101206733) (lf 13691846732) (lf 15101206733) (lf 15101206733)) (node (lf 1135041812513980596) (lf 1130531063107223622) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 188437) (lf 123156980588590) (lf 188437) (lf 188437)) (node (lf 4362543157) (lf 810743601713020974) (lf 4362543157) (lf 4362543157)) (node (lf 2089183) (lf 1130517864806744072) (lf 2089183) (lf 2089183)) (node (lf 141304358904001) (lf 7674584199774221926408) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 99517145063557) (lf 17046683715) (lf 99517145063557) (lf 99517145063557)) (node (lf 8523341855) (lf 963875884916801580) (lf 8523341855) (lf 8523341855)) (node (lf 16040927463) (lf 1098963530759962638) (lf 16040927463) (lf 16040927463)) (node (lf 3244337) (lf 6125057700878335901710) (lf 3244337) (lf 3244337)))) (node (node (node (lf 11208351879) (lf 13087604752) (lf 9002839860469435924516) (lf 11208351879)) (node (lf 7449468943) (lf 131954818023440) (lf 7449468943) (lf 7449468943)) (node (lf 59928551661581) (lf 15033860148) (lf 59928551661581) (lf 59928551661581)) (node (lf 17114718439) (lf 1130531060959739942) (lf 17114718439) (lf 17114718439))) (node (node (lf 44531361898509) (lf 1135014319085289502) (lf 9003083065844430651448) (lf 44531361898509)) (node (lf 134702859460773) (lf 123156577894430) (lf 134702859460773) (lf 134702859460773)) (node (lf 135804116164759) (lf 138552156323916) (lf 135804116164759) (lf 135804116164759)) (node (lf 1144050111280234678) (lf 1130534362313244752) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 1286173) (lf 1144013272338382900) (lf 1286173) (lf 1286173)) (node (lf 94905178124558540946620442) (lf 117659959361590) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 106994141370981130044981282) (lf 698139315498287116) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3227907) (lf 1152999579327774732) (lf 3227907) (lf 3227907))) (node (node (lf 100617059377319) (lf 1144052856904466556) (lf 100617059377319) (lf 100617059377319)) (node (lf 12953559225) (lf 15033794604) (lf 12953559225) (lf 12953559225)) (node (lf 132506789388489) (lf 891797948303196180) (lf 132506789388489) (lf 132506789388489)) (node (lf 3408193) (lf 1153022669206519822) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 286725) (lf 3195205) (lf 6789077440436839301140) (lf 286725)) (node (lf 127004935774343) (lf 123155771523088) (lf 127004935774343) (lf 127004935774343)) (node (lf 581699) (lf 1080981569856733228) (lf 581699) (lf 581699)) (node (lf 1080992019110461608) (lf 1130531059751780372) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 7305658333200028598407) (lf 107214061027344) (lf 8560172045895129923620) (lf 7305658333200028598407)) (node (lf 96218744414351) (lf 1080976068271767568) (lf 96218744414351) (lf 96218744414351)) (node (lf 130305886871749) (lf 1080981570393604148) (lf 130305886871749) (lf 130305886871749)) (node (lf 1974385) (lf 1098969578946330662) (lf 1974385) (lf 1974385))) (node (node (lf 44531361882121) (lf 95668787241006) (lf 1153056756886061112) (lf 44531361882121)) (node (lf 9002857885867424759956) (lf 963864888860835870) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1108003719927611542) (lf 1144031966787518540) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 974965) (lf 1130533264412213352) (lf 974965) (lf 974965))) (node (node (lf 10537312397) (lf 123157517459510) (lf 10537312397) (lf 10537312397)) (node (lf 2056381) (lf 123158188589120) (lf 2056381) (lf 2056381)) (node (lf 1876131) (lf 747682759690207244) (lf 1876131) (lf 1876131)) (node (lf 3383707) (lf 8707529812508821061644) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1335435) (lf 3539291) (lf 1153029266679037972) (lf 1335435)) (node (lf 128105521160357) (lf 105564391079952) (lf 128105521160357) (lf 128105521160357)) (node (lf 918844288368394372) (lf 8855256906177794457646) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 68727060930637) (lf 891797948437413910) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 11476787339) (lf 15033720848) (lf 1153035864822644772) (lf 11476787339)) (node (lf 4362461201) (lf 117659019739164) (lf 4362461201) (lf 4362461201)) (node (lf 14027415751) (lf 123159665098806) (lf 14027415751) (lf 14027415751)) (node (lf 141303419363537) (lf 1071957876786708536) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 3557007381) (lf 810742501865848876) (lf 1153055660595642472) (lf 3557007381)) (node (lf 101717107957911) (lf 117661167239198) (lf 101717107957911) (lf 101717107957911)) (node (lf 2056415) (lf 138553499238524) (lf 2056415) (lf 2056415)) (node (lf 14020088513050675347516) (lf 1130537662861443182) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 105014031999119) (lf 1135012670153392192) (lf 105014031999119) (lf 105014031999119)) (node (lf 8389140541) (lf 16107503728) (lf 8389140541) (lf 8389140541)) (node (lf 7852630117) (lf 1098963530625744908) (lf 7852630117) (lf 7852630117)) (node (lf 3391773) (lf 1153011673955860492) (lf 3391773) (lf 3391773)))) (node (node (node (lf 9463472261) (lf 3244399) (lf 9076545764274534137878) (lf 9463472261)) (node (lf 15772016811) (lf 117659287257104) (lf 15772016811) (lf 15772016811)) (node (lf 15503777927) (lf 9298077843139431333934) (lf 15503777927) (lf 15503777927)) (node (lf 139104127590605) (lf 1130494776941264932) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 95118293049477) (lf 810737553593761820) (lf 1153035864956862502) (lf 95118293049477)) (node (lf 12148170899) (lf 100066027552796) (lf 12148170899) (lf 12148170899)) (node (lf 1071971074081079438) (lf 138551351017536) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 16577880243) (lf 1071964473856475204) (lf 16577880243) (lf 16577880243))) (node (node (lf 100615985488007) (lf 1135014320024813612) (lf 100615985488007) (lf 100615985488007)) (node (lf 9076653869361651925142) (lf 1080987066475347998) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14832738461) (lf 738675560167014408) (lf 14832738461) (lf 14832738461)) (node (lf 14093884496544365527102) (lf 6789041405042750504968) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1351843) (lf 1080976073842098252) (lf 1351843) (lf 1351843)) (node (lf 16980091037) (lf 8855220876281263800364) (lf 16980091037) (lf 16980091037)) (node (lf 9003074085041038983332) (lf 1130511268139532302) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3162407) (lf 1153052355886694412) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1543626759) (lf 3359103) (lf 8560036937906308562980) (lf 1543626759)) (node (lf 846771849111306380) (lf 12214255632) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1044949476249747592) (lf 1008906384169156660) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16175194347) (lf 1130538757407031332) (lf 16175194347) (lf 16175194347))) (node (node (lf 9961448981879765196806) (lf 819744752982736926) (lf 9076734934150581715000) (lf 9961448981879765196806)) (node (lf 101716973740181) (lf 1135024764311535644) (lf 101716973740181) (lf 101716973740181)) (node (lf 123709085556937) (lf 17047289982) (lf 123709085556937) (lf 123709085556937)) (node (lf 8523800631) (lf 1098987171132375110) (lf 8523800631) (lf 8523800631))) (node (node (lf 172041) (lf 1144009973803499566) (lf 172041) (lf 172041)) (node (lf 101717107974313) (lf 11678318638) (lf 101717107974313) (lf 101717107974313)) (node (lf 15101305041) (lf 1071941932593037320) (lf 15101305041) (lf 15101305041)) (node (lf 141303419248833) (lf 9076626821371245559816) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 6641602578041397330052) (lf 131956429054064) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12819292335) (lf 13423181868) (lf 12819292335) (lf 12819292335)) (node (lf 16040911047) (lf 140754333843470) (lf 16040911047) (lf 16040911047)) (node (lf 3359031) (lf 8560027918612425900046) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 548871) (lf 3162439) (lf 6789140490831622602772) (lf 548871)) (node (lf 6715398561535624495238) (lf 783713199668314128) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1630403) (lf 1135030262943416364) (lf 1630403) (lf 1630403)) (node (lf 1080992018976014504) (lf 1130534358286712852) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 110512261111943) (lf 107215269134352) (lf 1153029267752779812) (lf 110512261111943)) (node (lf 131404458746023) (lf 16912449552) (lf 131404458746023) (lf 131404458746023)) (node (lf 114912724033677) (lf 7527136373262611120182) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129856913489) (lf 140748629696550) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1204243) (lf 13423149219) (lf 1153052359644790852) (lf 1204243)) (node (lf 1499191) (lf 963865988372480030) (lf 1499191) (lf 1499191)) (node (lf 761931) (lf 9372026965513663807564) (lf 761931) (lf 761931)) (node (lf 974905) (lf 1130537662458789992) (lf 974905) (lf 974905))) (node (node (lf 121506572181645) (lf 1135014320695902262) (lf 121506572181645) (lf 121506572181645)) (node (lf 2056383) (lf 1638568) (lf 2056383) (lf 2056383)) (node (lf 1892515) (lf 882790748511567884) (lf 1892515) (lf 1892515)) (node (lf 3293449) (lf 8707538819708075819020) (lf 3293449) (lf 3293449)))) (node (node (node (lf 7158066364012550996100) (lf 3195235) (lf 8781695095570539806740) (lf 7158066364012550996100)) (node (lf 1044936279962468516) (lf 14362673168) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1630279) (lf 1008911881324724270) (lf 1630279) (lf 1630279)) (node (lf 110016382146554406048989228) (lf 1044920335768289302) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 24740957888523) (lf 138549404860432) (lf 9076843009546522525732) (lf 24740957888523)) (node (lf 7583834157) (lf 6641602571436743295004) (lf 7583834157) (lf 7583834157)) (node (lf 16040730823) (lf 1080987068085960758) (lf 16040730823) (lf 16040730823)) (node (lf 141303419314385) (lf 1130538758749208632) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 85771907383428) (lf 109962706051116) (lf 85771907383428) (lf 85771907383428)) (node (lf 135802505339063) (lf 112160789856286) (lf 135802505339063) (lf 135802505339063)) (node (lf 1728667) (lf 1144052858179534972) (lf 1728667) (lf 1728667)) (node (lf 141304224719085) (lf 140754334629998) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 15101075615) (lf 112163609403468) (lf 15101075615) (lf 15101075615)) (node (lf 4094009373) (lf 131955758006384) (lf 4094009373) (lf 4094009373)) (node (lf 7852564517) (lf 140747891376140) (lf 7852564517) (lf 7852564517)) (node (lf 3522845) (lf 8707691942095406694412) (lf 3522845) (lf 3522845)))) (node (node (node (lf 10000375941) (lf 3252619) (lf 1153022669743390742) (lf 10000375941)) (node (lf 3020201997) (lf 864786790262095888) (lf 3020201997) (lf 3020201997)) (node (lf 110514274869385) (lf 138550143057966) (lf 110514274869385) (lf 110514274869385)) (node (lf 9298240007368016167116) (lf 1130511269615927332) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 774704907278172292) (lf 10469531676) (lf 7674728341350577111096) (lf 774704907278172292)) (node (lf 16308920467) (lf 1008911880116764700) (lf 16308920467) (lf 16308920467)) (node (lf 1712209) (lf 1135024766727454784) (lf 1712209) (lf 1712209)) (node (lf 8389566517) (lf 1107993270875504708) (lf 8389566517) (lf 8389566517))) (node (node (lf 819742003734659206) (lf 864786796906020910) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1515577) (lf 864785697729937452) (lf 1515577) (lf 1515577)) (node (lf 15101321431) (lf 828747552714588168) (lf 15101321431) (lf 15101321431)) (node (lf 9445881521099733975230) (lf 6789068426640514777096) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1351717) (lf 1835075) (lf 1351717) (lf 1351717)) (node (lf 4362592287) (lf 98967589650476) (lf 4362592287) (lf 4362592287)) (node (lf 7047274567) (lf 1130517865209397262) (lf 7047274567) (lf 7047274567)) (node (lf 3326247) (lf 6789068429939049660430) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4764917767) (lf 3506559) (lf 1153012775078117412) (lf 4764917767)) (node (lf 8707709974640019669132) (lf 123158187737104) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13758980235) (lf 123158725558324) (lf 13758980235) (lf 13758980235)) (node (lf 132507192058031) (lf 882796796832153638) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 96217938911367) (lf 10603749406) (lf 9003056044246666379320) (lf 96217938911367)) (node (lf 134702322573461) (lf 1144037461124431900) (lf 134702322573461) (lf 134702322573461)) (node (lf 1080987069898653896) (lf 139652339662974) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 135805995245751) (lf 140750777180230) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1269787) (lf 12080144436) (lf 1269787) (lf 1269787)) (node (lf 105565532897460) (lf 109963243749428) (lf 105565532897460) (lf 105565532897460)) (node (lf 843877) (lf 1107970729612066824) (lf 843877) (lf 843877)) (node (lf 9482770506746634698944) (lf 9076861008551869251592) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 8412526040113556504708) (lf 139653010448510) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 17114325167) (lf 1135017068803883052) (lf 17114325167) (lf 17114325167)) (node (lf 15503777959) (lf 1130493676355878932) (lf 15503777959) (lf 15503777959)) (node (lf 3359035) (lf 9076536752677232869390) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1204357) (lf 3342663) (lf 8560027921910960783380) (lf 1204357)) (node (lf 8486322024707295297670) (lf 109961766223888) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1459221259950268482) (lf 900818893197967406) (lf 1459221259950268482) (lf 1459221259950268482)) (node (lf 15906726091) (lf 140754333892628) (lf 15906726091) (lf 15906726091))) (node (node (lf 900812293645844612) (lf 112161125400592) (lf 9002902910864219226148) (lf 900812293645844612)) (node (lf 1071961176664260774) (lf 756691609286066204) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 130305886822541) (lf 123158725574710) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584194665) (lf 891813891691561016) (lf 7584194665) (lf 7584194665))) (node (node (lf 14161191059) (lf 15033761955) (lf 8781695128555888640080) (lf 14161191059)) (node (lf 65424633159703) (lf 963869286907412510) (lf 65424633159703) (lf 65424633159703)) (node (lf 104576584825608356753915930) (lf 17047404670) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 860217) (lf 1071986464089030764) (lf 860217) (lf 860217))) (node (node (lf 10551960982613777399830) (lf 918839888039215168) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1400987) (lf 138551888248956) (lf 1400987) (lf 1400987)) (node (lf 1990851) (lf 936833944040112140) (lf 1990851) (lf 1990851)) (node (lf 3244301) (lf 7231862344203410636812) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2483101701) (lf 3228009) (lf 1153055654958497812) (lf 2483101701)) (node (lf 1044936279962452104) (lf 139649252048912) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1468229558381068294) (lf 13423198254) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 139104127639725) (lf 1071941933532561430) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 42334217707533) (lf 734173611149213724) (lf 9076870031144286797860) (lf 42334217707533)) (node (lf 1369155863667130412) (lf 963864888726618140) (lf 1369155863667130412) (lf 1369155863667130412)) (node (lf 13624729743) (lf 13423345728) (lf 13624729743) (lf 13624729743)) (node (lf 1153054011731804368) (lf 891820488761327684) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 98966516703364) (lf 11544059948) (lf 98966516703364) (lf 98966516703364)) (node (lf 100617327796375) (lf 15033679902) (lf 100617327796375) (lf 100617327796375)) (node (lf 1810525) (lf 9372081028500401651824) (lf 1810525) (lf 1810525)) (node (lf 9445872513900345131228) (lf 5239505895649074839560) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 123158188507292) (lf 15034024099) (lf 123158188507292) (lf 123158188507292)) (node (lf 12953559213) (lf 138553498861692) (lf 12953559213) (lf 12953559213)) (node (lf 15638241477) (lf 1130485979371716622) (lf 15638241477) (lf 15638241477)) (node (lf 3473695) (lf 8707745985290935238668) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13221666949) (lf 3219847) (lf 9076861016248450646038) (lf 13221666949)) (node (lf 90673421238057828838834188) (lf 117659421491216) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 128107132035269) (lf 1144031964774252590) (lf 128107132035269) (lf 128107132035269)) (node (lf 9298226494919463764140) (lf 1130531060825522212) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 7527046286980775231620) (lf 1134996726765027356) (lf 7674737348549831868472) (lf 7527046286980775231620)) (node (lf 64325255864357) (lf 963882480912924700) (lf 64325255864357) (lf 64325255864357)) (node (lf 1513271052884082704) (lf 1144037463540351040) (lf 1513271052884082704) (lf 1513271052884082704)) (node (lf 1135041812513980596) (lf 936857584546742342) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 963870386419851398) (lf 918841538044854318) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 4362543159) (lf 117659288272940) (lf 4362543159) (lf 4362543159)) (node (lf 1827031) (lf 891797947497889800) (lf 1827031) (lf 1827031)) (node (lf 141304359002337) (lf 6789077433839769534472) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 99517413531813) (lf 16912769148) (lf 99517413531813) (lf 99517413531813)) (node (lf 8523341879) (lf 7527091331768779194412) (lf 8523341879) (lf 8523341879)) (node (lf 7986798663) (lf 1130533258372415502) (lf 7986798663) (lf 7986798663)) (node (lf 3359023) (lf 6124994650483552600078) (lf 3359023) (lf 3359023)))) (node (node (node (lf 11208302727) (lf 89620801110032) (lf 8560118002699601379364) (lf 11208302727)) (node (lf 7449468971) (lf 1638416) (lf 7449468971) (lf 7449468971)) (node (lf 59928820162629) (lf 112162266251316) (lf 59928820162629) (lf 59928820162629)) (node (lf 17114718443) (lf 936839992360697894) (lf 17114718443) (lf 17114718443))) (node (node (lf 783713206178758790) (lf 1080950779504255006) (lf 9003074058645175894072) (lf 783713206178758790)) (node (lf 134702591025317) (lf 109962438361118) (lf 134702591025317) (lf 134702591025317)) (node (lf 1089988771729391762) (lf 14362968140) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 135805189939383) (lf 1062963871671484496) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1302683) (lf 123158390014004) (lf 1302683) (lf 1302683)) (node (lf 499763) (lf 123157383282740) (lf 499763) (lf 499763)) (node (lf 827427) (lf 639588114712608780) (lf 827427) (lf 827427)) (node (lf 3187075) (lf 7674485122781442850828) (lf 3187075) (lf 3187075))) (node (node (lf 10847144907794593103878) (lf 1144046257687216240) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1441187619047702584) (lf 1008918478260371500) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 132506789404873) (lf 1130504671472320532) (lf 132506789404873) (lf 132506789404873)) (node (lf 3522875) (lf 8560117990604973473806) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1204359) (lf 3244369) (lf 8781478922788425629716) (lf 1204359)) (node (lf 101716168335497) (lf 94569274638352) (lf 101716168335497) (lf 101716168335497)) (node (lf 125907840344261) (lf 1008905284254859310) (lf 125907840344261) (lf 125907840344261)) (node (lf 9224444023324234301610) (lf 1130494776001740822) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1138699) (lf 1597456) (lf 8707800041680603316260) (lf 1138699)) (node (lf 8781505959233624260750) (lf 774711505353801756) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8707800064226900869260) (lf 15033876534) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 141303419363565) (lf 1044936279022436408) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 7748434236364146507923) (lf 138551552704636) (lf 1153056758496673872) (lf 7748434236364146507923)) (node (lf 93696104703966975552176150) (lf 1008906382692761630) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 2056413) (lf 138554572243056) (lf 2056413) (lf 2056413)) (node (lf 2089211) (lf 1108015261108060268) (lf 2089211) (lf 2089211))) (node (node (lf 12819095703) (lf 117660629622848) (lf 12819095703) (lf 12819095703)) (node (lf 1548349) (lf 123158993895500) (lf 1548349) (lf 1548349)) (node (lf 7315726437) (lf 1062934733606715404) (lf 7315726437) (lf 7315726437)) (node (lf 3457297) (lf 8707601870102859120652) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4630618117) (lf 3195245) (lf 7305649325995941199894) (lf 4630618117)) (node (lf 11745468587) (lf 864785690750451728) (lf 11745468587) (lf 11745468587)) (node (lf 127008023060679) (lf 1135017068938100782) (lf 127008023060679) (lf 127008023060679)) (node (lf 132507057823917) (lf 1130538756467507222) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 81000834017446539126980612) (lf 774708756574732316) (lf 8560118003799113007142) (lf 81000834017446539126980612)) (node (lf 1466419) (lf 1008901984511967260) (lf 1466419) (lf 1466419)) (node (lf 16040648847) (lf 1008918479602548800) (lf 16040648847) (lf 16040648847)) (node (lf 16577896691) (lf 1044942876092203076) (lf 16577896691) (lf 16577896691))) (node (node (lf 30238650327059) (lf 123158389948460) (lf 30238650327059) (lf 30238650327059)) (node (lf 135802505322663) (lf 123159664902174) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101305037) (lf 1130480481410842632) (lf 15101305037) (lf 15101305037)) (node (lf 9335178535360133824700) (lf 7674476113383164837896) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 303139) (lf 13691543628) (lf 303139) (lf 303139)) (node (lf 12685058205) (lf 900815594528817196) (lf 12685058205) (lf 12685058205)) (node (lf 15906676901) (lf 1130494775464869902) (lf 15906676901) (lf 15906676901)) (node (lf 3195173) (lf 1153035863212032012) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1006706695) (lf 3441021) (lf 6789149506826970382372) (lf 1006706695)) (node (lf 103915460010125) (lf 109963242799120) (lf 103915460010125) (lf 103915460010125)) (node (lf 1044949476249747652) (lf 9372026949020989390894) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 69826438291503) (lf 1130534359360454692) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 81604190059559036492267526) (lf 92369916772382) (lf 8560226100085774745656) (lf 81604190059559036492267526)) (node (lf 93091568025198314593337380) (lf 138548935098396) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16174948557) (lf 1080976074177642572) (lf 16174948557) (lf 16174948557)) (node (lf 138554908639412) (lf 1062958374113345606) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 3825393673) (lf 123158389964846) (lf 3825393673) (lf 3825393673)) (node (lf 4362543157) (lf 819750800967778350) (lf 4362543157) (lf 4362543157)) (node (lf 1826975) (lf 1044920334828765192) (lf 1826975) (lf 1826975)) (node (lf 141304358772929) (lf 6789149491433807593480) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 125906229469349) (lf 131955757965424) (lf 125906229469349) (lf 125906229469349)) (node (lf 12953575607) (lf 1008911881190506540) (lf 12953575607) (lf 12953575607)) (node (lf 16577798375) (lf 1130537656418992142) (lf 16577798375) (lf 16577798375)) (node (lf 3375413) (lf 6789140487533087719438) (lf 3375413) (lf 3375413)))) (node (node (node (lf 13355835527) (lf 94568939094032) (lf 9076626836764408348708) (lf 13355835527)) (node (lf 25841409253391) (lf 138551887888400) (lf 25841409253391) (lf 25841409253391)) (node (lf 100344237589254090412032012) (lf 131953475846196) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 140203773452463) (lf 1062940781927301158) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1140973577) (lf 1144001175226966046) (lf 9076870042139403075640) (lf 1140973577)) (node (lf 134702859460757) (lf 6420241643651337650206) (lf 134702859460757) (lf 134702859460757)) (node (lf 135804116066455) (lf 139651667968076) (lf 135804116066455) (lf 135804116066455)) (node (lf 1112522164304265398) (lf 1130537660848177232) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 10478020865789331144716) (lf 1144013269854871604) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1564861) (lf 123157517500470) (lf 1564861) (lf 1564861)) (node (lf 1892581) (lf 1130484879725854732) (lf 1892581) (lf 1892581)) (node (lf 3326211) (lf 5534689831825006821388) (lf 3326211) (lf 3326211))) (node (node (lf 96218610196615) (lf 92369445945360) (lf 96218610196615) (lf 96218610196615)) (node (lf 17248559293) (lf 131952938975276) (lf 17248559293) (lf 17248559293)) (node (lf 132506789388457) (lf 1130512368053829652) (lf 132506789388457) (lf 132506789388457)) (node (lf 3440961) (lf 1153029266276384782) (lf 3440961) (lf 3440961)))))) (node (node (node (node (node (lf 548869) (lf 3227973) (lf 7674521155976508391444) (lf 548869)) (node (lf 100617059360903) (lf 1080949679992307728) (lf 100617059360903) (lf 100617059360903)) (node (lf 614467) (lf 1135024765385277484) (lf 614467) (lf 614467)) (node (lf 8855486620552901755048) (lf 1062934734143586324) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1122313) (lf 98966985670672) (lf 8707745998485074772004) (lf 1122313)) (node (lf 131403384971431) (lf 1753104) (lf 131403384971431) (lf 131403384971431)) (node (lf 112713566560397) (lf 1080987067951743028) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129856946281) (lf 1130537658029604902) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5435957261) (lf 98967322124340) (lf 1153035866970128452) (lf 5435957261)) (node (lf 9002839869819446395028) (lf 1008900885134540830) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1108007568553853078) (lf 1080987069562355788) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 7986913337) (lf 1071984265065775208) (lf 7986913337) (lf 7986913337))) (node (node (lf 12684861589) (lf 123158390030390) (lf 12684861589) (lf 12684861589)) (node (lf 1564851) (lf 1080969474960392256) (lf 1564851) (lf 1564851)) (node (lf 1925351) (lf 1130494775330652172) (lf 1925351) (lf 1925351)) (node (lf 3178761) (lf 1153002877862707212) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1597579) (lf 3318163) (lf 8560181044298291658772) (lf 1597579)) (node (lf 128104447385737) (lf 13423149072) (lf 128104447385737) (lf 128104447385737)) (node (lf 8412634141899923931268) (lf 900825490267832366) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 68727060930605) (lf 1130512368188047382) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 13624270987) (lf 131948911812624) (lf 8707908128071660404772) (lf 13624270987)) (node (lf 7583834159) (lf 123156577878044) (lf 7583834159) (lf 7583834159)) (node (lf 16040730827) (lf 1080981570527821878) (lf 16040730827) (lf 16040730827)) (node (lf 141303419347177) (lf 1130534360702631992) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 99516339626131) (lf 819749701120606252) (lf 9076870070726705397868) (lf 99516339626131)) (node (lf 135802102669491) (lf 123158725378078) (lf 135802102669491) (lf 135802102669491)) (node (lf 1826971) (lf 139653010866302) (lf 1826971) (lf 1826971)) (node (lf 14020088513050675216444) (lf 1108016360619688046) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 8191210140077751713934) (lf 1144019869408149568) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4094074925) (lf 16912810108) (lf 4094074925) (lf 4094074925)) (node (lf 7315693637) (lf 1130537656284774412) (lf 7315693637) (lf 7315693637)) (node (lf 3440925) (lf 1153012773467504652) (lf 3440925) (lf 3440925)))) (node (node (node (lf 10000343173) (lf 3309935) (lf 1153012774138593302) (lf 10000343173)) (node (lf 8633859947400709554314) (lf 123156845395984) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8486466154191170060422) (lf 14362722350) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 139104127590573) (lf 828752501791981604) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 112710479093893) (lf 864780749122306076) (lf 9076861025044543668262) (lf 112710479093893)) (node (lf 16308936883) (lf 963870386284838940) (lf 16308936883) (lf 16308936883)) (node (lf 1071978771065159822) (lf 139650862661696) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 16309182643) (lf 1130534361507938372) (lf 16309182643) (lf 16309182643))) (node (node (lf 118208171532423) (lf 1144008874291871788) (lf 118208171532423) (lf 118208171532423)) (node (lf 9076626847213796245654) (lf 1135030262003892254) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16980353181) (lf 1130493675550572552) (lf 16980353181) (lf 16980353181)) (node (lf 115457101795695841518534718) (lf 7674485120582419595272) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1368227) (lf 1144026466477916236) (lf 1368227) (lf 1368227)) (node (lf 1564735) (lf 9371729710346070769708) (lf 1564735) (lf 1564735)) (node (lf 1892455) (lf 891797947900542990) (lf 1892455) (lf 1892455)) (node (lf 3211559) (lf 1153055654421626892) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2617368583) (lf 3383707) (lf 8781397866791225835556) (lf 2617368583)) (node (lf 1062952877763674276) (lf 1144014369366392848) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1044949476249731208) (lf 1008911881727377460) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 132507192090799) (lf 140748495478820) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 96217938911371) (lf 864780749256523806) (lf 1153035866164822072) (lf 96217938911371)) (node (lf 134702591025331) (lf 1144031963566293020) (lf 134702591025331) (lf 134702591025331)) (node (lf 132505178579145) (lf 15034138824) (lf 132505178579145) (lf 132505178579145)) (node (lf 13798732086116386390070) (lf 1130537660177088582) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 466965) (lf 819754099167117364) (lf 466965) (lf 466965)) (node (lf 106115288719529) (lf 123156980629550) (lf 106115288719529) (lf 106115288719529)) (node (lf 17248821469) (lf 1130534357481406472) (lf 17248821469) (lf 17248821469)) (node (lf 1157564759124345056) (lf 1153022668803866632) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 8412526040113757855906) (lf 131956429316208) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12819292319) (lf 117661167353900) (lf 12819292319) (lf 12819292319)) (node (lf 16040911015) (lf 698140415546802196) (lf 16040911015) (lf 16040911015)) (node (lf 3408183) (lf 8707601871202370748430) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211591) (lf 7231862348601457147924) (lf 77978150488493595035746308)) (node (lf 8486322024707362447522) (lf 810734797835190288) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1663171) (lf 1144037462198173740) (lf 1663171) (lf 1663171)) (node (lf 1925227) (lf 1130537656821645332) (lf 1925227) (lf 1925227))) (node (node (lf 110512261111941) (lf 13422059536) (lf 7674737337554715590692) (lf 110512261111941)) (node (lf 131403384938639) (lf 17046683664) (lf 131403384938639) (lf 131403384938639)) (node (lf 130306155323533) (lf 963875885587890230) (lf 130306155323533) (lf 130306155323533)) (node (lf 7584211049) (lf 140754334040102) (lf 7584211049) (lf 7584211049))) (node (node (lf 1543675923) (lf 13423370408) (lf 9076861042636729712710) (lf 1543675923)) (node (lf 31339772698647) (lf 1008901984646184990) (lf 31339772698647) (lf 31339772698647)) (node (lf 1007709) (lf 9372081008709192351820) (lf 1007709) (lf 1007709)) (node (lf 958569) (lf 1108013062084804712) (lf 958569) (lf 958569))) (node (node (lf 8117414155484147122316) (lf 1144014371850010678) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1466539) (lf 14362935464) (lf 1466539) (lf 1466539)) (node (lf 1990891) (lf 1130511268005314572) (lf 1990891) (lf 1990891)) (node (lf 3326217) (lf 1153003977374351372) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1089541) (lf 3342691) (lf 1153049057888632852) (lf 1089541)) (node (lf 1044928033423917192) (lf 15033761808) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 179227241013314) (lf 8855301942174068244526) (lf 179227241013314) (lf 179227241013314)) (node (lf 139104396091627) (lf 1130531059885998102) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 42333143932939) (lf 138551552344080) (lf 1153049058962374692) (lf 42333143932939)) (node (lf 7583670289) (lf 900814493943431196) (lf 7583670289) (lf 7583670289)) (node (lf 14027382927) (lf 1135030263614505014) (lf 14027382927) (lf 14027382927)) (node (lf 1153054011731837160) (lf 140749836845083) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 98966516703378) (lf 109964250415148) (lf 98966516703378) (lf 98966516703378)) (node (lf 101717107859607) (lf 963882481047142430) (lf 101717107859607) (lf 101717107859607)) (node (lf 2056395) (lf 1135039062526099568) (lf 2056395) (lf 2056395)) (node (lf 141304224719069) (lf 1130538762775740532) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 15101075613) (lf 1638467) (lf 15101075613) (lf 15101075613)) (node (lf 8389107757) (lf 138552827773052) (lf 8389107757) (lf 8389107757)) (node (lf 6778560549) (lf 140746884603916) (lf 6778560549) (lf 6778560549)) (node (lf 3359007) (lf 9002839847275296391180) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11074117765) (lf 3309943) (lf 1153029266813255702) (lf 11074117765)) (node (lf 7315234853) (lf 109962840096784) (lf 7315234853) (lf 7315234853)) (node (lf 128107132035271) (lf 123159665033262) (lf 128107132035271) (lf 128107132035271)) (node (lf 9298240007368016167084) (lf 891802896575283236) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 918820095354028164) (lf 123158389817372) (lf 8707746009480191049784) (lf 918820095354028164)) (node (lf 8929043885775664726162) (lf 918844285615964188) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 62127843418129) (lf 1144031965982212160) (lf 62127843418129) (lf 62127843418129)) (node (lf 139104664576181) (lf 1130538759554515012) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 963857191810515078) (lf 109962841055278) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 35737953558581) (lf 109962706878508) (lf 35737953558581) (lf 35737953558581)) (node (lf 1843423) (lf 1130504670667014152) (lf 1843423) (lf 1843423)) (node (lf 9445881521099197104318) (lf 7674512142180183867400) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 10773132750418740527108) (lf 1835203) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 8523358271) (lf 963869287846936620) (lf 8523358271) (lf 8523358271)) (node (lf 7047274535) (lf 1044920335231418382) (lf 7047274535) (lf 7047274535)) (node (lf 3162411) (lf 7674512145478718750734) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4765048839) (lf 3539327) (lf 7231952429390097743908) (lf 4765048839)) (node (lf 1062952877763625100) (lf 1080969471201902608) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1925323) (lf 1080973873812209716) (lf 1925323) (lf 1925323)) (node (lf 17114734831) (lf 1130511269750145062) (lf 17114734831) (lf 17114734831))) (node (node (lf 10671480967) (lf 123156242350110) (lf 9076843020541638803512) (lf 10671480967)) (node (lf 103916265447589) (lf 9372026939125384740892) (lf 103916265447589) (lf 103916265447589)) (node (lf 16309215443) (lf 139653010751614) (lf 16309215443) (lf 16309215443)) (node (lf 140204310323415) (lf 140754334302278) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 237595) (lf 13087703092) (lf 237595) (lf 237595)) (node (lf 101717040857256) (lf 918833291304992820) (lf 101717040857256) (lf 101717040857256)) (node (lf 876645) (lf 1130538755527983112) (lf 876645) (lf 876645)) (node (lf 1157564758318907584) (lf 1153055654153191432) (lf 1157564758318907584) (lf 1157564758318907584))) (node (node (lf 1368103) (lf 139653010710654) (lf 1368103) (lf 1368103)) (node (lf 17114325151) (lf 1144024268058640428) (lf 17114325151) (lf 17114325151)) (node (lf 1908841) (lf 747682760227078164) (lf 1908841) (lf 1908841)) (node (lf 3391803) (lf 1153011674090078222) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1335429) (lf 3457357) (lf 8560036929110215540756) (lf 1335429)) (node (lf 101716168335525) (lf 918821190502694928) (lf 101716168335525) (lf 101716168335525)) (node (lf 1459208065340948484) (lf 7527082325669036064814) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 15906726059) (lf 738675561106538518) (lf 15906726059) (lf 15906726059))) (node (node (lf 900812293645844612) (lf 112163272884240) (lf 9076689887159191650340) (lf 900812293645844612)) (node (lf 1071952929991475342) (lf 86871887822876) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 130306960629901) (lf 963882482657755190) (lf 130306960629901) (lf 130306960629901)) (node (lf 7584194641) (lf 1130512370469748792) (lf 7584194641) (lf 7584194641))) (node (node (lf 12013723795) (lf 15033983144) (lf 1153049061915164752) (lf 12013723795)) (node (lf 93694038668630720082395158) (lf 1008905283181117470) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1827037) (lf 16107962480) (lf 1827037) (lf 1827037)) (node (lf 1024123) (lf 1130534364192292972) (lf 1024123) (lf 1024123))) (node (node (lf 10551960982613777399822) (lf 12886237248) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 2056363) (lf 139651399876734) (lf 2056363) (lf 2056363)) (node (lf 1990819) (lf 1130517865075179532) (lf 1990819) (lf 1990819)) (node (lf 3162383) (lf 7305649320498383061004) (lf 3162383) (lf 3162383)))) (node (node (node (lf 4630585349) (lf 3309929) (lf 1153056754470141972) (lf 4630585349)) (node (lf 1400875) (lf 783720896249823248) (lf 1400875) (lf 1400875)) (node (lf 14430052551) (lf 117661167370286) (lf 14430052551) (lf 14430052551)) (node (lf 130307900154029) (lf 1130534358420930582) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 42334217805837) (lf 711654507528044572) (lf 1153052357497307172) (lf 42334217805837)) (node (lf 1369155862459154448) (lf 1008900885000323100) (lf 1369155862459154448) (lf 1369155862459154448)) (node (lf 16040681615) (lf 123158725656640) (lf 16040681615) (lf 16040681615)) (node (lf 1153054011597586640) (lf 1130512371275055172) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 1237015) (lf 11543273516) (lf 1237015) (lf 1237015)) (node (lf 135801968418983) (lf 131951999451166) (lf 135801968418983) (lf 135801968418983)) (node (lf 8389369933) (lf 85221278965768) (lf 8389369933) (lf 8389369933)) (node (lf 9445872513900345131196) (lf 5460866824533992112136) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 123158188507292) (lf 131954818441328) (lf 123158188507292) (lf 123158188507292)) (node (lf 12953559197) (lf 139653010489470) (lf 12953559197) (lf 12953559197)) (node (lf 15638241445) (lf 738675560569667598) (lf 15638241445) (lf 15638241445)) (node (lf 3490079) (lf 1153029266142167052) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13221798021) (lf 3375485) (lf 1153051257046138902) (lf 13221798021)) (node (lf 95119232770189) (lf 123156979630096) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912455598217) (lf 1080987067549089838) (lf 114912455598217) (lf 114912455598217)) (node (lf 9298240007367613317292) (lf 1062939682415673380) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 918828892453707908) (lf 1134992876326379548) (lf 8560181064089500958776) (lf 918828892453707908)) (node (lf 64325255864341) (lf 1008918477186629660) (lf 64325255864341) (lf 64325255864341)) (node (lf 184725470322704) (lf 9298239982621621616704) (lf 184725470322704) (lf 184725470322704)) (node (lf 138554908754100) (lf 1130517868967493702) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 1543675913) (lf 11678277678) (lf 1543675913) (lf 1543675913)) (node (lf 4362543159) (lf 123156846411820) (lf 4362543159) (lf 4362543159)) (node (lf 17114587351) (lf 1130512367248523272) (lf 17114587351) (lf 17114587351)) (node (lf 141304359002305) (lf 7674521149379438624776) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 95119098552453) (lf 16912449603) (lf 95119098552453) (lf 95119098552453)) (node (lf 4228243487) (lf 963870387358580780) (lf 4228243487) (lf 4228243487)) (node (lf 7986798631) (lf 1071941932995690510) (lf 7986798631) (lf 7986798631)) (node (lf 3178801) (lf 6789077437138304417806) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13355786375) (lf 86865915133968) (lf 8707691955289546227748) (lf 13355786375)) (node (lf 3154436111) (lf 14362935312) (lf 3154436111) (lf 3154436111)) (node (lf 44535388872717) (lf 963882482523537460) (lf 44535388872717) (lf 44535388872717)) (node (lf 140203773485231) (lf 1130517866820010022) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 9346855575561) (lf 1134996726899245086) (lf 9076861034940148318264) (lf 9346855575561)) (node (lf 134702591025301) (lf 11275583518) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804116164807) (lf 15034056780) (lf 135804116164807) (lf 135804116164807)) (node (lf 1144050111280365782) (lf 1130533262801600592) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 1269907) (lf 1080962877555081268) (lf 1269907) (lf 1269907)) (node (lf 516147) (lf 864791195288076342) (lf 516147) (lf 516147)) (node (lf 843843) (lf 698136016963354636) (lf 843843) (lf 843843)) (node (lf 3195139) (lf 9002650696090946486284) (lf 3195139) (lf 3195139))) (node (node (lf 10847144912192639614982) (lf 1144046255204073539) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12953575609) (lf 8855355984270085161004) (lf 12953575609) (lf 12953575609)) (node (lf 132506789404841) (lf 882790749048438804) (lf 132506789404841) (lf 132506789404841)) (node (lf 3350935) (lf 9002839848374808018958) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1335431) (lf 3293521) (lf 9002839851673342902292) (lf 1335431)) (node (lf 128105521160359) (lf 95668786282512) (lf 128105521160359) (lf 128105521160359)) (node (lf 112713432342661) (lf 900819992709611566) (lf 112713432342661) (lf 112713432342661)) (node (lf 1941613) (lf 1130504671606538262) (lf 1941613) (lf 1941613))) (node (node (lf 1006739467) (lf 14362632208) (lf 8781587017975575740452) (lf 1006739467)) (node (lf 4362461229) (lf 109962438344732) (lf 4362461229) (lf 4362461229)) (node (lf 8707854109071898132620) (lf 131953610063926) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507192107217) (lf 1130531062167699512) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1220629) (lf 139649252352126) (lf 8781713156148537688168) (lf 1220629)) (node (lf 93696104730989123407757334) (lf 105563719991326) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1810587) (lf 139654083887216) (lf 1810587) (lf 1810587)) (node (lf 2056435) (lf 1130538762238869612) (lf 2056435) (lf 2056435))) (node (node (lf 14966579351) (lf 123158188548160) (lf 14966579351) (lf 14966579351)) (node (lf 4362575925) (lf 1080976072030158924) (lf 4362575925) (lf 4362575925)) (node (lf 7852597349) (lf 1130533258238197772) (lf 7852597349) (lf 7852597349)) (node (lf 3375385) (lf 8781388846397831544844) (lf 3375385) (lf 3375385)))) (node (node (node (lf 2483200005) (lf 3244397) (lf 7674584207470803320854) (lf 2483200005)) (node (lf 11611234443) (lf 109962705862672) (lf 11611234443) (lf 11611234443)) (node (lf 118210990497927) (lf 963882482120884270) (lf 118210990497927) (lf 118210990497927)) (node (lf 139104396091597) (lf 140747891458070) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 95118293049483) (lf 878296495806578716) (lf 9002839861568947552294) (lf 95118293049483)) (node (lf 3691421747) (lf 98966515908636) (lf 3691421747) (lf 3691421747)) (node (lf 16040845455) (lf 14362869824) (lf 16040845455) (lf 16040845455)) (node (lf 16443662547) (lf 1130531062973005892) (lf 16443662547) (lf 16443662547))) (node (node (lf 100615985488019) (lf 1080958479508570156) (lf 100615985488019) (lf 100615985488019)) (node (lf 135801968320663) (lf 1080981568917209118) (lf 135801968320663) (lf 135801968320663)) (node (lf 16980386013) (lf 698136016694919176) (lf 16980386013) (lf 16980386013)) (node (lf 2089087) (lf 1152998479547695112) (lf 2089087) (lf 2089087))) (node (node (lf 319523) (lf 13690830915) (lf 319523) (lf 319523)) (node (lf 16980091061) (lf 7527055302971760164908) (lf 16980091061) (lf 16980091061)) (node (lf 16443547845) (lf 828747553117241358) (lf 16443547845) (lf 16443547845)) (node (lf 3227941) (lf 1153049057351761932) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1543577607) (lf 3473789) (lf 7231871364596804927524) (lf 1543577607)) (node (lf 130304812884133) (lf 12080021520) (lf 130304812884133) (lf 130304812884133)) (node (lf 936859236700815496) (lf 7084369478396991160372) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 13503521126143666995246) (lf 1098968479434702884) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 9961376916589078724614) (lf 774708756708950046) (lf 8707800052675719594040) (lf 9961376916589078724614)) (node (lf 93091568025198314593337364) (lf 139648446742556) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 15101206729) (lf 1835208) (lf 15101206729) (lf 15101206729)) (node (lf 2023543) (lf 1130533262130511942) (lf 2023543) (lf 2023543))) (node (node (lf 188425) (lf 1080959579020197934) (lf 188425) (lf 188425)) (node (lf 466997) (lf 864786797241565230) (lf 466997) (lf 466997)) (node (lf 17114587295) (lf 1130531058946473992) (lf 17114587295) (lf 17114587295)) (node (lf 141304224686305) (lf 7674674271766769500168) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 125905424130181) (lf 131955757547587) (lf 125905424130181) (lf 125905424130181)) (node (lf 12953575599) (lf 8855301941074556616748) (lf 12953575599) (lf 12953575599)) (node (lf 15638257863) (lf 1107970730014720014) (lf 15638257863) (lf 15638257863)) (node (lf 3391797) (lf 7231862345302922264590) (lf 3391797) (lf 3391797)))) (node (node (node (lf 11208417415) (lf 94562496643088) (lf 1153022670682914852) (lf 11208417415)) (node (lf 61026049810471) (lf 13690830864) (lf 61026049810471) (lf 61026049810471)) (node (lf 100344827885064449117683724) (lf 138550545711156) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16040911023) (lf 1130533259983028262) (lf 16040911023) (lf 16040911023))) (node (node (lf 44531361898505) (lf 94569275613228) (lf 1153052358839484472) (lf 44531361898505)) (node (lf 134702322458773) (lf 7084324430306089467934) (lf 134702322458773) (lf 134702322458773)) (node (lf 1108007568553951430) (lf 123159665279052) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1144050110474928310) (lf 1130538760359821392) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 10478164980977407000588) (lf 864791194952532022) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1548467) (lf 109964049055808) (lf 1548467) (lf 1548467)) (node (lf 1925349) (lf 698140415009931276) (lf 1925349) (lf 1925349)) (node (lf 3350935) (lf 6051198665889813790732) (lf 3350935) (lf 3350935))) (node (node (lf 127005338443943) (lf 774704900767711248) (lf 127005338443943) (lf 127005338443943)) (node (lf 17248559289) (lf 138550008840236) (lf 17248559289) (lf 17248559289)) (node (lf 128108474212521) (lf 936833944576983060) (lf 128108474212521) (lf 128108474212521)) (node (lf 3522881) (lf 1153035863346249742) (lf 3522881) (lf 3522881)))))))
set_option maxRecDepth 524288 in
private def p42644 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9dc952c1f525471f34950c7f7102a10d294fc03320260444944802f253b0614096529b84f207d294cc72d252f193c94ac58f0da54a4e20185ab083548563c787f7102a10ca218c4050861141e206844d2429141628285210a0d4a4635e85bf0b314a3e25e909ea27f102c89f528d809a0614922430b862a0c2a945c7150e1e41cc17b90a0a51300d40188f98a50f175421a5285904e1e321a4c5e900ee111a1a3c347070e0d22941c04524b14a062d98608a4ff019404f800ea3eb06f48fa527d8da60b1c32b430b837e0c2a93dc04900ee025a93cc1bf04ee07d406e92778f9249d6426879aa4e70054008814ca4e300440a7430b8b9e01ac0fb430786160dfc183526f8aaa10dc27f51838106460a8c9c3ed2325055622a85b50c0505460aa801d02a11b7623484c28daf044409546578dba160436b46538cae15fc329485f89ca14f425147d390be212c3e940a78992130405380f4a4db170c0f6526b81420332934c6bd0da9499e35e85bf0da9499609f811706120db2196c32d064e0e6a931c3e5068149862cb802ca1c304440a750dda1ba438434390de95af02d456b48398fee20e2908c5bb22e5094e429921083a306f401d825303a1497e35e924ca4bb0444098525b814203d292cc0a101a11bfe38e871b0ed51bee37d85890dfd495e0e382158bd6085292ac3df2329494e205853d08551fd6437837b10021fd2928c31b249f21ac3f4c8510fd149362f187490df1492e20585810855492620585c30855491e37c86f7067e1402922c0a1019d490e0bc8173019d49060e4823f005948fe3a48682a47b018c90e523b862207da91cc5d90867101421951018e1e1c54880523787060e54132523580aa04b2919c1c70bce1662918c7ff0f0d48be2a784c2a45b08742f38075042148ae03891f2a453297c3668a8c8f7b022c3de922790aa1e22912c8350fb721343ed52238be607d4910c7ff1061207e413881e8faf214c3eb521fa40e206290ec4050866486e045880d10a61e1a90cc7031dfd485e11e82929c1f3aac1698e0ea42b012c21452138b321c7c3618532a42310144068434a41f176c302520d87460fd2905c40308314826202842ea40f214c40652058a3e14c424d4b7986222de2901c1bd03a11c9638b8724a40301cc04951ff845a08d40fe8092a3fb1c5c1d58724a3ef1c7c8fb51fb8806168420c51f98f2a1efa8fbc6bf0a6547d616985a3007e074a8f9c23d014a03d28f8c1110259035e2af83ef0e9d034e069801301ad47be38e85570de61d328f6c17107a604ec0ca473b875e18ac394450d8e3a0f8c2a8875d0e9a178c1dc853f0e76184c8ee44838aa247b223fc47f0a1a120a8f6c71d0eba47ae1f1874ea3d3150c39d51dd8e361ce439d86bd0b721662097c12f002a04d204dc1c50092170417a822303d5026604d801101311de627884af0a011dde00787790eed473627d85328f4321443d04ff78bde47342f687150e1e3fe47fb84fd23b9479e1f68750a3cb16d421151e38b6e086c30351e1838e0cbc10f8212a3bf168c0e851dd867e46da8edc0a5050a03d28ecc5b30c09475e0dc854103614756165839aa3a3066c8e880f4a3a7015409851d18046053a8d8c1732361473e0888152a39b1c343848ff48ea31c743a851c78816471a8e5c40b038a015c01651c98b1615f48e3c42b09b210a28e2c5bb092210aa8e1c23d04c9210e41884ab90a6210a252c4a5095613e429951c19bb2375c29951bfa37220ca8dec5c300ae109a404c827101146ee0cd814d004603d28dcc8550f7946de35e86fca36b0b441b651b382260e6a3e1c11100a60bfc098477f8efe1f0a054c179015146c62998385031d46be2f285ed052946b629e846909b6126a8d5c1d70059469e25791a6a353196414c51a7895a0a628d2c71d042a179c2f58750a34717ac10951a1838e08528cfc11702994676088814ca33708f4340919981e60a628cbc0f3232b08f414c51938e3a156c340874ea323071c2f68214a31f14f4272849aa31b1d4c3ad8cd2a317201c3cac84d0f2920fe426883ea31314fc1df91878e361cea8c2c8551009460e2f68212801b003400085a70c5a106441f884d100d1f4642d87d0a303202441387c0a2ff150c250517d876a45828bdc7e110a21e9a8bcc80510aa20ca8bbc2b1054e293a8bac6cd07561c9a8b9c6130c9d219643288670fb945c611e8294a2df08f432481d904cd18362be86f88c17182c2be860ca2db1e04430516b8156187c8b051698bc61be28a7c3ad229d459e8988856a2b70ea48ad516586960e3c14e51638392072c1cd5161847a09aa8a3d14714f60aac5f5515f88da14ca8aec71b0786192c39e51418e2e45023c2c7850fca0c6a8adc7170a761b3439351438792450a3e7d14507e91e963fd877590b61e9211dc7750f9e08ea8acc1d522af0eec1325155874a0e845f647df90b61f7a8a9c40f082214ca8a8c2e32295453e29d86270e514536161914b847a0eec1cd514982de14ec0c05147855a0ac451f514590b21fea8a1c2bf0635450629d8726a27f16fc214513d8f761ffe42987c48f071e0c3ff482b8eea20ac2bd513b87da0f7c3b447d590ce1f5289cc111005944de0ed823090b3216c42c51358ff21ebe43387aea26721b43dbc8290f6d44c64338864a25f0eec13347818f021eaa896c46f0981) (q (ReplayFast.packedGroup 6 0x4a7c14092caa69f173490a534d8e921bda982c0f70115085603f81c7067e085296dc5b925b54ade2e684329eb7000c045480d9eb64adc406908f000a057c81f84fd26954a262b785f2901b001420285cd00c610d4406885302d2057c0b2878720e640fc80981110e1e428417b928902063e64026818502554ade0028f5b256e4c140af903f0102059480991cf06664d2e38490a2a307071c8c1534981d600b295bc0051eb617bc2329305256e08bc5c752b7a56e057c81f807f065e473a94dc1bf25354d1e00287032142429417b83ff06e5460e1979182a68b173c96353438b4217249a0c68f0be54cfe081808aa67b173495352ed8d7a16fc97652e18bd64b8299dc25b07354ce6396864c90731e3c41c85f2a66f20e43c753358d02479a999c6950be512ee25d8532a663103404084fd088d4cbe3768598a6530fcc0d8483d90aa20f2264c4690a651316262852309914c9e0c8814e8f2f214c3cb4845909a2112988c2510b4e11ec98052ef8fae0ada971c1bf2621212632f87cd0fee2122961c09d01c11e6e13b81f50f9221343cd92e301c2027c96152e381f24b0e9858f988fdb012c049433d90ce1fb41bd4005867a001403b8f5b01024b0a84dc5df25c5001619e909b211e4c9c002807520c601c47f1827700b601cc81f85d9037e08a42028011003610d4407881310aa209c40287cb03f20c3418a836f21461774977908302b6404c17b90a1252616ac01e84151f3211cc97e4005867a423c99490630bb23d6c002932e8f8b0eec184400580f23f8c02d80fd258e1f144298787000a022a963c1bf258d4cbe9618f5aa65b153c2b5532b8d7a1bda994cf5b00fe4b0a993d30520e601cc0b0903ea60b41cc0b48f5aa55f16c4309869b0ca14a8e2b684328ae30c3c964433da1360cf47ad93050ae20cf47ad909b211e4a8c1148091264e47849579062a64f0cf47ad909b254608a4992c091008e404c0ad903ea55f176403781bf002600540228f9901f23f8c0cd80f5029a48e4138830d255e204a2b8c33d1eb6426c9828570a647071c8c1531f808e024a982c5df081a114c223930509fa428c98f907304524a0438290a0a63f177c2068453088e4c1427e870d21454c16229932525ab40fc0b09072909f027c98f46e780de4c122b8d08f080a0cf47ad909b254608a4991903f23c2418c03785d9264a11648418091005e01147cc8435101e204c4088855104e2134402884f0f364a4c20d90a10ae2169c84e86e724e606440cd8fe3013e09dc06e46e7861a0ccc85186e70e7e42941ff86a725a94c8e114815b26454a869508810a64b08a404c52a1909a1e6c06e527f8bb201bc0df840524fe4a843be4429881610a2951d08f20e64a8c0b39323a0264c860238090a63f4c6c95d52a3a0e6088483185d900de10141ac92a325914c76219931b81c24c6693a8810a55f4abc0fc53178a52148c27f5315a4c60f941c78292a5d7201442a806f25d54c4e0228090a62307d415c87d78fae1f12987c5d900de4b72985c04501254bbe22c92ee867b4c2c19e530d8a5213fa978c40b00a24bc2985c0fd02063f8c7cc816902ca057c8399013207e01340c2819b0dae46741b181b0a6130da40d8530786660dc2982d2bb25f248ea981c469098d48ee0df923aa603184431652ff85ee04ba97ec185019d4bee0c281b0a50f101418a928725924be69578812a5ef10342d8805108964bc624a8426a5c716d497152e98aaa14ca962c40308354b062e8865ea53f1744219478d830a0134067433da1360cf494f457580c610ca2b9c06325750cf62ba856d0ae60cf43c685730bbe4b1496052d98d820e6a96ac72d0ed10cf6831806125d10cde19b833d07354ace2b6923c8ae7423c03185732566022a3c6c5750ada42742d3908325ee4bc43c6806125f2418a3c6d2d90f1a209c3e592f925aa418a97cc21f25814bde8478063213a169485085732513022c0b4815f02ca00bc9449073207e404c0c282f70dad15ce2b9856d25421e3a97ac44b0c0d4bce0e38212a5e3177c22592ef8b6a1822976c2f70db14bae4079238a5d34b643c688270f964b52962c5b125894b9e0df80612477175c91d52e58c261942971c44b0c054b861988212a567057c9595299a5321cb411e91590cad4b7e2ec923ca5bb101495152c5843e4b143025295a52a193296dc6bd0e5a1b4a962c6a721494a7e84d929f258a418c03092d90f1a209c3e5878910aa201496e8061037e177c206844725b613f496152dd88964b5c84152dba146175c96ac1f525aa09e484f52d788064b5a96cc40d011600bc01b9083089616d421452d7806e106a96ac4bd04ee3f8a969c4370ded4b162ef92c4a5a309141cd5227a44e2012967c03725254b360df85d7062a07da94fd29f21354b260df85d903ed47862f091e0a58f09dc0fa529fa586423c963906300c64b2494f52b382ca00bc9599288a597204c95781f4a5931e3c3fb881524714b1e2f092c5a5824784961c15f207d4b060b49072a57f061495ec04d23e14aee2029286a573007409652b782ca404a95ad185101d4ace81f9013030a47c2958c011003a4a72957c8270f954ab61298802a55706fc0fb830b03ea0c3485182710bc61d2492692a98b1e1a0a94fd29f01154a9e2198007a40e20c2002c07f20c6020484785d900f23f8c0008005000e) (ReplayFast.packedGroup 6 0x3fa47ef868d253248868bc934a9f3f0c3453b80fb1f363e447cf8f9500ce07dc346922126954dee9a585a100824de6419936da30a4b1299ac471098d49b69368fe51fc23f6c34c9335232149b693684d710321ffc903936d21224644832536da68a418420c92b6a68b019c9a252778b9e07d2936d2870d3241942ec927724da4cc29b3c81d09ad4d2e2d085f2a68f179422353398b9a1a642199335a43e135a93bc06704ee07d493b80e4a6671a6434890a8a663464497c91c4a53311dc8fd501580d24a7a4d9d29923211df62028fe5215a3e6c80a80690baa027c01c84331022205493a80df0322053c08689b30ef94c9638687152159429e34c8697214d4c460b39014a5ab148429484c2a5973f8483090111f2e06fc13b80670072027c070879924ea1f240f881f5061a15dc0a9810d0eed4b26238802ca54b038493b81f4a53f46442ec82772533205494bc7cd03e94a462f38210a45b145c91652878d32424293cc54f0db949b60c89265861a0542925c8450cbd49262f68446a48f177c223522d8a36130a8f7c5b9253147ae0889264a3d3175c90e51df80de4a928e8d153267146ee2f59246a34b019c93c518d809a4d9a84ec5cf213945d62ce9332a29f17449655143802a492a433c0572491216e03c91ba90ab01e48e84853838e4692137c40b04dd214603f936c909b01749a2484b8d164c42417c061258d209e2059290904b01bc943457180de15c239dc1bd23bd143638b873a8907143424148238eb246320c0c16f0301064e0b88192832f05c40cb472b8e2e1caa0e7c1bd039d074e0de81d2830705bc0c1417d82de05f20bfc16f02fd10562018414882f100c20b4821869e450a0ccc171033106560b8819483f306fc0fc41f1837e07c20fac1bf03e907ce0df81f28e831c643a047478e321d1a3a1c7190e85200638b914e8fef1c5c8ba47278e2e1c9a394c7170e511d1638c87448fd720043f547b990021ee23d6c8010f591df63fb877c8f1f1fdc3c74813904e204a40bc84b102d1e76425879c8fc321443f047f190b61fc23bdc85b0ef51fce43387f28fcb219c3f2481d909a20723c9c8550f251dce42987728af720bc2bd4515904a14523f9c8210a291fc6411851486f71fcc1bd47ef8fe20dea3bdc7ef06f5003e3bd800e8ee71dcc007477d8efa003a8f2c72d0b724a5a8f1c58f0c9d4786034929ea3b701cc98951c580de4b221a4c40d069146f60e2926ca347071c91641d18b5207428c8c06f2471457638d91e8a2831c748f550a588164712851c40b23c942862f091e2a11f01ec8ed411d82ee0472364c71f0d91091e0e482468e9b1c743a6474f8e3a1d3a108c1c70421083e0e3820e831f05cc0c741ed838a07b20f5c1c503d5079e0e281e683d307140f4420d838e0832212c40b084910ae205842a8c3b1c8430e47398e361ce239bc71b0e6d1cd638d8734888f103422342cf83960b3a27ac41109e907960e281e4834f05d40d3473d8e361cf2841c3b12281109e20584268847102c211507380fe468a831c55b26693e662f49330905b01fc8f0480587d247ba06bc71d01ad18860419190886b102c8de442f8a86457220cc06900de3f6a137c48d084d002e1c7838906850016406826f00e641cc0488005214a423c20285cd085e204c4138837086a01bc831880d04de01cc83991a321461c0c850880f10aa201441680010016012c02290831f32168420c847b0c4141ce852908f086a01bc831880d043a4d1c83952d38f2e200a947c21d2305429613780050e2a1c2438790732146428484fc4fd207f17a419991b68f370bb41cd426f8f364b52134c269070209ba809c51b098d3f8e33986b08f3720343cd821d00ea4c923cdd03f20c601ac0ad9013251e3f8c3cd8005086a173c406844d2106168484e87090e1e427c85190a1214a4d2c969528f80d610d4406804700ee00142e78093089a420c2d0928ea5a71af43a492d2a51f4274947479b800a2034035843500ee173c0df879aa69700142f4934aa6ef027c07053758ce61ad29b9c04108354d9e0c2812b25e3008c0664435886a423c4068005268e41cc384870f21464284852936106661af49b39062a557184c3264435a07e10d40ad9012a51706440dc4435a07e423c00292f120c64a1c85184350b36167c85086bd25161b6221ad08f000a173420284351026209c41b92ab21494bc69a392f120e54d1e38a8004a5e3203410e9361268e428a8a6c5bb25e120a61f2914c8f571eac1bd88290fe5084e10e8075038e48b42f38287051a084a9b6c11126d94dc61688130a6c301d410e92e0a55700142e6909d0be6427c342936125551f363fb87cca6df0fac0dc536d867e054a9b5c46d093d084e109936986460e6a9b3c005249a427c952c1bf0b9a101413c92a4a6cb11a424f534d80e2024a911c5e3269942760df82790d1e488a35cd2210be51886852909d0c4216e439686b90da54d8e309912ca6c300149afc5cd25b94d761ff8370a6b7054c00a8090a6b3178c3098598a347071c19f91a2a6af4a9c2f94007800e17ca178c33106e1061e23484c0826b0bc40c38134a5c3071c97053558e5a1b5220dc4030b42106a9a9c46f0c994ce68fb8533023213d2310c0050806168420c857b0be611cc30786850c4242742dc9338a6a3061c178812e83ef06fc0fb52cb837e))) (q (ReplayFast.packedGroup 6 0x41f4995907a88334a6423b93c083f31a6498a934a81bf037c42180050af2041c7b891db1fa63f6c1a481f91fc2176420c8433102a1f342b88fdd03ee0c3409d837115f206b45d5457981be3f6c0028349108607e47f085790f323f9422c8fdf2322204440e8fef09a611d47f386a715211e66998830d1fde1c549ae8fdc8af31a6434b86911fca3f9c9e48fe883f3114c03b844d1fca3f7c2e78699210e4d2a06fc00503f21e6403488430692037c81c8431102220742bc8459201604049bf84d08af31e640fc842d20ca41b4384870f20d6419c83440df80e6476c06f845920ca4d54384906b20da0ffc98340df9f2201a482f937f007a037c20b8579255907e63cc8069000a464440a87cd0bb209dc0fc8101102249d481e80e502764e72842c1390eed4186239842aa07b4994072479990860d24002879920c204042298077089a4194989905f0d324dfc7c884d327124a62808c5a7013e00f412880bd2316482a3ccc0050692210c842901108b242043cc903d1f2d1e6613b810100ce1e62808c2770202019c8489287274e4d1497187ff07e620c42f9859f212a41c4384837306e2425c17b83332022056c9cc508588a601dc226931321094f2e2e792a4a10b040403390850b9e1a649a292a50ffe027c418934b1f29421613b8067210a3e6c3ccc09f007a11dc0708799230a482c2b692a4a4cb064493281f8a793176c2d8869b0c094f1e2d886049fd71c2c3888fed1fd64d1c7f7500b808a4c4c00e815b253a402a9e2c07701214d569aa9064a0e3424438a9070a78711d48fd53c1a712134a9dfc73f100619862558660a6ab1c5482e503d808a476c81e9313003a056c9aa53bd88d212629ddc3e907354ee6072813b03f14ede249842aa76701cc0485355a53a4042993d22d265949b62dd842aa36f0c940a950879066461494c93131ee1403e9b9908681bf100c07d809f08ee037c4018416821b403c81d40df8f2e1dcc06f810d264d421e94c8f7e90870d2442184530bf208a4843905d0e261c34834906b20ce41b2843d0871fba3f84389870d1fd63fb435e93b30df9421e80a90710e261c3484a9087212d42660b08fd2a113059c7e54843800a210c7f2903f82022a1a421c349207e210c7ed806b21123f844128fed0e1e3fac8338feea11311347ef87090e1e16847f68feb1fde42749a38fe8908700141a4822d207e0194421908920c2040499c50898e121c3c84b93450f96204c8c89095210f4264833d3470989210e226908720be1a64384870f20d641a483685e90d7a4d1c37b90670e7e172413d866110864d2a843c5cf0e121c3c34c93450ffe20c49a585f321164224846859b0b3a17a48db86bd210e0d949aa503f845a0d24002903f24da3f6c7f087090e1e3fb47f58fef268e477c7f4526d800a0d24116903f2732040493653af90624d2a84bc067253e425a81fc44d276e4ebc7e987090e1e3fb481f8feaa76f40e4384870f20d640fc83453af8b9e1c2438793af276b168434c85f310621ffc9a253afa076422c81f9088a7170614097400788661a3400353478d7a488a98ac831256b481c8c8477d8d8613d21a4c0050efa0d2403a9249275e3f4c7f0806d262a025c017804b008a011c7ef8f711f9611dc9a38fe50bc205649408fdd1fd64d842d58fed24164ad495d534780da4e2a98ac221043a3f9438a8fdca5a703849698416a43f487c269500f82b6403a94cc03d25310d2698a8349270e3f847ed877d1fa6026411493b4a62b0d243be8005013208a498a939d202a058482e531584524e1c98a4349a75e1df47ed8fe506920012925d2dd03ed0d267e9869906923f842e78a772322041c9038f7110624d2c2f98fdf0b3a45347f3434980ee173c0358349268e3fb47f4830b04f242743e4856f24954ed69cb8fdca737134c2f9847327354ece1869330a75f4ebc00253b18b4242729d7c10114ed4a262ae83e7034d21160fa87c90ffe211441892890cbd4eb61108098801f003c07053ab809616d421353a98ce613129d3c5cf0bb24242952c27725494e961168098a747177430453a180964e7e03b8092a62b41c481e9061061e040413b8a61262a293a9cec069253e40e29cdc59b084d4e6681c8067253e40f29cbc30f26614e563508602a727088403a8094a7231774995538f838e179c979802d059204729c6c56d2415003e93a800ea71700f494c85cd25594e2640e8806a64b16ec9b2507da64a41f43849074a70f01dc92353858abe069a9c1c46d01514df67278e510a6545961f29164a0830c3c18890408efb1df404c4f9f80d23e7c9be90730bc2084413880e50f3249d48c28811086615b42ea908b1f464e0623b920aa6fb01a47c8905f26fe027c06f879924ea461440892cba546482a3bec77d04424804039801502a60c340a79247008e0114025800525964cc47ed810126fe29cc2ae86dca5973f847cb80fb25953e7e0349191102249d413b80e48efb4804022804b005e00147cf877d1fca3f847b88fdf0b9a4a648c2883327011df67cf800500e648040258045002a053c0c88153008e4df4080855d0dba01cc186933100d229cc9bf833f0efa17342198811240e49d441880df013e3e549c0c69926954dfe7c8847720bd4df67cb80fb14e93e7e00280732402012c022801502a600bc2239249268e171c7cf8fe51ee2) (q (ReplayFast.packedGroup 6 0x3f2c89084530125097612e81e49fcb06140d94fcb9146443c03b8fcb02723f040228fe5218e3e840494fe59146443c03b905502723f0402290690121228e82a8fcb200204e47e08045085a14144518fe5218e01d49c9809520e244827f2c065253d228e82a900100ca228c89085cd086620543e68fe5258e431a7f2d0552002019445191210b9a10cc407918500ea3f9488d845722164dcc818932120e30874835c71521ed3f96451912120aa4004266869902022a44358867323463f92451d055085a4004032845b223604042188811102a131493a87cd0bb641ac863822100ea10b42628211264209c4451506b80ca09dc2ec93b89f9704e47e0804500e2024409c8fc120aa41ac7e590c7043a088487b900d8e2a44827e5d00d216241c4887844d08a6442c8908fcb0b9e3f4a838c06b201a42c42ec8fe5256a08a441891210b4642742f991270d3212c488d506b82723f04038930aa073176c9ca500d84463f9209cd0550272400480680712071403e2d7920323024b12806c139200201c40559055201e4034835910f089a1144885911b20df127423b8a28a0d7415409c900100e2403c806842d0a0a28b2833c477150141963879128a01b041c88d8451201a116c887910b224201b401e85cd20774ab420d500fa0aa41a4863816121ee088c11490b1224200ec12685a30b9e1cec3dd91b9256a20cc88785f308a21a6488d4139a0aa027c07c903b0272064480790652642419c8639069843a3f92833d1a50bb2173c887845322414196032807700ea443c86385d904ee4a84219500fa01e415281ec5e10b6e286e979821103d620a40f44139a07603e404f905500ca40f4887850502c2286c87b815b027240c4832927f218e01d410e9320a0cb011c01d803d2162442c11182f320bf170c0f5503d8156113422984512216448488d849d080600f423b92991126285c40181390ee540ee07c8a7720aa141403b90398126011c807c15b2061403602584570129402e2e181e89fef114c04c4fa1889a11447d04fed895a449a7f5c55509fd3f960b090f69fc34bac9624fdf809202425bdc34d068e0c3c5bd4fd38086168c2f98833230a46e4905920308e609249414fcb88a2446c34684bd224d3e8688d910b094640027cfc04326e2074a251c5cf2769127624e851b09453e5e2ec806f1f2b09e44d94f898082105a7b8c5cd08662044903881d10624e6a330c28f0bce46821a4c28f252104360fd80f302a10396910929881c713cc362811c81bf0d2406f80e3021a3f8403a80e51fa61984048804702b63f2a330c21d1f2d04d6168812e81cb114c0728fe4821b043407180df00ea001409a8091008a041c7b8421380da10ca09ac0e301be10b4330410d81c6037c0868f951fa63e242628db91b6e084c0ad81351f953e260718f951f113e5e0b08fdc9f2b038c06f80751f2a3e5c4168fdd264242227cbc0e301be3e548398fed0e123f927cac0e3021a037c330c221043a3f947ee8feb0989043607180df06920014229844d1fca3f7c330821d021a3e2684c8fdc8cc301d49898f7108ee4a64403881d0d32134a086c0e30692114c7f280df01cb4a3c7fb40e3800a040406f80e5069211647cb80e3021a01d411085e1042209c4989866100d23e547c48d811b0610c44078811230a49d4070815b00063dfc9498fa102c23e4c17b82131f370fec1b94f9580d2027c427c84f01c119860348661109f4c6421840e39f2e001406f80e5044201d498985e1042209c41a48459105a41cc034884f1f2a43840c880e31f3e49d401e881125763e8a7cacf951f26059c7bf4f9580d200f4805484f80d23e54427908a9f2f037c072834908b2114c840822100ea4c4c7cb800508ee131480893c92125228e03484311146204496a927525864e3a086c34901ca114c26240e581be01d4002810d085a01a4072821d26c24c4c80690ad1f36175407d809f0866204493a80e104e2468c262500d800a040408680e5201a037a09ac0470269403603485cd0866204493a8075043a4c4c9b0900f013e15bc070900d04e2468a807c7091f45403638490b4a017027c23b92d2903711cc326481987ba1002399c5bb0af31254215456f80d2478413d931a81cb0434216834908ba012c00280df00ea15bc2f380e5012115be086842d098913462f58210821b001406f8579043a01d4989936106924c84048802f009611742f6918326460844194832320c609c4080810d09a215bc3398a908adf15bc8079367100d15be7cd84770add13463428699214e4ccc72a8e531f36184c14390af073611dc26845798af241c2268c3fd0e661db48d684d10c9a206c2cd9185241515be854933309a6206c40c91850956482c2b7856d0cbd198681d8f9500ca4dda2bcc0df0cc201d42f68349089a4c842bc900a94af09142cc457981be01d4990821104e2001480687150e1e1a042bc466181be17b400280e5a0fa039483a8713020242ac85793470d7a42a499986fd0dee09ec0fd8a570eb22962072d07d0e2a1c3c080869920fe41ec2bc93470e7e135c83c88190b9209ec33040e381ca0024071500d8e2a1c3c83c906f201a15e42e4868d277e4dca805d31120e93fbe90f84329fd3481c9d74fe78a4e14c42614fdb8b0e19327c8c55d034d2be605182469087091411e86548f330edc1d986d68af3) (ReplayFast.packedGroup 6 0x17cc9a5859b0b3e1c54885912921ee015c17a81eb042e4a6c86353418b86015c2145287813a448489385a30b9204e47b680891f82017c9db911b250e443c9a0805f254d4ede01885c9020a1a34947c83901154a1e09c8f6d01123f04943809d2242168c09c8f6d00be02247e0803101161e248dc90a8a50f03dc9434fef88e6482a044c09d22424f3c85885a3224e1724044928f250a20dc9a0408982723db402d805f00c201740449055218e40047f7910f013a4484893819b24b612bc358868f146229ec21b810ca51f4edc7f7910f02723db404580fd02124a3a9e9c0fd01154f3e9e7927ea7a3085c87b53cf82723db40278fef221e10340e293cf200201f4050802d0222415402f93b727a2022c3c5881d022a3fbc887809d2242449c78f8f1d095e12ec88d818d0d1a134c2399244a7a34efc257911aa79f013c9db81391eda0174893809d22421724347827b01fa022c3c592850fb620dc15b934b0be60924885859f237a0bfc89453b79fde443c09c8f6d1e3e3c74000802f000600d401b80332162442c81885c304de446c9df93b72002449c04e912122361a342e481391eda1ac49528a31218e085c91053b78b86028403e91cb022a4edc25d53bf827204247b6535784ae0e6a137c44904dd4bf60c2811124cb0bcc0955061a0c2134a7f7c1391eda018c893809d224217247f78051221616849ab900d813a448434791269fdf04e47b69127013a44842e48fef200240348c6c0fd2479403621684c502723db401a80372162442c2e1848d08553fbe05081391eda018c893809d2242172480680370066442c81892fd08e6123488d868d02123fba806c0a102723db4806910b231a446c24692fd02ca40c28c6c1391eda449c04e91210b92042491e40078b92001a806c09d2242168409c8f6d00c6449c2e492a726813e562d792c4813b04e47b692650212446c0818fc1276a442c01b809d095e443c7ca804f216216bc962804f2162200c40592b50efe40348634f9582723db493281092236040c7e0809d095e443c89385d100c646347ca90c6a31b04e47b693b5221612bc88780631e3e3c7403d903d21624034129c2530f7540362d781391eda00dc0e9920305a209248c6903102ae425c8069054a76b16d422a826ea4cb449c932910f276a3e5c86353b5a76a442c8939265221e174409c8f6d013a3c7c78e807b277e42c49e6c03524794efe02b903ca773015489f426f80a209ba9dad12724ca443c2e881391eda4e7601b923ca4cb04e47b6939d00be018482a9265218d4e769ce927ea75f093415b539d82723db49ce802f006a00dc858910b0b6e4e9e2258428a73b449c04e84af22361a4403e840d02723db404587890f0e1e2c8c287ff0fb6207494d90c7038e4e9c7e080a1009a4e74016811120a94e9e9d3805300aa42c498f910aa74f4e9c269503d843640f29d3c47308ee442c2da91a2a73b04dc893929b218e071c04e84af22361a4403e85df081a0284026939d23420844016821b0592087c0c2834506fa0e2413384d308e6035225dc4b509754a6e2e9929aa73b0134893809d095e446c3488271056e09249cdc18524d5027689381391eda400402e827b01fa4e2487b939b0ffe481c3cb937f218e178410f80e1013a027c7e091e1221e020c991821106520a6411e939d030a0134066539da0024e2487b81391eda449c9cd87ff26fe431c41692a0a7374e2487b939902723db407e805d0f0e022a9ccc1391eda00bc01a8033216240c49cac2250b6e4e3e17981eaa71304e40b48f6ca6ff174c417535585aa4d529b8c5b30c054d86239935d8b5e482a969c5d3006203dc96953558b5a074a995c2d316d94c7e2d79380a0df0414837531b8ba200c4082923c88d711ac30e531985860d127f0c5ab1fc14c4695a8786a5c709c407a527fa4fe40c2969c2812587022c918d23103e94a868bc9054a523204c219528fa2364a1e2579000a4ff04e40b28f6ca4cb04e47b6882d244305a487b521f82ae41528d2c1391eda05740ab90f705e640c28d1c44b084d462e2f68210a2f3055c818425d85de097285ac6990be542be40e84d2a15b482c8bc85f2a1574ad486350a9807609349015099a7163f0284bc04105a6074a84ac06b061e07da849c075263d42262e081eaa1030eec8b0507f8b6e07a2834d1b9106617ca7f6c0430b5e4b141698fa190161dfc0e94139a0d242c47f681391f42443c834907f224242c403990890b5e4202844d07f22424224858509180de176494d508ba56a1eea844c0732112203c04882212322431a844c073230a421c840d0812215421e02192c4a1031164049507fa1623fb483f906a9fdb00bc02580451fda442a83fc5a30b9a01cc9d98093043a431c03790712216115c88d907d8d3241d698a85f2a0e3010c2d1900f258a200c8c287ff106607d415185f2a0d304e4024906922421c5487b8223276541a60248139044e4eca806c82d21ed3e867d0802f00960124022910b21623fb67e0824d201d3e8609c8fa1200210340398fed218e4804226845308a2442c890911b0b42173c34c85f301ca20cc7e0918501423f4c9b990b12062071489c4fed80e6024c94790f708a640327d0c13901b2480422991211f42431c947906a9f97019c13b85cf25c5228e34c868f1fda446a09cc1391f820114451910f00ee)))) (q (q (ReplayFast.packedGroup 6 0xcc02b8fe1221541be89591210b6e07ac02b804f1f82442c04485db02723db430286a320de446a30dc1391eda40048bc4291a49604e47b69001206244ac89085b70112176c04e927f038a3c7c78e801503d60b8c17a82ef243e00ac01181190d92166430d839b0522069407a524b82723db48009287206140068959121011249fc04e8349218e014c9ca90010bb204e47b68061013a066c8ce91a5861a492a855c089013a0d24855512b82723db489590f702c640c48358711225144ae044809d0692431c2ec81391eda018489591a520aa4bf48e281f5061a09c442d52fd811202741a4930f218d49fe04e807d00f2443c82a9001234a44ae1b983ff2255426604484b101394006044809d0692431c82a939721ed0d2603d834881771f7416f409d82723db4800805d25fa442c01b93a701161e1c3ff809d218e4b1c05d81391eda400402e92fd221600dc9d3808b0f1246e493f809d218e15b42e7912126da426485841358b1e1b6205dd0f7026a04e47b6900100ba4bf48858037274e022c3c392070f121e4c93f809d218e05ec0c28fc1013e02ec23b911b011212b49c4413582723db4800805d25fa442c01b93a701161e248dc927f27ea014c85885af026a074a9fac1391eda49fc0ae91f120a94e9e9d39000a7db04f43bb53a7827203f47b652fd82723db480080fd274e4fb47e0927f00aa04e47b6900100ba022c0af8169006a415487b92fd21614fce89482ff27e307b421593ef819604ba9d3c09d218e04e47b690010f0e1ffc9d3884d22414e9e3c3920724fe015404e90c70b6a46449d3910ea7db027486381391eda40049f691210b9e4c143c387ff105d4fb680081391eda03dc018809d218e4fb496f910ea7db49fc2da8055274d4fae256849ea7cf00cc96253e585a6073a9f0d2eb24154f4607e81e526894a8607e92a0a73b1a8c0aa5389a322443a950c82f03cb4a843e5409d82723db40f29121271243dc416905522f20794890938921ee4db404e90b0a6db014c9ca409d83ca44849c490f7273204e47b6900101fa01743de809ca5434a14045409d811202740f29121271243dc80691290b5a4e6484cd0a903a63f04168938aa01b16cc10f920e9f3f086c0f54f9b8d820b3a50dc5c300ae286a243c21110524bca0f2c48702723db404485e703ca40c47cd86d7250d3e6e09c8f6d03ca4a8236bc07f065e4bca0f2c48702723db480080fd0112179c02e8f1f1e3a3e6c03f811104224bcc1468287066a0e6c0f290b1006a168c9b6808b0f1246e47cf81d322160b448e941e580a60be40f283c10dad3e6e24381391eda400407e805d20aa3e6c8069099005e00d401b90b120be442a84cc1391eda400402e80fd20aa3e6c806808b0f1246e49ce90b127d242629cec1391eda400402e80fd090e41547cd900d0112179c02981e5025e04c41e0801d042206148b0500da252167c16893d10f1246e49ce81d320194e7609c939d1ed94f4609c8f6d01164e7601a900da34a42c27cdd05502723db47cd82f720193e6e800848720d642c49b68f9b02614db609c8f6d009a3f049f487c1250a4c12835c0530b820bfc0f54f9b890e02242f38f1f1e3a0074089821125e60a34143834507360bdc7cd448782723db4800805d01fa121c9f250658b424db2451ca7b086e2a42243c487221e04e47b6900101fa0174451506180a21092451c1391eda419404588a30f1620743c491b90e2a1c3c87b9129042e16fc85893e91f8209bc88d80510b7e4182832c1391eda00d483544b981fa4e72243c1391eda1734800805d01fa4854832409d82723db480080fd00ba1a1404e93e1090e443c9ee906a890f121c9f393eb1f82014438791290b7e10aa243d3eb1f824f9c205848709264fb420e84b8a0cb04e47b6808b006a05a49e890b08973022478f8f1d0972199429992330d7e41929f6c083011204e47b68f1f1e3a492425c853309f2057c82a53eb82723db4018808b0f1246e49f4906ba162085c83553e98b4642a29f3c1391eda4f9688580370b424f8e045936da6da1e229f0d3e1011102768008089013a4f86890857f8d4244aa12ec24d1439027604485e704ba02743398210813b04e47b6807f0139097609c8f6d0d0a03f404485e700ba3c7c78e90f70afe083c99192f3051a0a1c887801d00224f74858825d07360b8c167858103d515fe87b81391eda1a1407e80890ce615fa9efc77b0ff60fd29edc7db056d097609c8f6d00ba4f74858825d27b63f029eec5cd27b915fe19183290112179c09c8f6d00ba084400d80110106443c2e6857f21624f7601a93578b464a3a2bfcf1f1e3a15fc9ed8fc104ba4d5a9edc5cd02723db49ecc031247915fe0f281e905de15fc9ebc2470735449e30d8246a01b057487b409d82ba4152044d127013a44840448fc1201a42c49eac5a30b921a3c83490a8a60b00c402e9304a50f058c87b500da50e1e1c3ff912702723db480690c7279f018494d500da01a4a1c9428837224e027489085c9269617cc885859b0b3e1c5402b912921ee0bd410b81eaa76f085c8c15287a50e415409c8f6d276e016c030805d218e40040cd81391eda05940b4903121ee0cbc8ce53b782723db40448fc1267f00c499f528782723db40448fc10062017c99f9285106e1e1c3ff9287216204e47b6805f224e027489085c9201a) (q (ReplayFast.packedGroup 6 0x11ec23c8eb91d6a51ac75e8ed10c3608846a8946d80c644aaa35c24f08161a544a086a51da151962c1817328ca0944a34c93328cf22fc440c0b3110151960bb81731b0207a410b82191b1234ec0b1812d1af551661c1839504d636742f78da10d625164a31cda11b3a16741c1839504d605dc1c581791b0a0a5413c8923049e36040e2802d081a3644a2fc06f2139248e0bb81791246248401654598b921674342817702f2071c01685f31062481ca2f945928c3093c6c0545f82f205dc2e481c728ba00b420685831b2207a410c85751a7551760bc817723963634029937b1af5516e2578d90a8b313844974a1b8bda020c50d5457816e060aa2ac6310c7616629d4c4e1086e03cc9d4545387920c5c1fa87fd8fd21ff230cc7210c3214caa28c1c9038e0a4aa27c141028e00b2a26c2ff0535512e1218298a893102c2078498a88f18e43178598a88b1b3c3688598a88716242be86d8a88311a424c84298b7e4ee4214943f818e063a291c5290a46140aa1ed1310f5e0f6ca0a81970cb20364265543b89ba4c0aa1cc3ad0162060a972c69f25c950de0fd8296a86b0f1439c53ff8a8e4ffa14dc5c103d90a5e14d8389052d50cea14822aa86307ec1a3542f8eb219c4a134c6186ba0d5c630542d83f650ae0058294a85316dc0f6542787da1d3aa12c6cd19c5503e29f940ea84719640f783df05295086278811ca83f0ee48c3541d8a32140aa0dc07b0419506699184c4a82f196ca0ac3db0a961d12a09c471015150462de81e8a50f047c94341358ec61ce48c385b9026a1942a07c763230d4aa62c492a8a81b14dc39447f58e321b9415f87f50e85502e197807f233940063629000a49f493c3a341998e8e44cc0cc51a981b246a2a04c55b22811fbe3f487ee90bb21ac42e90970a161ca2a03c65b0e8150160fd8294a8071d241a154018a6e1caa9ffc3c5230d143629b850ca7fb0de412582dca7f707f401653f9840e498a9fbc6eb0de24fd631e86330b314fce1e78742a73314fc1e185510eaa0fa48c3874d0e9e18d49cc539587864e529f8c65b0e894fbe2dd8428a7c3152c84b53cd8a7e1ce29dfc31b274f1fa43d953958a7e4e52107c5e7041d4e662f191dca72b1d7c90e538984ca16f40f55387876214ec30f8728a6ab075497e930f8e5a099a97ec1d506054bd62208598a50f1b2c182527f80f600b2818c5812061492e3668c6aa43f09cc18c521d8c82461a89cc2f70cad44a61ed8743223744cc0cb510fa3ee1b623c2c857026e1e12885c125030143de42c87f6a18f0e3c13345118712099a240c5110901425e1ea86e50e8511f684b847ca16307bc14a5097902e1ea2818c58f0c993f0609b86df06893db60fd829283cf16dc0f34f1f8b5e42a22bfc5b7097f01240f442ef88a64e1a148c5b525e906362d9861a8273010c9aa91812525027603c91388113425c2bf81391eda02240178035006e42c488585b7085102260c68089013a04e47b684b122360bbc90f418d8112027484b84bd221e04e47b684b7097e0bbc2bf82911e3e3c743c48787230a46e490391910866431c2b681c700f6086c10f90b121ee42a401a93552406074c7e0912904920b4c0509031009a44fc885920b08e603540c691530a660454016509785de15fc84b844b221e4874910c787240e10c290ec57f212e115488d82ef02723db490e921f8212022a90ec57f02723db49cc9220a3b301e408891caa2f317640fa509782723db488580370afe0a442ff82ef013a022478e84b1097e12f425b911b221e0424045923d0f1215b42ec91852372482c863847308ee086c10f8fc1216243dc050920303a64d5484b824905a244a481886d9009a47dc0c680d4a25742a408187bca24315b40fa42ef8112027409c82ef1ed915fe04e808902723db42bf82ef80c60bba2bfc09d011215fc177500182260b3a2bfc1391eda40040178037221600cc81880311f8215fc85885c322420bcc9f851218afe42c42e1912121ee1c449f950aba7de07b2800d1210b9a4854800509980f61982800c1391eda022c0849099223515fe09c8f6d2242400488785cd006a027404484b10afe48f2837c03502061ef49f45001813a12f40444291813a022425e82909fc3173c2d190b48aff042488d4291a21e022404e8349218e176409c8f6d052242c401a90010afe448491e8fe1011202741a490c70bb204e47b68291216200d485587bb10621cec15785f28aff02242bf81391eda0a4485880350bb61a8c22a910b2156200c94991d9225141562ec93cca003443c044809d0692431c2ec81391eda0a44858803500c2446c9df921c9fc315fc09c8f6d052242c42d785a32216448422a911b02120a448588089013a0d2486385d902723db401a80612439186e2ed86a10c0915fe044861b224215fc30d91212132446c04485db013a0d2486385d902723db414890b1006a181c5c9859b0b6a442c91e84cf27c1186e14890b10b4604e47b680350c362e4c51390ab0f760abc901461b852242c42d18089013a0d2486385d90d0a41d2195c6a30c0d0a46044809d05220bbe25e910e852349fc044809d0692431c09c8f6d1e3e3c7489591210b6e4004818803324960a4430d905520de0b8c17a82ef22523f840f491792526442c205924107360694195814ca2f304e47b685d900c24ab27f0c1391eda) (ReplayFast.packedGroup 6 0x5dc8e581751bc600340a68e17065e4f3e6fd81631d29385e02f800d276e05a470b400d8d1618446bf800d1c41385e34586111b123a44006c25108f600326f1c05f00c6382c7708e3502c64edc7524bbf895e3be24aad4611b02396c081868b056e1f6441e884b1c960154461cdeb02ee05d40b181571c8e385c197814c909300ec424946111861a2c4aa93cf177e35140818de30fae390a6f1c84912aa2efc9e78d4502060e0c1ca826b0076230c3459461005e28746f191a128b2087c0b48e46a8b300bc6a28103046a394c1978e1700be022c2e4859d0d1620e26f1c5c70bda17847278e5300c616749474bbfa79e255401d884911861a2ca30817902ea07443df87db177e378c07a8d3e9bc74f3c01d884911861844a30868b0b5207443df883f0c5a11e43ed8bbf109605e40ba8103056e0aec13c945d28b2518401d8383072a09ac298852700aa378c26085ed0422518c5f5844b27aa3bc2a31cdff0d62087c0b18e989bc705e40ba80f507e605cc0ba81b70ad2378aa2ec17902ea03d46dd53cf92aa00ec42488c328c200bc6c08d3b0b52480c3dd87ff28ba518c9e78d84a8c71a2c6c085a9005e480c8dc883328c6366410f946582d23622a31c5c90be551761c1839504d605e40ba947b1695255601d8849118651844aa8d810b521a2c017817302ea480c3df87db0c3635dc13d93290569255628f85310076012c2508383072a09ac42488c30d1651840bc817512aa07443df883f0fb6212c5df945981ea370a5dfc27b01f20ada4aac04b02f205d4725847b177e09ec07a8db69187396c2d48da103a21f0440488c3009601546b281651c15230e6d0802f1d8a220623d920a909300ec1c1839504d614c40bb81730a3e05e48e58053094221247628da11c1611ec1288ab116a2076c0928bca9093147c298817902ee472c250803b00920e0c1ca826b0c221a2c44088c31a7621246c282110b8e1784a2e8d9891870944461895188f62d42461c2511aa2040c50e48818d16014c024817902ee472c017888104a2230c6a88df70206254473687d784f2174c03082b70fae07d24a8c17902ee472c10b81631d21230e23d85a71083212c42088bf9012482a440c68b0c22012469d88491b0a086c6cc85c928b9212613c85d300c221240fa403b87060e54135853102ee0e2c28f8179007651640e281cd239651d401684a1110222fc12894651b423614a3182950d1609e46cc89610c02254245fc40d0a3e14c4250839502e60e2c6ce8f151d823b7445f82951cfa09e44aa80b7118522fe2e8803d0432086c6b08f030206018c045868f266e4d2a440c383072a09aca2c817902ee0714016851f0a62472c250817328e222fc4408383072a09ac28f853102f205dca2c91cb0942071401681cd00760e2ca32829528fd516601d8383072a09ac0bb838b02f251bca30947129020a540e3802d0816520ca3594671b421a2c4a094591b321ab46d6546782e6519aa41d46102e622fc440c8811b395206a30947f9246186c29881770a4e05e4a3b81c7005a51f620684caa8f709ec07a8d76a8c351eca308d9ca8df00ec1c1839504d614c40bb838b0a3e05e4250840b005a071c14a861b28ee248ca3d946f1b3951ee12682511cad51dea3b827b04ee3a02a3bc5310a4e147c2968dbb27d709e48e0461b82f205d407a403b87060e54135853102ee0e2c28f81790076186ca3b829327d607148e5802d09421034a3d8d851aee40546c8547b84a251ec49153eb87160e0c1ca826b007651dc149861b0a6205dc28f817928de09449f58923005a102c250947ba8e211eca3cce6d04ee370aa37cd851aee360413b824f12454fae1c58383072a09ac01d94770526186c128892327d651bc26e9478a8df05cc12888bd28de51c2a3cc93f055221f29f5c383072a09ac30d9477007623fc2c285310a4e147c24f84c328e24faca35547582ee05e4a3a54778c360e0c1ca826b007614c428f84b1093e12f4258817702f251dc128947128d611e48e58e751daa00142ec806f04a60742a3bc4b102ee05e40ba8d950d2e51e46c0824f28e251ac205802d28ee24faa3cc4b102ee05e40ba81c5239600b4a3589c528ef19cc07a547583d207142c1802ca8e70f341fa547182ee05e44988933005951aea35847908ea3632a35cd9508f63ae230dc383072a09ac0bb81790c3600b46ce81c51cae09340b988bd28d624c4a37c0b310f951ae6ce81c51cae0934298851f093e12c443e80f91ba54fae298851f25c64fac21352e3889a112c1175291a52212b476e52918bb201bc948461b87060e54135803b1cfa3674298851f081610342508ec11dba00f42ec806f0c36395c12685af1266480c23b87bb1dea1ffc948d2c70962374a30dce7d081a3b742ec840b1d8200f42c181e90c363c0c1138d61020648f230dce7d081a3b7403785d9252201bc2ec817902ea1f2c9a281f525c6374a01dc53102ee147c0bc81c7005a102c2068583094200ec6ce8ec11dba00f430d8e5703d2086410d8d611e06040ca34c5cd2479186e0b9824d28d100ee28f8531081612842069465049e16a4499803b1b1a3644021861b1b321a542e6900da0d21cea30dc51f0a62102c250824f126600ec6c684751b2a160c1c186a3128218946d689450e7a403430d8d89044205a469d403b8b52160c206840b0076))) (q (ReplayFast.packedGroup 6 0x379aa2dc17702e6014c096539d85fe04ca960c40d00593cae2dc86bd25b63cac746928f8c2648ca930cee91dda4b6c7724de38b76109a5e5c17702e604b2558c17702f2165493044278916109a4a8c4df036d220626f81b28af7136430341558b0e195205cc77f0af500ee0b9812e801300ec017800901723b040aa8d61009251848078e5690ff28fc55780b317c5212629384c2908f11dc5f84155801200ec05c8ec1005e36740aa8e5700a6003241dc1631d4105560818f1f0f824a140aa8edd00c6022a0aacf1f0f8220249429305263e05546e94839813e09ec07047d9801a35820aac4af1de902e60258d6100aa00360b28e06801300ec1c1839504d614c428f800d0012055412880b90096128441d808f108e2f5441c845b08a23af43ec8eb4908f09444a8483b8a3e012c29884a102aa094441d847b17c520ee0258251107651ac5f1483b84a212c46e180f914851f662d4887e81730e0c1ca826b0076003400481550fb2211c2568d55107611ec5ea8d510b5207448dc88331092357434a80b890770024006803b07060e5413581550fb2211c128802f11022f540e887bf0f2a20ec4ffc09f01f202f2440c5310a3e104c2508be2908f00ec006800907060e5413581550fb214c428f8881082611ec250884691032f546a885a908aa11246ae8d5510ff1a542e6906903a1211e01d800d00120e0c1ca826b02aa09445f847d984a20e0c1ca826b0a62147c24f8d5908f21f6241ec6a11ae120ee2588d3e907351ac75c87d9820e2902316c1731562011c0248383072205d40928bcb26120c020aac02f0a62147c69d804b0092011c2508d8d28c236040aa8d990c5a1f64a358bf08fb3176c22d86a326e118b66bd8d8107060e4431641558b4e1a5439d87c12372202441993c31b2a12b46c880b98b9a17ca004c00d001202e46c8803b005e05dc0bc84ad1b2a1a5c084815523963634a3582bb8b4e4f049054155801236540848697007600bc0b9817528c236042d481550f7e1f6c99482ba81730024006803b017235dc01780fd00c6022c3c4918523721f646c085a902a91f660bb81792396014c6f140b9805e02e40908d9900c6022c91e87890ada17648dc8d850692086c0aad4612406360205cc10909623652004c00d007600bc1c1839504d6040c00481550fb202e409084b11b9d048603186950b3a173494740b980c610140818251005e027c41c883b1d7a015c02a8e531c0606f40e887bb0f7e1dcc3ca8121017120ee081883a90731a542ce85cd10724c123ecc02f095a040c1288ed90d2a20f43e387d9056e09c442380551bf612c46e393451ce2055c0b185e7234238941978e94908f14c428f84a1108e3ad241ec59d0a6205dc293851f0a5a05e48c291b903a24df48e588811d690556004810304a2003401d8383072a09ac298851f093e0554960847928d63bc476a8057000a06f49f487bb097a372c02e883c82ab14c428f849f0012040c128803b07060e541358a4100c6040c23c946b1de2015c34a93dd00090026006803b005e05542d4939d28da14c428f849f0b5242a43df87950f7606f40818251005e0e0c1ca826b001220f60178173148227fc43f847928d602bc02a8773024237fa004c00900ba02f423c883ca73b05542d490a90f824a14006803b005e12b4895930500c612c46e352c1820609441c1839504d614c428f849f1481212623990a2907b372c25e8ed482ab0034128803b07060e54135853102ee147c0bc883d02aa472c02981db044a1284424847b1d22058c6fb4849979621241af8df2909305cc0928ab082ab09441c1839504d621242ed85310a3e4b043518bf102aa1282960c5310a3e127c002869717ee1a847335011a4162556913808a9093176c23d84791c964e74002483d820609441c1839504d6287241dc47b202118b66d2830905b22f32006c395109209c401d802f070609ac006883d10762f5412785a924061eec3df84ab107e18b46b2804b1d8918b65ea85a9049e09c41ca838b0c221a2c32f862d0ba2212c025946b234e3ad2425c395071634ec6aa8107234e356241dc383072a09ac138883d07160a644aa945b0c221a2ca318d3b020e212c6ac883b234e12ac9608d54a8c7147c2988413094205cc0ba804928c23604083847b000a2fdc27181b2a8b735940248e5a92ab169c017824f24061eec3df87c1095620fc4048955110236824aac5a708261844345865f109618b42e8945b28d520f601789550d1620f469d804b00923634a308d810b4e0adc9018e17a3721f6241ec68b04a20adc3ec883d2372212c0e88bd597aa015c0258d4497ab35440248e4a92ab14c428f8da11aca094402584a11d8a211e23d8a40801b0e541c58849052a0a64138803b005e0034a3089550b52480c3dd87bf09561f6c42382b70d161a5c6d08ef9095e51b47704847872a0e2c1388109020636546d091a70c221a2c32f85d11b2100361ca838b10920a54138803b070609ac29881770a3e05e48e584a1001a04240818d951b42469c308868b1b221744031865f0866204c423400d80a605e40bb91cb04e200bc0068e1717a951767108e9128b30cbc9394e178d1605e40bb91cb01161e243c591850fb60adc1288de39b1a35ec2d393e697ab3684762825108f62d440ed81fb042e2f2c5ea83531d49003602f806302f2) (q (ReplayFast.packedGroup 6 0x135c01d8d5d1b32040c4468f07072a05dc1c1838b02f212bc14c8dcf04f601648e582651ca628f61268a3680b3135c01d8d5d12c222342578d991b9e3c1c701840d02ee05e45268a3d1cf2071c0168059042e29560b18e9c947b027c02e81031479293626b803b1aba25841ca888d071612bc14c8d991b9e027c783805d0206462c73c8a3d8ba64a924b0c4d7007636644468f071db217446ae810327b122060bb817300a649922bdd4591c5900ee440888d0a62149c01d85df099500ee4408395111a0e0c01d826500121aa42d8857b038a05dc0bc840d089e00b40eb860692a300c401b8d8c910305e41c183950076099400486a9111a05cc1c5817501ea0a5444090a0807700ec491c17302ea183e26d81b28af714c429384ca82db05b411d8a3d054629ba11dc29f054e29220b6ca3702da296201dc0090d5216c44468531072a149c1c586510b0e00ec3028603043e113c14a861b099505b61568a4c80770024354860f02f205dc2d886510b22164c016802f0b0e15ec0b6888d072a0e2c01d823b052a180c227861b20ca248c3c48787230a481c4a892cf1bcd25467728f2323c2376a491c08b02d2018c74a403b87060e443078303001215ec0bc81770d5216c432885910b2600b401d80588c1f002435485b10ca2161c329888d072a0e0c0b9838b02ea1cb430789230c360a544b0840112a1258610f86049247002435485b10ca2161c302860f089e22341c5852700121aa4329872d0e9e05e40bb85b10ca216442c9802d0b0e163c29689230df24e448dd8501066608ac0ed86d89247183c227852d0a4e13fc44680090af605b4832839507160a6435486530e5a248c10f947714a9248e1c18173071605d420081b08c1f002435485b10ca2161c301457b8b62122c22a842282db22346b28d3b072a0e2c0b6860e8583019c952416d911a00242d886a91a7605b4329864f0b0e0b046a8857b09b2181c00491ef1ae115ee239803d0422186c10d8d3f1a8a027c07c824d0b5e42a48fc80bc8583354449184730582087c2bd42c192c2086c16049619ad216ac01e8d45117e42a2491cd65072a0e2c307cd49052a09e430d8d3f01f2294a0b6cd511aca1aa42d88395071605b411d8d49052a09e4307822516c9183e2d886a90476352413c8d710e5a35340e28d690582183c02981db1a820b5c60c460f8d5205dc0bc802d12462584157888485830e0c1c881e728ea014c182423b8bc251aa0b6cd650d5216c46a2946f08e61944307816d1a8a520c12682c1047635c2160c5270a5a087c97086d70a062d5211dcd4d0e5a1c4c6b4416d9a8a16bc12681bd0806359469b839502da05cc1c581751a920a5413c85d31e3e2bf45a58aab0f761efc11580b3015e1ffc41587db069a0acc11d81f305820f341d193dea90735142e385e10bbe35246aa827900de3c7ca3fd13d03e951be78f85af007a22fe45f87c0911b002434f888d28fe51baa40c03500623602a3fc5b125ca176c26c8602a8df0024446866109ae36646ae8ebd0062040ca378e531e3e16bc3e0928522564c14031947ea8df3574a37806300ba51fe76c947b897a373aa37c5bd25ca11cc3308ebd01161e248c2920b0ada12b491e8ed89ccf014ca26488d89ae399c4468d99020612b4a378ed8a8e3018c90d8572a63b027c98e546f8062018c910d221011522360048383072a099444685270bb616f434f861302e60e2c0ba86050c06086c26c864d28da1d343aa8757036951b61ca838b0d0612c4149488d8bb6399c00486130d3e0e0c1ca82650b7a05e40bb81c507161814112821b03ae00b42589065052622ac34188850e920a9c200888c9ccf135c0048383072a099469d8d5d095a176c2de869f1cce3524a35c21b0c09399e6aa85db0b7a1a7c30285d9044a35343738d6d1cce35c2a33c5db0c0519862dd8660a8c70a3c721545b9d6a4b04725540ba8d23ad2056c0ad0ee54f762c78654a5ff04240818d94a583018c9ee506581fa040c6bb4f2b8a62149c2604ea9813e03e42b74e678d3a184c2f1874909621a0c69f8271013e03e4034931c8aeb107c01644d780120e540bb838302f2135c2ba8d3b1aa216ec8e582651a8a4f546b286130e1e35a46b8872d0d3a193a71cc4ad1d69379e0b2945b1bed198624592e48aeb00240bb81790e2a1c3c3848575239638e46f38da51d52397c83793d500c201747918e851bb60cc43304e399b52398c83793d500c601747938ee9097a377a6f3c17902ee472c20592db1b5a399c83793d500c23caa2f8c333029915d67648ed125b63b3226bc0090e1e1c2426b8d691ae24b6c6b644d78e121c3c38a803720ca379c40191850ffe481c419934309ae4d2c34c85f11c7215d49608ee48be301840fa82a90115135e38a90651bce46144199343100e2074384870f0b9a17c426b52c18a4e14b47708ee91dda39c43a486bd2375135e00492611c72042426b5065806e419271cce391b2a3be498284bd1b9538e625684af1b424c146eb4de7806e104c9b992931bce362408193052532022c6df8e9900c612bc74a4de7a816040c0458de700c205cc74292ff1bdd379ea0581030116018c0af817702f2071c6f382171c7237ec02c92c09c7305cc0ba8e38a81705cc6bd92ff1b49379e0b981750206022c0af80631bce38e6a05812f05ee38e26f3cdfb2306) (ReplayFast.packedGroup 6 0xec97f84d7015e228c0e78d9100c605dc0bc85751b02472c4a88d8d0b5b022c3c491852566482a2bac063001216c41ca8383039a00d4132808b0f121e1c3c59185240e20749ae8d8d150a368434d92af17a646446c241cf89ae00ec05788a3001214c41ca83830a3e00c455081cd039e09942ba849b1d6a4abc98d8ec48aeb00ec5408aa107060e540e682650aea2fc42058383072a0734132803b25fe002426b80af114616c40bb817917aa00b40e38593125618043278a55006239c477680610e5a44ac2d68ee497ab0e0c1ca81cd04ca107c5f2457582ee05e447f8b5112022d3c2ba9204954300ec26b80af1146002429883950706149c28f852d154209949be806300624bfc2d8931b0116396c3c3869b255e481c5ea4aa1950200c401d92ff0012135c05788a30a6205dc28f81792396126c60c8eb51542086c1128e711d2a01845b7c08b0f121e1c8c287ff241648ec2d59260954305e40bb81c502e62d445508911005a014c0f08dfb024a2dba60cc03b00624bfc031921b1831310e7628c431b853066031803b02f205dc8e5803125fe135c05788a301161e248c28c6904363062634c5310076147c24d8a2898870d247364c19a32210cc9c68e6c96c717843024a858d22134a540ca810f0e481c3c4824d049200c401d800909ae02bc45185b1150a4c6c5b18e5b0d364abc5ead20517a646447214bd38816176c0bb8179038e00b420f860296c7092429881770a4e147c0bc91cb09362aae95784c0950b09340bb81791c9e472c5428eb495030934124803b09ae02bc4518a8100c6018402f8e711c9e389410d9475105a014c9e74a81806200ec97f808a914705dc0bc8d991aba3bc476c803125fe018c4518a81049a394c8e58ebd150a1e240454a85a30a105a540cd991aba3bc476c92ff114614c40bb81730a3e05e452a8e53038a472c24d8461159e2f8c4d6802d00a60784701812518d1295603180310521228e031803102ee05e423b8ebd2396394c148d2b3225502be26b80af05223574451817902ee10340e3802d00aa059470148a389ae00ec1488ef11aba36640bc8177081a02bc0e3802d005e3af40e78e5300a6380c45181571c59228e0bc8177081a071c016802f1b323bc40e78e5300a6380c9db8a54852302bc01d8009072a0e0c2d882910c261a6c9e4821b04ca194484d92049097087c9e44291801202bc216803b0a62147c148849b150a087c8c1918b25c2212c97f88a302be38a2451ca811d8a1a4445186a71da12a06293852d0a062a0423b8da10d22228c3538dac9097149c29685030a62147c24d8d3b1ab235444259066950b00245428aab0d4e05a47584aab80760e0c1c58aab0802147c293856b036b05cc0ba81b495572a14a328a8500762aac0b48e98955700ec54285310a3e0a4424d80af0bda2aac23b8b630d2205a47524b63801216c41ca83830c0a086c1328bf70ca609343968e470e26397a542c5310076147c148849b001234ec6ac8d651aa2041c348847704ba2a12557c2650ca52aae0b48e9094df35fc52cc15d1b11230e2a59128852300242d8817902ee103405781c7005a00ec1ca83830722472c225805504ca49241488a59060229bc555824d11852aae0b98aaf179204940b48df294df35ec0b18d8894b3149c296821f23064e8c281429182f205dc20681c7005a01548e584130bda34ec6ac8d6517aa1a441268a5904ba0a4252ccd4107060e4410f8d4d06020b4c5e9825d8d4e35c2057c03b015e356469d825d001216c4206853102ee147c0bc8a590c261a6c53781c5239600b424d8d510ca211dc0eb8b9894df002412e8a590d36184c01d85b10a620e541c1851f04ca223424d865094b302bc6a4803b1ab234ec12e839502ee0e0c1c58179052a359413c869114b2472c22582651a8a09345de4a599ab234ec298851f0936354423b8b631866180462140af80764bfc12e80090b621034298839502ee0e0c28f8179015e36140308a6f0936254404587870ffe4a6c52c8da094df02bc6c2806100764bfc0bb8179239629bca4080591b4129be12e888d0011048e75c8e4b0d224eba057c03b25fe097400485b1081a14c41ca81770706147c0bc80af0936048c52cc6130d36194413281c5005a075c9e44123806210340bb817902460714016805314b2018404587890f0e46143ff929b1df23b1470584771f112966091817902ee10340e2802d00a625860b28dee824700c40918e751cda390c0e7cf1f23024c7a091c03100c2022c3c4878723721ffc94d8e5b1e3e3b12057c03b25fe09742ef840d00120e540bb838302f2472c2258265111a02bc0308122815f05e40bb91cb0b6202bc091ce751d02390c348824d17d61a9c74640af8062022c3c5881d0f0e1ffc3c491b902f205dc8e58173037e4a6c72d824d039e24b44958aaf005a0154705860302461a143bb80af09a63be2446c69b2135097601d84d7072a05dc1c181791b3235747788e790206223475e91cb04ca394c117825c911b22347838061020600c423b808b0f121e1c8c287ff241615b4417947a911b01840818839806201660f2929a8077135c446803b1b323c1c6ae896100b2296473c806125361f2493a883894b31034783817702f2071c016805500a63af47298f1f0f761e5c41cc839149b12bc6e748398206017441c405992c2))))) (q (q (q (ReplayFast.packedGroup 6 0x20d4110821904ca292444b8ebd1ca628f623b946e917f22fc90148978a62149c28f852d0d32225c94c80e5101617343bf93e926f9225e75a8e4b0b9a4fa42d19068906b225c41a81cf0246179c10882710266041c32c803b038e29cc0f78a3d1d6a310c2e68069263928f641a8699026610660838418912f20d434c81cf0a62147c01d81c714e6126c0998107072a05dc1c18179081a00b40248265083201240b98897145328a45a748358012073c298851f0076071c539849b02464f241a48133072a05dc1c181791d7a11dc7f3840d005a01241328e53049a2fc2099c123001204cc41a93c91b3120d60e7812302660d242f3821104e200ec0e3853102ee149c0bc8835009228f241ac1c70d3235dc080853102ee149c0bc8835147b00b4423c40d098520d66c081c714e6363402185a1108e4b846d485cb269620cc41a91b90fb6074c15c82d107e60dca423c0471af636041c183911b120c041698a20826700ec0e781c714e636340918009070605cc1c5839102ea088410e82191b3236246c086990266011c0478d7b06020b4c63781b10d3a1002099c0430b4205dc0b98179005a10346c885cd216a20cc8dc81d323ea0b440998d7a824700ec0e781c714e605dc0b98a3d0246087410c88471b0236646d08d8d1b12010c2d19343106646e40e991f505a235ec0238132908f00ec0e781c714e628f40918219108e0e0c1ca82650a62147c24d85270982041c0e3817702e605e4524c40d005a023c50048479b2a3be477893d50009048e51e85310a3e00ec0e781c714e6126c1ca8177070605cc0bc8bd30246365477c8ef10d1e3cac206918b005a09c40248265000a4fa454e8b510f7e02cc9ed41238076073c0e3853102ee149c0bc8123009234da091c03b039e28f45e985310a3e071c539849b072a0e0c1328e47008e3cac8c582711492041c4238ebd1c963b140918e1727d129265248d8c9c8f14c40bb852702f234de0168c19881a13025e9c24918322f4c4d94c19809251d25e9c1c714e6225c0bb8179015e2024206802d005e011c5248107049a11dc7299333278247ea524cd991b4235ec34c85c926f528f6298803b039e149c1108ff7098126ce6ca824d0009225e4d98d8c8f831a9c30241cf872a0e2c0bc81750f82073c0fcc29501e9073e3e081f907060e5444b8265039e05e40ba8aa101ea36444048673020e292460c86991db1202629885270a3e14b46c8824d26f91f061c18395112e09940e7803b00122f4c51e94771a6e36b41268de727d21f044048e47253251e2723c10710fa29ca6f3cdcf04ee39e26d6ce4304ee36da69bc5310a4e16c495792050a0e130a51ecbd307160e5414981f90706225c132803b02e628f42c289211182093405b8e4f12a6141c9024a3d807628f4539c17702f2102c025802c947b073c5e98107072a07e41c1889704ca00ec298817702e6147c0bc849b147a29cc0164c69a55e131a5e9c39503f20e0c44b8265039e00ec004853102ee149c28f81791b2236146bb840d098e2f4c016804b0936363495784a31b312f4e0e7838b072a0a4c6c28d77020209dc44141f98a62149c21684c317a610b41c18395112e09940e7803b001214c428f81f91e56306469b849b020e05cc6348a73945228065398a01016e28fa514c08f13fa28a405b8a1c98d3041c0bb817918d134de083817702f2012c634c02d18d2093443e4c69820e05e40ba8e530d3203d433988a8983300241c18395112e099401d92af240a012c22c93ee83f310b429885271b0a36040fc92051832366422c8a550981306698a8fe083f305dc0bc81f91b1a16ec025802d0b263e5c3288da10d3a36b20fcc5d91f2e368495781f91b312f4e424859107060e5444b82650012160c298851f0816126c328838b0c362aae33982949367093472548498a6210b44244897807614c40bb852702f20714024802d081a130c0e7817902ee472c298851f0936071401d8049005a28f400488971b0a1764037817902ea26ca44bc17902ee0714024802d081a472c298852702ea041c44b80f5098219cc45586991d7a089c9e44a3d881a364475a8897820e11dc44b41cf947a3b546ca8aa11b9603e40e74aa1872a0e2c0bc817501ea2a0625e8294947b39d46ca817902ea01bc2ec8a3d01f2372c4d9c0f504e226ca480c17702f223fc480802c947b39d40bc8175039e228e07a84d784e20a462ec806f1365073e73a8d9500760e540bb8383071605e41498dcb04ee2214441802d0092099451e8004815f10b4795403b8076073c6ac80af1daa018c55592ff1b2a135c45185310a4e130426192df1cea2a841488004839f002426b803b015e228c298839502ee0e0c2938179039e11cc54092ff1556130426192af04ca472c5508bd308ee3ad45ead2df1cd92f4e6c892df1b092aae0bb81792902472c4a84a81839e11cc26b803b015e228c0048531072a05dc1c1852702f234ec23b8d512396099455541cf8012135c01d80af114616c429881770a4e147c0bc81cf1a7635545408d452396126c6a8803d1e56184c34d864d098635c43968d690b56482c401920723223524550c21b06912a060e780af007614c429384c107060e540e682651a76093400484d7007602bc45185b102ee05e434d85db255e48142058603083e24d40164a558b6215d634d9466839f) (q (ReplayFast.packedGroup 6 0x14c40bb8a37a396126492140fb815603ec6e98a39146e358408280fb1ba602ac004803100c2022c3c3920700fa48e476e4a399cfa01ec01d4a3781f6374c0558071001103ee07d8d6101b2133429880ab0a4e130c03b800881f7036426685310156149c07d803b0ee7020c26140fb813e03ec02e8e7d0ee638c4018930514531e1c13b85768ee739f4018805d260a1e243c39185240e464476e8a290ffe07dc1868772945315b42e785d71e063c747cc844b27023b023b9c787240e05dc0ba91911dba02040a64577837e1e5c3ff81f503e203742bb813d0ee5288613b8a509367152c0cb49238b3a17ca480cef9253639d244bc15f1c69213e29d83b10e5120f689a83f4906b020c8c5482782e61e460ba81b0886301dc261425d8a62149c263420f824600ec34e869b02e605d4994868502e627f402d801102ee28941078a21025604946ff8db11c063f2c99c8def010637ea107c383071610040ba8a0906c6288c3378a3503a3152c9f0913323d9073e9f48e17056d04d601d820f1a7e01ec6a480791a8604d43c881cf044a35341878d3b04ba35841288383072a09ac1c8838b0682048c51d41cf8076083c69f807b026a0e0c1ca825d04d6016c0918d611a7609442188d491a8a07443dd87ff107a073c69d8d6104a214c428f8d59093e1a5c23c8bf68f2300ec008820f1a7e01ec09a8383072a09741358d611a76094403e8d551a9201e46a1817515e241fc6a281d10f761ffc09d91c4886335246b2868b036d097601d820f1a7e01f46aa807b1a92176403c8d4300b609746b2929b25f2084a12ec613026a176c12e86850b6200ec1078d3f00f2350c03d8d4900fa355400f8021072a0e0c28f879127920894132864f104a35b421891dc8f2301e46a1807b1a9201f46aa93971a9910c63a480f10d05097609a803b041e34fc03e807b1a9201e46a18d3b0022149c1c583910a5a1e4412684311a8a08946a68341061e097434d8501194d09766a483950716359414a827904ba30923c8c1350076083c69f807900f6352403e812300b6149c29681b71aca1a6c2808a90836f09e4977929a826b00ec1078d3f00fa355403d8d490bb201e46a18d3b0246007c6ae81b704f2359409a8d590d3220940728d6d1aa2178c3c88613104e35a42cf907c8f2300ec1078d3f00fa04d46ac8d3b0a620e541c1851f04d6358424f825108f211945f141358076083c69f807b1a92048c69d81b704f204d20dbcd3f00f635743c881b70465198618a8c20836f34fc3c8807b1a92016c03e8d550bb207d43e487db0cc235843e391b927d235142de801102e605d40db82b384924c240f641b79a7e01ec6a4805b00fa35542ec81f50f921f6c15b82b30d320fcc6ac8d7102e605d40db479180f6352402d807d1aaa17640fa87c90fb619846b0801108620adc34786991aca12c46ac41b78ad206da107c03b041e35540418d4904ee0e2c06c8395052634ec09183830f2209ac6b08251146d1e463c880d90a62149c41a869b0d52131a41ac20f1aaa00ec21d87910b62083c6aa85df0c051e4601d820f1aaa020c6a48d3b013e048c02d93cb1ab919861288695056d10c61248790884f05cc0ba81b2841f10b406c85310a4e130c01d84271a9201fc293852d085a140469d8123072a0e0c41a827104f63594107826b1ac20944522420f807601fc69d805b072a0e0c34f820f0862357410d82651a8a0934330443180b610c440791b927d2351410b87151a99083e2f386130d0601fc6a1805b00420e44296820f0862203c8dc815b1a824f246ae93e91a8a16f483592330dd61b2241ac03b1a76027c091805b109d181e2d886068f230934a088d448cc31984293852d085a14045f38791255e118a3c8c4730916354401e89ff0f221e5490388072595109e01d85d91a76027c091805b2549048e091842701f203f469d4427824600ec2138d3b1aee01e40af8d7e8c5b05dc0b98033290249946bd4427824600ec02d81070206356469f807d00f635546a48427102a1f340e74427a47235220e7d29b026b12c46b24123807601cc03881231afe03e46d94123807601c4293807702e605d40d981b1071614c41c18123080204ce2b484c2824700ec03a80111796048c0ad8dee824700ec008817302ea06c42938bcb00e201cc29680770a020e2c1ca80750526048c0ad8db0824705dc0b9817501f209dc586815b027635ec6108363025500ee091803b084e00240e781330a620e541c181730716147c0ba81b1036613ac8c785690802088c1b482650269109e0918923024600241c183950076109c0248265026605cc1c5851f02ea06c40d9856908020da43168135826a194a316c4e30245109e049803a839f16ec0258457084d04ce01d812302e605d40d984df0131048e01d8009039e048c099862d1de208849e4462d8076073c0e3817702f218b441a8049122600b241ac1331b2a073c091862d0692372c07c803b038e29cc298851f09360e541c1817304ca26cc51489008c5b00ec0e781c714e604cc75c85a11b2a002409186130a62147c24d839502ee0e0c0bc821d043209944d98005215246e4419862d005a10342c18ed50ca21734342934a8c5b001474c838302e60e440238dff060218b41698aad016628e2099c5310a3e00ec0e781c714e6126c1ca8177070605cc0bc8133020e) (ReplayFast.packedGroup 6 0x48c6cc8dcf0062022c3c387ff041e38b403f8e790bb220ba107c0091b9e366401d8ea91e0e184c091805b0062022c3c39207017a16f402c801f0042021c29883830a4e147c09b92bb010a3c3c2f39233041e09c415191dd097217c634f84c28973184c29885270d06193426184d90dd229da151c6130e921a74341420f80b600c404587870f2e4dda05ec0590076016c091948101161e243c391b9240e02f41078e531b324a8c895420f824600ec02d9481269e022a05eced910121cec7274059824600ec0438009072a0e2c041807d052602f491b822f00b2097450f820f143a0a8c51840598076020c05e805b095a016473c8e4320de361202cc03b00b601647838e5b20de368202cd4810076016c0918058817b00ec03e808300b600440918087001212e411980bd095a10d42f88dd71b9e36ec9d88dc28be31dcc3c392850ffe20dc2bb884d26fe3c1a2bbce791d024d0c7364435889217c205ec0870076020c25c8233024601f4040808300b602f46cc8e2d1b9e39e46f38576817b004402d8083010201f415985310a4e02f426342b39b9638a46ca8e750ee600c404f8a28817b007c00486130b7a00842f2859900fa0204041805b0d3202f46dd8db31aee173c018808b0f0e4a143ff8837061617cc6ef859f0d7a376a05ec08300b600443b987890f0e46143c987ff268a3614018809f253239b400485bd002205cc0ba82b3017a11cc21d84348ee7022c982862c8be3122c21a44b98076048c21d8a2688af136426140fb809e03ea218c5b10f8104f604084fe81f716f413081e881ef123c921409b808a004401d400d8a62149c0388430801304f407d8ef5001235842288edd08b63c0c2e6817702ea0034401920704261c247188f1d0e2a01cc2f88ea0801b115c760809b1cae16bc84340098ee604f4043800908ae118c76e80631d82026c72b8043001a41540458a391cfa1e24124807f230a2a4401d400d801a374c03c84b8801b03dc6ce92bf001912e604d813d01f63bd41ca838302e6099c01d84d901a500260b28e0702be38c404092bf0011026e04d8011009e002204dc13d01f63bd404d8f0308b6358425c936d107512e609e809b1e0603ec77a845b0fb1026e04d870f1e31026e25c8d6101363a843bb81671c0d1dde0bb8173273912e60e2817702f212e476e840d005a02043b9c15f1c6112e609e80870bde115c216846288af115c70380550972115e07d8ef5027a115c0b28d6089732f2c703413d8ee62d440418edd080a01fc718807b1ba629146b084b91d82016c07d8ef502ea2ab46ce803101ee4c1404f8a15111e289c3c482010eee04f45304b51948a358425c8ec10ee603ec77a8b5b1ba601f45568d9d00622d425adce7d148a358425c8ec10ee603ec77a8b5b1c62020476e85d9155a367401880f724792d6e06c8e7d148a1dcc09b8b5b010915de0189305013e15dc3c34b5b948a358425c8ec10ee6016c07d8ef5155a367496984ad1e2929160ba877300b6149c296807100ea01dc0398dd31cfa3b7471885010bb2084c5928a77102a036c94b44b98ee6291403a8d61006e01ec6e980fd01063b7402d801101f63bd41ca838302e605e404587890f0e46148dc920723c23c5425c856d0b9a482c78184730d46428472b826724060354a3044b98ee629140418edd00f6374c03a84b91ac129163b98a451ac200dc5ad8b519cfa35845a88edc96b739f45228d610ee60e541c5807d1ba60a4c13b80fd149d2d4602d85d902be38c403c92a11ba5291673e8773072a149c1c5852d00e201dc0398dd30526140413b8c36907705a47504773801220ec78180fb1dea2ab476085a1148a3b742568f150ee600bc5a8920b08e62a725a8c0fb1dea2ab4760918510664d0a3b9c83b1e0603ec77a8a451dba12b478a85c9081a2ab476085a102ee05cc0bc80cd147600b425782491cfa07146e98e5700ce0a04021877295e344f49014aad80a212349214a4581f63bd454e848d1d8211cc41d8f03148a4c2c6b04a458b42173401b8a4524152a761ca838302e605e406780d3009e099a522c063255920ee004883b1ac22914524483b81f63bd400493b51d8205d401b883b153a39f40308aad1dba17648c88af5247a20543e681f504e2036c92d8dd2955b39f407d8ef5072a05dc1c1838b072205e420684af095a177c6e98f15053a0a04482802d009e01349408e571c0e3c6418482d916b52a7641d81c701f63bd4004839502ee0e0c0b98179144e243c016804f04ce2d3c06982af09ba2e4a41dc009153a381c5568e7d043e20ea556c009153a381c5568e5701f63bd40308af110061ffc94d92911e292bc607d8ef5276a3b042d793e6955b089441d4a9d872a05dc1c18173009a2a7413381d502552a760b9817901992a4607d8ef5276a3b0401b817314e74d840694a51a5d64d72524c045012929161ca838302e605e4113803b04ce01140664a3b82ee05e40e38083005928e62d780430f7b1ef49014773a8fe480a07dc77301f636742668395070628de133853102e6147c0bc80d3019a014424c477381f63674266853102ee147c0bc804f146e28e426685310a4e130c0388d610ee639f451c8edd01f63674084931100b6022c01992b11c0d28e60408e3100ee057c6b04773899a14c42938a3900f61dca51cc0fb1b3a05e402784cd0a3e))) (q (ReplayFast.packedGroup 6 0x16400487330826004402d807d01ee17c473a44138e660c2c0018413111f12b473a8061095a12f42f8d3d11b95104e39985a108260c2c2f88002910303dc00445f1954251dc2f8805d27a615de3c392850ffe20dc93b85768be336ec2f8884d80c24272422c0fd1b9520ee8078db68f8303f46d8473380b2000c2068a3b009a1684185937902ca37fc9a184ad1c1517c629885270a3e14b45df91c08617000c02c85f106160044028804d009e1ccc08486990f8212f441c85a126f24d0c9a58e5b1c16172c0b18f271d4a0cc492b827126e6201c40587db0efe0ae40e983f3236920e60ba8e4b1bee168c76285c90be620cc8dc91f502ae51723e0c69900a20424027804d081a002441c8e4b1bee370c2d1805d01161e2494291b9106e074c2f982d90b9617247648ecd0f823b1241cc699021220e420d482fa52620ba41cc175101646143c7883301164d2c02e805f0b9636cc6ef833f24e520be72d8e631cbe1f0630986bd0b7248ca399c10900b20c2c02685f10e66022c03089608e670164185804f00a2005c2f88003250a20dc39987c1250a20dc3c49185081a002473685770d32184c2f2929326963a142e585b91d121af42cc47c1a50a20dc7f047339c96390c2d086990b9e17ca185c5f10006103402c800902ee05e451d873308e6125408487c1105e022c3c48787230a1ffc8fd8e4b1cda0714426802d00fa0c2a417c17702f2016c030802d038a390a3e0c0590be21ccc0848003081a28ec04381cd045e20bc3e0808a905f002424a84730f124a148c2883723f63f8473647c182ee05e402d887900591cce92180588be3000c2068059010e00240178037006a00cc51d87330adf392c6fb85bd01f609840f682f30465000e02c8009000615bc0178037006a00cc3e081090d3217c424a945b1bee16f413081ed289a0bcc76487111d2117c60b981790be11f06004817302f210142f8c0d504c249b4725456f810e00240b981790be21f0406780f7019a20bc1248261101615bc406482f88e647ec20247c18be204243e087890116204602d862c8f830424004853102e6149c28f852d02f246148dc87c1281647ec23980d50492098439d946926f91f0639980088be300240088051009e20442f884730f8246148fd8eb5080a392c084881b8d324b02408c04f0022021c29885270a3e14b412487c123721cec9be946901fa04246db84b110191f063168789101e022c07e8109256e371c2588ed48c5b05e40ba806300c201747388dc7051e03d22f8c17301a515be3bf873a80070164001800902e604242b780630b9a17c477c848f01ee034c017804f0492396c129873a8be3173400481730d1e17c4202924301a600bc028804f0492392c2d1900c8be3173403192a7268515be00481731dc23b5424780f7155a034c017804f1d6a092472780ada68646fc39d400380b205dc0b98175015a071c00194691dc21724347856f268620dc942808b00b6017c712814d065e3a540b192bd1bf515be004817702f23ad42058051005a038402d93568973092406a4405891e125475c4003838e00240bb817302f200040178003006e00d401984050d1e03842b7830b00f600b4205945b1bee0984a2680d51d92123c2cf80071d71038629881730a4e147c296817926fa038475a440582e605e476280e11cb50c2e0b981791b8636dc070c495017b098406a40ad815a173c02c80bd1dc20384107c02f2479038600480f71e5502f62e7806104f21a3c42240ad80b2021c004817302f239c474080630d1e4b0472185bd01f60984027823303da035417a848f1d0a39d42cf800680b300ec091805b00b202f403d8079015a03841078d851ce2386c01885cd01161e1c9038212841f00ec05e807b015a016407080790616254401880331b2235fc1078da11af6517c0ae859f1b124bb46d2430b8076016c091808b0f0e1ffc93b8279007601e444b40e18076016c0918d991cf220e478340ad817a12c401d80bd00f6016409180ad1db2366473c803125bd02b601d805b0022048c05687cb250a022c0188033179635ea056c059017a038405680090c2600ec03c807b00b6007c01081230706147c18585cd247a10cc4a88031102216ec6ca820f103a1a642f182a323ba206c269430b80b202f407080ad001200ec03c807b1ce238941858ee90bc60a8c77640ad807601e403d805b04e202b476c8e711daa17c493b40ad8076016c0918405015a366473c80310bb24b0a056c03b00b6048c0438173097217c493b8d851c3641bc34c80311c8628c44538a07011608cc3c3878b11021f6c6f782b7021e02b22f8c12302e605d43e487db03621a641f982b88973365473a803103ca49da107cd7f1b0a20946d440e1807602f403c801101c200c46bf815d0c5a3622070c1230076016405e807b00121a7477687c125be39e205ec0590076016c0108123001214c429380bd0b7a083c76c8dc71b22027c98287870ffe1e5c9a28e7100fe0384138827b1dc2184c2f392330be2184c29885270a5a4aa426188090972193428484d914ed2026309801f00420e0c28f87d98ee60a8c8ee47738a4e0e2c1c8852d0d921cb43a6420f8076016c0088123041e17343ec807f27b217346bb92151afe1dcc52c47d98076016c3e080311aee4a7c6c247c18b9a048c91e477788e647ea107c03b00b6) (q (ReplayFast.packedGroup 6 0x15e401b808b0f121e1c8c287ff241615dc2b6856f03ea3a322bcce2102ba3a422bbc037241615b42d581f51d090ace2ef85b10d3610ec30141e58c5a15dc1598eb9120200dc0f2457782e605e472d8ec5006a28e404582490f1203548c29360856705cc0bc86910566092406a847308964a6c85787c88897390c736803512aa4d72159c1b71c8628e4736425d815e016400480030a62149c01d81230566112c2bb807d04ba48dc634457780b202bc01d81230566112c02d801f0042002400185b11b2200c404587870ffe3f9c03d8e7125363b84309869b0bb619342cc85f10aed115e22b8a5484bb0164057803b02460acc225805b0042002400185b1072a0e2c51d808100fa468c149895101161e2412e8a6f07220e2c1a081750af239b470d8dbb080611dc04f8893142e4fb453145798baa057471085791b6509760048225279209722eace911b7e15e623b8a208567016c0108ed51476020403e8e290566057474c444ba40a11cc01d8021024601640048003072a0e2c2258579147601f41498a4f111a51da2bcc03b00b6048c05780030012364452a803101161e2c40e85d488974814239803b00b6048c05780030012112c6c8803101161e1c3c587ff103a17542ed845700f601e47388e251dda15e49668ee88bab2a1477040af800602bc01880330baa52046bd936d28c917560048059015e00d401b85d50aea392a2eac00900b210160b9817904c2033205ec035006e05cc0bc845512a2392c24780bc815f016400485d501ee101405745ad843603ea202c5d5085a002400185b10a4e184c34d861b0c9a193c239848f092a092413085ad0dba1ccc3b981091cea2944202477380c628e45ea473382f205d4147807b01e918b608488448b5b018c043880d1c9604242d6461b80b21754004817302f2033c32580cc8c0f176c34d86130b2a165c55885f101ee15da2f8c6130706147c3b9874923b9175603181232441115e01d801f0b62176c01086130b321a6c29883950a4e0e2c22b82930d06130c26c88090c99115e9e485310a4e086c91b8457255d15de29885270aee1a0a2bcc5310a4e0a8c2bbc0f1098515d624a924288ab11546f144b988e612e2129c5df002200ec1ca838b0aee083e25e829280b300240018059041e094c2f08531070605cc293838b02ea130435481b30362137c2b48607043e1002129c0090006083c2f085270a62004401d8577051e01642d884c3091e4b9431682491096013c0268051005e15e43c491b904a637dc72593e51d21094e0048003041e17842938531002200ec2bb828f00b200642d884c3091e4b9431682490cb2013c028802f04a603f441d425384a628e472742538012022c91e87890ada17548c291b9240620bc725420f84a60164008803b009e01440178009000605cc7368e431ce2018c10785751cea04240458a390f1209248c28a72841f0044738802f1d02083c2e8918d1b75094e02c8011000600240f7806104a615d410794770af21e1c3ff929b03ea17647704579802200ec026802f011605943e045758d52004401d86130bb651b4340857684a7004401d805100b2002400185b1010e094c22f857484a707bc0178011041e094c6e38f971bad094e03080fd01161e1c3ff920725364644770420f872a0e2c14a861a80b3004401d80030012094c1078061009e0134028802f001201640b28deb1bfe04240458a390f121e1c12491850ffe4d7494d8473255e382a2bbc017003216c41c1851f0c261a6c2cc86830fb21934064864e84a70594129456f8d4e4792227c21f1455094e00180110076094c004804d0bbe05a46f9821f0862384a209c12502f9094e008803b009a2582107c5df0b621aa40fcc44f0c0501660b28df680070e541c5817902ea000c1298e790af23b6402c8011041e042407e8ef11b9e12c40fc420f8bb2083a02cc00304a639e4030805908263af401b8087001215bc2bb808b1ca61e242de80fb04c207b48c2823305ea4a4c78545798006094c73c806100b2104c75e8037001205cc0bc8579002201f42b785771b9e022c72987890f0e09848c287ff01aa4b1c239938c8af31034001805902ee05e42bc8e530af70714027802c8af3016412980031cf201842098ebd006e17c40458789230a3e52129c00300b205d4129840d1476013470185f102c615e474e805f0af517c608480fd149a3bc22bcc00300b2104c75e8253081a28ec0278e530b5e00dc9f1425388263af401b800902e605e476c806304a6394c130804f01aa15bc23985ac84a7018c2098ebd006e00240b985af0af2042407e8ef11b9e123c25880d31e0e09242e88253240515e62d78063006e002404587890f0e46148dc92072526074c78582d10b721b6435e92bb1e1d15de2098ebd0b5e00dc004817302f215bc0458a390f1209248c28fef01a915be08480f71de1104e004830b8b7601442bc400380b2021c004817302f2000c206830b082600bc01b8035006628ec202856f01aa1ccc130880c88270c2c0018059082615dc447840d085a28ec0288e391d7115de02c8003082610342bb8a3b00a201340278ec50d1e20e22bbc05900060c2c20985f1001205dc0bc857723961ccc0028ef91cea168c42645779cda2a840308dc301fa15dc04547338b7609ba2bbd4770aed17c600484050022490a209c30b0006) (ReplayFast.packedGroup 6 0xf6c3a14881876214ec3ba885903024a1c841487b83f6498a425c46909b6131a424c53d09d215aa214c4230a8a10a222ac53908a921161f580f3034d20ee992849a907301c414b48119022166438f82c7229520be162861a902307fc3369170901b1d6c8a0480982924a223ecc53d09b615aa3e0c4e30f2f131c28d856a8ee70f947b647338abe0fbc3a646b98cde035a316c38f06fe0754133461b852a0a64050927e8c0f0eec86383028be314ec0c145ad8d9a0b722d5c46909b6127a2bdc13b032515e60c185758f5a218c394456f89c615aa298c4e3063d113e22784c6897301549f7448f8c964572242c64308af13749b244558166060a227d25b00fa1302202c301024e49021c5c1d504690c7e18f838b14d20aa465c438b854e0a9453d431f987645dc613431d87de4e1215bc04f04c207b2159c485092214ca129c5b9251d07e62e680372075079618f8377063904d60898f9a81ef018493b40e188a2292206ec0550855026e0bb81790af501662dc9294800f01bc003400d8d7207d2004c4d90db9000e0048531072a05dc293838b02f2000c00680591a7e026c06e80e11aaa103407b8d49052609dc09a81e5129e00b415984c683cb000c00680e11aaa0374004838b00b20e5407b82931a7e352413b809b026a10340bb817912ae10ec01641358a62149c12984c681ef000c006809b1ab2037409a800901c2355497b8d51081a016469f8101147616b40268d451a823fb42278d4c81c3026c02c884881bb0034001809b1ab2016469f81350012357434c80dd1aaa119403485cd229a10cc7f48d5081bb000c006809b1ab2357434c80591a7e040409a800902e605e420680dd1476352413b84a3268a35443e484950fb6035412482b681bb35646ae8699026a0044028804d1aa2119c6a084a30b563524670937b0b9617246b68d650ce60cc492b40bd8086403a02cc003001a016403e8d5500f2350c03d8d490bb2016c0048f97086620946b288151ada1f342f1917904e20a8c6b840598006003409a817524b609c402c8d4915420a446aa405981361ccc02c409b8006003409a800902e6123c07b8aad01a600bc02781e51aa1016600680031aca04d400485310a4e13042068a3b005e0144026804f1aa235046a285af201e4b140fc8249230a35a441993431aba15bc6b8400d813600240bb817302f2016401d80f7248603342028473092a092400681c7005a103425c85790442037443d400d813605e40b9805900760334124800924861254239840502ea003492d8aa104e211542258456801b016401d809b00121014921849502f205cc066824908e603dc1ca817707160a4c06e800d1b5a220c442802c801b0034004809b00b200ec07b8405248611cc24a817902e6033412480dd017a05dc2ba844b081a114c75e8eb9005a1a6445440dd81c2112c06e4059801a026c00485270a5a01dc03a808d00e201cc2808a2d024601649218405092a15d406f400d801a00ec09180770a4e14b4039850114ed15d60bc8173019a09249218473089615d2006c09b001a024a25cd243001205e40b980cd049211cc20280bd0972394c75e844b8b5e112a006c09b001203dc00645d58b5e010c0fc45ab9a9a04d41c18391009a013c6a083011a8a08d499545798a62149c39984c08aef01c426145759d6a39b480a8dc2897305cc0bc80cf08e60334124853102ee149c28f852d02ea12e401685750b42112c9be80050b9a42d434c88311156037492d92b528c613022bac5310a4e05d475a8eb91c96173434c85a30be622ac41880e1256a496c736828f098112e60ba81c71fce496c13884550b46112c22bceb5052239b222ac5310a4e147c296937d0522390a225c043117d0976037914e83f34a4c16c8fa083cb09248078d4481c33ae40808dc281bb00140808db6817b05cc0bc80cd015f190c067405981ee048a001c009000616c407086a900b2177c0fc40598012000c02c80e1017a02bc440803b0246016c04587870ffe037403d8e71253612c477040dd8a4e02bc28f85310a5a0024001805901c2115475a88811b2202f4091803b00b6022c3c491b91e3e4df43c387970ffe100c1ca838b1b8e115c04f8ee105324a6c13d8e7101ba086c03f8903210a3892070c5310a4e079426081e5015e0024001825d01c216b472785e1038e01642d886130d36112c75a840b092a1664303864c88973b5408488110895038605781e51daa042412e80590012000c0b981791ce2018425c81cd01f60984070822501aa00dc74a847316dd12e60f280af1ce2018476a810904ba01640048e4f089615d475a444b806a022c3c4918502e605e451c84b926b9079602c840d147615dc550840d00b228ec0f2806100ba36ea0f2c38b081a016451d8395052618b40bc81770aee00b40e28ab104ba000c00492f703ca1a6c2258dc31cda392c13b8035129e022c21b87871da21ffc91192c70bae3b32225c1c50006002497b840d00b228ec01b808b0f121e1c8c287ff089615e4239935d241636b4890457980b2103451d800300124bdc0e2844b006e022c3c387ff0bbe16c40b9817901aa09243018a39086e36b40fa81f10bae0c3437e8e62889705cc0bc8e43089612e451c457784ba000c00492f7081a016451d817302f2016c040807d0c5a0acca3b81e501f6098411280d508e6)))) (q (q (ReplayFast.packedGroup 6 0x652744c8851f820652742c55d0ce63a06079943a9cfb072c4284e798ce2035a73acbb317a62e72738d415235226ca736c47b2199398e0558578959b1a045664e5f870e0c0272dc6432519395e39082410735394e2aa943a9c9f4f845834d998a963662725c071012937fe6ff8c569bb7032c6ed4e47858e0c02721c55b0e9d38e65e18bcb157937ee0778dfa9c6b01c41154e31846e099a716c2bd067909fe1bc827f063138a642c87289c4b03c49a44e2182ee0b148a54e0b8a760ec46db818081cf03b40734df7825250fa3f5c7eb10c536de8b690829b5b2b2422a8c989a6f2af422a8c408bf706e47058d1b18f60b9469b8dad037636c41f7855f0cde35642708c1902ea37dc6db871d077a0e6c8b182410cde13842fd86bd14c236022fdd3f50bf616626fbc3bd07de05d438e91630abe19bc6ac8df71b6f17d46db4df7858e0e3c2708c190dfa4fd421b8267225a078c2cc4ab18da60c0a12bc3bb04ae2ac26dbc3ef0abe37dc6c04dad8cde06e40ba855f1ab2138460c8db709c20fa4161871d0776458c1cd8dad048217ec2444e1b8da60c1270bc127025200b2705cd371a360fb43388e0a89ef05cc2ad84690a8a13dc2604e0b8372465c6d845fb8bf61ac2703c3bb071e0ba41324e0387760c0c18281e30312454c2cc4dff81b62d126fdc0e90059214e10a885300f60c726fbc1d5045a08d404688529a6f34dc6f74df3a132214c03f81a69bdf0ac41528c569a6f34dc68d4deb871e0e041ca8a569bcf0e3c1c0830281cf039c0164d379a6e35826f1c40f28f9377e16386c89abb0c0c182805303d127964f289e70b3135163138bf49a6f1a040dc8acd87da465a52ac46f0c392146162802c8c630eec8a59163058e1662172cc7b1a3635746a28ddf05ca2f741508c2c85cb19c45ee899f134234dc30f88510c6218ec27391930d4e15d456682e5037120e603a883885cb187c001855f1ab212241728dd306e115d61d7853b0aea2f2a172c3ed0e3a0ef42a282e490a32f741d78cbd09c214344308781112e2b341de81b90ce2356407993a9108a131414b8081213e29549838851042e0c2269bc4e11a6e2e126efcd1b18f635746a28db09bb715140c74d498d960c22244c6f11a910b96172818f0912125427b845c85cb0ef48b182e50252049c1cd8dd7848600b26e9c1fd01da0a5a6e7c5290981372e14a8da9053136fe1de8173058636fa6e3c3ef037113de38e91e70a6617a436184f70df9370e121829c9b7f0fb438e86f10dd6295a6ddc05108cd295e8b18a57073536de15282ab178536ce09b81ef03c936c61558bfa9b5301ec9794d9185562d5a6a2cd451b2236a40dc4dad8cde156c1f493f70ea136a66d886a70cde13842ad899f13420eec1f787511b524fdc1b881d5037636b418e84c5086e10ec84f8a55239e0c226d6c0e901de495c6d64da98ab619bc1f787510e3a36a46d24db18cde138435a8601170936466a2899f1342138433786b10bf618042fa81b90ab61c740ba83ef1b2136860ea822e9a8b35140dc866f09c2156c60c83bb0e3a0fbc35c87510d4e36c47c884c506664c1c21b843b213e07546d04db18776187c001916301d203bc0798d8106ca075492b81bb1b5b08bc047802d058a049c96d83089b530eec30f800322c618f43198d7722e203b497088110376062c8a94da587da46526d0d1eb02a53676163839a9b33036c0cb4d8995b2115467b4b5196a20c226a2c66f1b1235142fd86010bea1ab42ad8c190372156c1dd871d02ea0fbc8b18d9185c61d4412085990dd60dc260cc40f18310b8e1dd82e29b1313843594d85907a47b26c0c2a516cd35766ae877119a2464c1548c2c9aff157c0dc4d5d9aba358430f8d69874a0d3438e82a50562353462b836507da32b46bb83c901560fd43fd877510b217c439485371ad135ee30f87290a6e33da6bbc23d0776000c8a882649adb032c0dd4d699a0e032c5744d5d9aba35826b2c0a5048d358615882ab18150b8e13382e3073535761dd82a50562353462b81d5150935662af83ef0ea135560c283089aa319f42cc4d4d85622eca6a4c6eb0b31351627086b09a8709042354d4189b2127269fc3c90f9d34ee3c183f49a6f19c4634c6010d61310e1e68196986f13649b24c278782032c1354c2581b615ea5fbc3c1019645825f3c3e707352f561b083f497a71894a064bcb8a7650e25dfc41d0b892dbe1588d3096b7200429d916d28712d461c7826c956306141804aad8cca19ac2cc4aa18aaa131a548c3bb03c62a1611e82668cdb10dc28246678cce19b42cc4a77809a42aa3e0c54f0f81248e2e7892294e70e9c9fe4a6f8b9a42d2214c5bf085129a61ec93f0907711a441d423b854a08ea531c3a9221529861dd92fc94b301049624a55822e46da528c067258d29361d68896910b152c442484b8a9e212a3ecc54f0fb117c61d885f08b5714f42d540e180ee0382524c04326b90a8e2f182a2948b01bc8bc4a3b80824a4a516c07321c128a62db8f9e94431c2488048458aba211215bc5bd056d04d6176813481bb16fc06e4a17881a28ea503c057201525861dc940e92af151ca1a457f844e15fa4aac4592755254604192489207015c8de490187c645049ac874c917f0fb433e88a783fe45c244bc53928ad224e29c83f50f4a515a447c56909d9223613d9414910b) (q (ReplayFast.packedGroup 6 0x3c6411e88cf1e15398e833871f0e421662467c68120c617ac6e5467d830a0992243cfef24650c761dd805908023c640e3823d1a3205d40d4831d03aa398c13388cf1fc2466c3b3431d877601642008f191fee05d411e871d0cfa20a42438da900fe0c7278ccf1920de0da41b1805922e21a04785cf0b176d41be1dd8059080241bc8b8509f8022006c1dd81e304ce099432480cea0df1a043398766a0ab0f6c82a506985860d0278cc059047a41a2785cafb1cb707445be40598bf6330402c874b86d22e8a2bcc3b10a7615e2375c6eb02be056c7a946eba01205947ac449784ce396c13244059b6e17c20cfc8630e5502be057826480b317ec1dd80591342267c0cf8b8503aa125c1618201060206ec0948404892f01640dc85fb00b2067c5c281d5092e1baa0cfc059033e075411581b9092f3c642fd899f134206ec785840583aa0eec202419f8bf62e1402cc3bb092e067c0ea913d00b20b0c1008301036641bc0c2812722b2273c920405983aa0eec200862122ba08d42f091a100f606cc0b9805914c20c0484f8e57030a09a4353864d26e21d9c2ad84d90e9501660ea915d046a06cc1c7862d22b21a9c065818500b20c1a8aec1d5038e0eec03a8f192342162c0d984059fd245641c78404a27b34640cf8e63210b06a456c46eb846a178484291a0833f067c24b8b67077606cc2009179058644f403f86eb068944f60d983bb080245e4161906f042217ac1a282110bce162c41a81c7227a2eac2aa81432592132a89ecafb0422179c0d98173106a423c42a90bb0736155405386ab0e3a2ecc8668bb6a1531ab435084c4a13f0eec89e508580f642120cfc497213e0b0c85484970776427c1618175106a01fc0cd819f027e08442c4858b0afa179c701839b248207845584f5d88d2132a701c52f09951bc61548bb2892f0eec2008d190de20754115822d1c0606cc73184971579398e0ea83bb0762398c53083010d96047c841916d2291398e29d83b1071e18b48ac861f1cc5380e78c81d507763d7453083010b660614093915904d21b4c0e4823f0d4e16242ca8e029ebb3c640e5838f058a18b48ac85b10d4e032c05f864d0b22161c701c02d011a180a48ac0730299125e37881d504563c6411683bb080206a448a849714c20c0495c85b30126114c30086d30d7a14141548d22892f05d40e5838f07260b1431691590d4e1d9c2af831d00e20284922802d092e454a48ac1d504563c6411683bb00e6066c0cf809308b6114c2ff8601122a47c418049158c5a1d2e26186dd26a51bc67ae82c306860eec200918d03661bae1dd82c302e6395c36f8917122a3a7457d88c3176e1c7424486f10dd61d2c76e81e322ba380a8c6c2c3068205245d5515d8b7209a27aec3bb080234648ae8f5d22f346345b350bba3e6496c1354f5d989206a41dd840105522ecc5be8aa70eb60f445db83590dca45e47ae8109217613845c85179876205bc38b827304f21d044348881057a1dea8aed17922ba01cc0388b7d1d3a2bec09d83591fad46361548b7d17663a7457d875b176e462e37288c2a30710dc8c0c555098145e68ae8f0b80e63c2a8aec3bb26424c4c04881e1060245461c782649e3307541dd8047008a3c626e7c5551b9d453e2ac86faa27b078c2d98302a2570e6c29780a8a24301c48908090a253177437c5121802603d2880d1011845442e2a583db209a065418887b710da2212880ccad163a32c4866c3d71ed9431e2c08604a15f0ba41cd50ab8fca1e8a854c3450bd6084403d8f90a13f0834a0d908580fe3e4283ec19b015141be1dd81e102520c027f4c0c51fd141a60798292a0cf20a471081790006048c016861f01922a72832c07923e5415611e829322e2036432c8f23136540ee7b68d2ea01f01cc9ad500b80ea4bca7fbc23d1db21d9a7f7c71f0c613fa61dd8185017e21441804fe586023f948ac4fe1952218cc4084fcba3e221127e0c6590fd221ac3a04fa1846a08b403a92569f3f03cc92a4f9b9a5e3e561548c589f13011c1834f6d8cb63664791d133282935ee36f8d698cb21d022fdc3f31e4617ec1588d2e97ab513c42245fb8bf60f3c78a83a503763db45ea81d5047a0eec6bd45fb9e2a08f479183bb0bf63db40ea82670c3e0ac46b48d308bf70b442fd8f15047a3c8c0dd817307763db40ea826722b2032c06291ff0b62193439085910b26184c417914b07da2dba7b6cf231a993cae93993b29e4f08f476c4a918c7a2a42791cf15047a3b640dc4d7b84ca099c0658d7a9db30fac76c4f1f818a099278ec13b06352f56431878317a93c668ac838f06013c561528c489e1701c47c84f078dbe04dc1a54f038a9647b277cc0cb0a8a4d9277ad2d50a013bc61e4835507e9352608f8d4890a7157c1f788529ddb1bcc3a84ee58a261d0a770cb071b322f0a76ec17304ae0e6a76cc67323313b56372940684ff09fc3a04ed183fe0a52766c64304d13b2621c845e9d8b1cf4a228ec1848a29526e7cdcf0a01187623786750c393af621b845e9d73454c8ee4eb5a0c6372c2f582949d63076c1804df383b60c1a33ec3ed0cfa0a542f58d5890a7214c6f98d589d531cb41834e438cde390a752c63f22b93a861d184549d3b2d9c06d8afa90df34ec4374e99886e1312727ce4f17b120be1c3838f105d3a5633884dd09ed3a464428e8da266) (ReplayFast.packedGroup 6 0x34c1d9915d07be1004723926524d603349519451004e05e4121944b1b3a1d9c350869d0cce07745df91fe9b3b1c7c6ce5265809a013c1834e4781560ecc8ae80590d964a9420282af255a3ac495c8e469d630e3c12180cd009a3ac2723c0d307660f7c2009265046a08ac35385f70bfa1a840e3829908d649ac00c804d1c8e1662932c3df0766071417585c103b649ac0668299004e05e49328666a5730f7c022926b019a19cca2552b3a55e36dc65786e51a654abe56486e515d94ab66978db715d110166068405156d4a9602c8b57252b4a545da518b981e462c5ec4bb396ae0abc5d952a1a5420a62951d26b019a006c121944b25430a4c2f392f2a53f2b5c55b80b317e9449e052912695af02c456b4df78a8a0ef46fb5297a6424c4c0c74e4f9c9e2f0a94acdb7154d4a4635e860d0da54a1e2788532a4ff0ef40948eb0a4ef131c262846f25e93fe66bf8ff8a4eb215c3934e898a960f6c744526da4363032932c71f07353a263d791311d1147e68fc86d69c9f35fc727526185421b5a924c3010b820c1291cc6df0a1148de1f383428ccb02040a942ff88d21374263866505fd2f9e1618be6a443513c0d3521b8542316290ac5370c4a1caa1bdc7b706f548166cc8c25196147e66bf82a11c9d47d66858c9903a22cc28f7c4dd0d6d47ae08a812ca3cf150c31f873ca3cb008c09651cfa26222128e0c5bd22e546fe1f981baa37b01e40a651b7854230328aed15d189109fe1e891310fca09fc19e51b58dbe1d028d4c0710121468e028926aa33706cc1f08400a3331c6438b8d32a31f4514841515d8542442a89ec5590292069a88ec5e90df1442e02c8bfaa1fb0f441ec8cb0a0df0a8462450478bd61be281dc7b110b21c927fccd3320762d1a7b6c2a90542302a6dbcdb717953c561f1875b08013b86699918b168d393e6078ee12266393a0cfc7ad033d38e662c8abd1b6e38e26bfc3d707b22d22174c3e305d122fe60680b115d518c658380b115350bfe26e84c70cd61664a2a85bf09310ba63ad8e4284af2d9c1508b5680b30eec02c871b04ae0ba47b681730a8e0bfc4ab873d0c8e190431a8f150ede0fb445f8d7f0c613fa66f78c2c9fcb504ca2742ff9eda05cc17481d504ae01641dd8f15150a1cb417f936f20dd0bfe02c83bb05d2075478a8a850e5a192c31a8641047a099438d8f6d02e620a436886cf04ae3f940dc83eb22c60bfc15889e69fcb26844cf8cbd19a232442cc84cf117e07fc66a822d0dca17e42ee84ed223935fe6bf9152985b30b41548cd09e2b3c5412b8cc09edb095c0dd4edd8f4a0fd26a6d25b002249124f2cd4d17090ba6174825700b21c6c4f2842710520dc233ec07100ea0a4a174c9e504ae016438d83bb0cfa109c0dd81b92296458c2a382e905da0bac0c782ff0aba454a17fc71b0a8e0bfc31a823d208e38840738fe9288a082c149467d93ca095c9b742ff87760bfc76e8607871e0bac13342ff877609a417f818e85d3151c38d83bb0e7a3db41c782e90cfa0c1a174c3bb05d2181a7b6c3bb073609641814d818e361ccc06b855f0bc63ae24f2c25712bb36045c2460784c2063a12bc05907762e8c1b481d504ae0f7c11e840126aa456413382c70c8e192c3968307251a1e3414c8293004e4a3a12bc3bb00b22e8c1b481d5218e1c6c7f284010eae095c1618a6106024d5436786d10e5e1cb41ca81c9048209a495f9069068a080c2cc89e50dee25744f7915307b215647b688f084af01641dd8ba306d23f94200875703aa431c38d842722c6095c32386350c961cb45308de7060e0b1c8ac804d251a1e3400d80270b32442c7f092570bc2463489e8c571a620d6437290fd04f63fe212bc0590e360eec5d18fe506d2109c8b184010eae0754863862d04ce181c13483011cae1b3c3688257009a04b4015801d0b32442c7f092570bc245748c6cc2322f30aa4656515d9a2e44f689e82a918b544f61ac86e521de1a3c87e510b845a08ac2fc80929fcb07541b483bb070e0e241f08fe4a18f1d8432085118a22100284fc3d11da941be38d83bb0a8e255c9ff82f705ce4cec0c75067826e2112823c3bb03c23c7a7fbc019005604b2378c6f116cd3fbe990804725713f862f38682890f121c62d4f9f87761b4432387369e33152c1ed82c3068641a4748c6df026e3a42106c5dd218e1be20bfc0b302fd016602c820d07be4dba74ec3b108a9371e32c9414841b016410683e31b8d3a361d891488bf710e4262420d8bf6330402c83f704191b5e62d8c23090f0744587420d80b20f841c483870776121c02c83dd0dae506c106807f07ba0f845be83f91d3a2bec09d8fd88daf01641f08389070e0eec243805907ba1b5c5be4e638c86295626e86b2922f4fd452a85988daf01641f083f907ba3a7457d8bb7118604ec36b885b1fe20c447fd46d7a216411a243c1d51fc9016602c85fb19810c761ed854b1d1a505202cc059063a121c36b836906c6233e8c98f0a8daf0ffc18e44878352016478c831d06d20d8c24385e71f3d121e0ba823d0dae36a49798dcb034e008484f84870a4a184c171431d9e32071c02c823d0776100418e88cf03aa07ec8ac81fd04ce06cc7f480cb0b0616444c388f10c9a1d6c0e889ee919f0c741dd805908023c640e381b302e6233c103820910521c743b38a91122e398a467c059063a))) (q (q (ReplayFast.packedGroup 6 0x1a0483184c71eba13647cc47eb848603049c14671886e0bb62aa8ef485cb016417682e506c60d945c242e580b2233c49e82ed119e0b44338876b0e7e0b943f58cb68ce3233c0dc867122ba01644f780fd021233441558bdd17d1334608480fd13de32dc5eec0f309c23ffa3f5c0591b6119c64678059127a233c0dc82ed19a21dac3b8873f03760d3416882e522ba19c46ac86df00b23a544228d55026e07bc3f582ab17d11fae5ee8c91197a07943f5850c9aab03cc6df4cd185da233c1b881b90376457402c89ef077a03cc7428ed90ce60a5c1c78245043a087c10b8f490d5e03e432a8f3f0b7235525c2cd911709233e17683ff19a206a44674e678cb2036414b4e35995a34c40e88b449b7f19cc14b4d5da8320a5a467c369119e4572668c2ed06d206cc5da915d00b22ecc8858aa71d0a2e74315857498d300b40738243225505160a293f893df35845ee82af19a126862dc864e8dfb17ac37e493d981a0aac66942ed85da01645fd82ab198123c6437874484173ac4094820a880b2684155893c8417049c073944b052e082c01642ed880a0ef40b9915d00b20f7c20082ed058623c44f489eb18d21d9c38e839b048636fc4f78d5d1c2e0c126dfc749254535764f58d5c98d323c4202915d07be0ef420082ed03522d1c1f988231a663c640fd8bb4945b090ca0948f1a2ba10141de83df02e60bb4161840100b236fc18283030252049c0e288f10ece1c741cd8243145a00b4103940313dd28b649e82af13cd23c61de82c3060607141828127025245741ef84010352016478a88f118d21a845d181fb10f607741a182330cce1bb45164c6985860c0c0e28c689b7f0bb4161915d07be10141de840102e636fc952915d080a05cc1de83df05da36fc71a84010d421b4c8ae85c1174607ec1164e3585861af49518d9c9b7f0bb48ae83df080a0ef420080591c6a399c3b38d5d9d620b0c1de90631b7e49240948d5c9c6b45741ef8eb11cce38d2758c1c9038e0a52733c5950b061b4a71ac405077a3c548ae82ed07be06a4365910b075e0b0c1de915d00b23574094927f0602013c0c785350e4e215c5db8e8915f5357616183bd18d2049c92481e90da607ec35e834293df081c9fc8079052d23c6161858311e227bc7d18d5c98d338948a742eda2ba0f7c20283bd080206a402c82ed181a32bc5a38c691be70abc6974c6987a60fcc4118d330a961b9478191330e850bb61768eb0930f01645d942eda2ba1014176867303520ef478a898722ba0f7c63481cb058e37cc7854c6983520ef478a898722ba0f7c0b992ad060a0c0c0948127038a3c2c0ee92c9048600b40fe8e25052d0bb68ae867305d91f4ea0a83db0a96446a176c40503520ef478a898700b24b1c8ae83df0fa6072c1c782c7058a0bb41758299052a4b2c03d919f1e1631a471a927d0b723eb47c281591f1938d630d8045046a17f43694c69871e0a6414a807b058a072c4c3861f0c5647d42a28df708d620bc96647d3880a06a41de8f15130e0164963915d07be31a493f87d3024e06240c28e671c6a4b4496992db8b2e161436952d3877a05cc956802d04860e6c96485b91b3e093472c52d18c3e18ac22b91f4a59b00b4121846d259216fc2504e3583fa38d414b4c6983520ef478a8f0a83d30c0492481e8930f23c44f781d1130d1f4e20283bd03523c5402c92c725960c040e681c5249245741ef8173255a1b2c1d792c918d208dc39287d304a94b2e05580b5031e15148fa4c69a2ba10141ef83bd02e64ab49248301038a4b24121927f00b206a478a92c70c3e18ac8fa8545031e0ef40c580d109ba31a4a2052c9877a05cc6ce829503fe1662963cb07257b2f640e88c0ea5773894149941327f54ae62de864e9be74ae41c782c5053238940948df2a5730ef40b9927f255a0c14181812703ba38942cc92b383fe0a5a956c72125a14a963b3871d0e920e6c951c2870685498e1429262a52b19e433f8598a443161c32751ffa08e0a5a8c5c3050606014c7e54fbb81e62114770d2a100fe0a4a202c1bb080a442c1d9915d07be100416181b31dc20c1418180531f762e8a8a7c2972896081c0164fbba3e221ea770c6cb252a07ec43d8ee1068605249a34fa383f63c627bcc14918053b8643d819b286d10162028eb1a21618c61578d16880b0ecc8ae83df08021d6c88586310ce610125dfc6fb249a15642ca82c71b3a0c14181824300a6165c14492208c63457402c80f9253e02c49578e850c61101620283b322ba0f7c200875b177e048c02c81b301e60f7c1d9945105320a5ca25838f072e379c18280531d62374c0ff81dd1dc216544f789870df20d643728fb09dc300b452b8111022a069c8a786c89d632edc5be8d5d0dca0d642c0857d0df23ec2202c3b322ba0f7c200875b177e048c365840525663ac4352869d24be022412782511f4636ac7dd82eb02020e6c1448f789d63457402c81b31d623a1494f4eb1a2ba06cc5df80f3076645741ef84010d961d6c20292952566514414c8297048a07fc75885810b72077437c8089049e3e8a758ceb113d632bc2cc83590d7a3ec2758c6cb1b6e2b6254dcee1195d18c657688c3153510168ae8059080a03e494f918b1d0a18c25dfc3b322ba0f7c02c80ab177e3c545d98eb123fe1b2c932926b0d020a628ffc4051c8f0abc9564bbf80b2) (ReplayFast.packedGroup 6 0x68c3988ea5069a034c44b83b90e620f7c38d817522c602c41d684130f4e1f845c88daf06ee0d342ae88451db203cc3398d55071e378c0ff821f0d5e1ad4a2384e123161b2c7ae518b8e72146428d86c91f32132a5c8c8451aaa0cbc5c84daf816236bc1dc83ad0162104c3d1915d0e6205bc76c86731aaa08dc10f833d0d6a0afc2708c94912f2dd463c8c8b22ba225c63287a30dca1f946d9c8451b6635528b5c7e5067a0c5c11b81ef052545968bd817c9ddb0fa4776515d87ba453e1b38400a26b177c2cc506fa0de06ca899c04f045544ae2a1863f08ad449e3a986b8a0df06ec1d791270eae1ae47b6d06f1ed9417e092835f20bd449e1d783b907c201648378ab716ae2f445e18c0f02de0ea438c83d91eda1d84752840117ea0d341b3845517b21e8c15f86e50fca487c19e511b8d8a45a27b6cf6d1785442e35e94430df13b564358ed4a1fb43f461190b187aa316a3d5c16f195a049415f87ab02f942261578c86a0bf04bc7c04fcb83f645927d1c681052939e61f281fb06ce39e43db886d110a505436f8659285539e61b383db0a9626cc0ca80d9026e37ce6f987729c8f0f4c3f287af062e064c0f780d9052537ce1c7887a917f19cca1b43af875e06ca411c35106b632421d7c3af03750a261449126875f2e8c02c83f307c20ebc45f8aeb191205bc1d48e47195e0afc1a98df31cf2208c69987190dca0f54092817d0f4644c43f2827f067a1d0418c8c59046e19648584e7980b232241a982bf075205bc606812502fa1e8c3d387e105b646dc62c8e791c7334cc38c83d51c71391e6f991b71c8e31626f9cdf318193a061ea82db1c73092c19e43af97460ebc5fd8e390a920a8455e8e4783f6355271ccbfb00b23e8c63d429b80920a6a447c1fb001650c40cd8772875f2fec1d780591f9638e41d7c3af17f51e163f2833d046e21140798137052607bc18b4549855e2ba21d7c059075e2b0c6328bcb111e1e8c3d6913110c615243c28c8a8a931b941ea90970e8214342a486591d0231e21d7c6cd075e464c3ad8e46875f0d7c1d74fcb854230727ddc75b0d7138e61508e388f0b1d6c73c43af80b20ebc561888f0aea18ac7428c78875f0ebc7d192af15da2b2415f83d50d9a21ac84b850b108a1e143fb4fa39d8a2f2a7c6ccb1057e1b347aec12505bd3c6610382929e2b3b6464341eb847a4584133804f0b6e07aa6d2c6811b493c2e8ad8c8a977f08f45df88690f62374a77ac1cd05b93b163d6886322b538e63668e389d2b14ec33b915a94ab19cc52a4e718a76298a6a8ca630f461e9c3d6833d0fc2218c11b8d509baf0f241fa4bbf876214ec3ba8859177d374e1ed8e7090d70afc434886b0fbe36fe3f482df02b60c6a6d8c7a70f5a1f844318d5185b61ca40e6861f04cd31a674e916d17a52f7642b87f6977f17c48b58728930f0fac7dd488f80b22b0c5e88b5b190d218602b905e8e9716cc36a473187be1002397c53b0cef21843c08a628c73005400e809089db016464590cd190d067e29d83b1033e17c2172c26b04ce0b1602790888417009400b80ce83d3013c026830083471d4c73c41458dca349a09fcf031a61049e8e787f880b3016409f812713dd04a633b8d50824f2e8c10581e902e60b941df871b22ba04fc0dc83eb22c6151c02c84ed23ce1cf431c862f0d3a374c0d182c5031e04a40938c690b2a0512162c173030a1cba0d1c3eb02e60e3c1628299259200640d1472f87360c2412181db01a113b609f82e522ba2e8c0f481730e3606e42a386cf0da20512105c05922ba0b9409f81e903722e8c1058173077e1c6c1f5916312ae4ffc2a386cf0da203cc422855d22a64a546eb86510c2a131c8e88405899610dc276420b92ae1b4436783bf27fe3a942028173077e1c6c1f591630a8e511c33381ff0bee082c14b818f250649640ed822e828b15748a981448c8b185426541e9827e06ea0a2c3eb1db235540ff8dea827f01643a5813f06d22eca09fd15d05ca370c8ae83df05ca1d2c02c8645027e06a44c381fb028a0abc8854145968a3c64698413f858606cc0a283bf07be109c956871b22c61cbc39881e910f607ec0cd8149027e2f741a14731877e0064a22830500a60c0a397c2c3041241a41a1819b0bc60a5a0f4c3bf05863f2c0f4464580b219140d492c70e9618c2322c9871d2a0b94213874b22ba0f7c02c81b30e5e36c41c782c7058a223c39886448347068c8a980e68c8b0efc38d916301e61574149829922a64a3c32281dd0b62034c1838235008e4aea447c1b3084e0efc39e85190a86034c94f8dbf01e6211414982991ee607f45df810102a63eac937888e9b7f3b141578ef49b631cbc172915d077e462a397c2e522ba0f7c396872f1b620e3c1df871b22c615748a98dbe9b630b9439786d10d9e0efc38d8db122b93bd61ac8bd89d8b0d646564db1a2c603cc2ae91531b62295a4c3c74b130d3a568ae83df05ca0efc2004dd7908a157423484cb0a6613e48e84dc38eae464a6dfc3bf0e7a1b443679295052a07fc7624db1a52a4aca6c8c54b07b606524d9c3db13651d2e8ae83df05ca1d841df874b08012e465c880f30ce613846ae44f78d0213da668c3f5226a3c0a65bc67328752f765ee85970b1a1bda5eecbdd0dee16546eb8d9c97bb162c2f18dc3005924f63158d06919f157c079884508d2)) (q (ReplayFast.packedGroup 6 0x10041a6915d0e66123c32086630e6e08fc36586bd05c21b640e689e78bfa09a424b822e8abf0ed43ab915d22f20aa42af49018c6a36022afc2bf07521d5c1da83e308020d3438e817522c61ccc2af848f13ce341c09284550f4e1f8416f8d230d961ba439b864712011e063c08ad8901b3eec64347e3810e08bc334c60118d90b8609282e08cc7157c40686630eb61ccc33483b507c61c740ba91630736374c015863d1d011e0602c8c7b1d2a3462287c3a902de1f743f1833d0f02143c5314e818abe1ccc36289009bc745ec5314dd3a2c60e6c133802b0d8a07642cc4dc38ab61664244867b0ea131a61d88c689b673bd45424db18d8e13c416740bb8176346a1a7c34f1bad2efe1ef83b5177d02ee05d8ba29047208c633835718c933461ed8cd09b5f0b2c1a14dad83f60f9482a4d898a2e404a6a8c1fb07ca45c2478c3cf11e12f562288092972313cc364432187aa493c1904975857e25d2564cac9020e042479f4aed9ffe03f47b54ac99f7a040c7b54975869e514a05dc0bb0375225e38f82cd073500ae2ca802b059d21960118015019d205e01180ce817702ec0d9447f83a23192209c7af2262374a16dc7e50e820c6432c81ef22e102ee0d180bb00b20b6c561835f1aa22b2495782bf07aa2114079813724aa3f0418d42db80b231ec02c81a30176225c1da817507be08f438d839b1aa22bb415e83a906be11fc2098dad0dca02ac1ea812514c6099428581cd0e86219416d447f80b2068c05d8897076a05d41ef823d0e360e6c40b8d5115da0af423f4817876a19043b0897488ff1e8c1da835f075205bc1ef8719172211fa3d4c61f039a2a1223fc7a70fc21ea440b835f0752092464c8cad0166049426782db039a2a1430f80bd08fd2e461ea878492eb2a1439b81d912e92bb61da817507be08f438d839b22de10bc4bac6c10db1225e11e805912ea225c6448c7907623a743d6886317a63c5244bc97502de0f7c38c83a915da1e8c6a8835f112e0f5415f878495db0ea422a8b911a1125d61da823d00b22bb44ba897317aa09940eb8c83108a03cc7f24bd5818603244b9897517aa320a576ce85076a08f43b3915d06be225c15f812515da34626bac35105b5354611e80f30ee534de1cf879e954f0ea46c440bb817606ca3eac2bf156d1eae21b84648abb1adc25886ae89030d6c76e8a6286ef07140e3822c817706ec5d187d501762b62141c4e106ed02ee0d18aa705060d7c68d8c4901760ffc1da80bb09020ea42ae8641283e1cdc29a86cb024a298c3d387e105be0afc64e455d8e320ea487e82a9195a341c15f86e508aa02cc3d187ab0fca487a240c3b507fe123a05dc55d075243f41f083b502ea016420087610176316c6118c57024a1b946a88d3718821e8c3d485390166133c89888170e821d0c34584809aa310bc2a1846923ee04bca2186f9204102ee1f083b508021d845ec83e1076a10043b083a902de02ec1548cad1a0e0afc22a8ab70f4502ee3b083a902de10bc36582a9195a0afc0928ab7017534962428abc954f068c1418c49076a45743b082a91a2d0a0e14187d580b231ea3a9cc870e5f0aa460e428385062b6224bc045019d12161548ae8875f15f43414283875e068c1da816f07520a0c87e8767090a2a9c1af8e95195e0afc0928ab70ea512161d4816f1a6632c438b853b057e04941a88d5085070d7c1d780590ece2a9c1418d330e5e3c2a141c1a3075205bc74a812505061e8c22a8a6302fa342429a80ab09090a0e4f589e907b21c641f083b506ce05d43ea8d25227a052406c80ef05060cf424b81d903ae37ec1648e5706820d14101932e892f08dc1da8267092e1a7413a901c85070de415e8e5706820d140f782030dda0a0c9fa85990cb207642fe82690d6208d4270930a9a73316c5ecc2a91a612e46092914895db0ea429d8db122910ebe0d183e1076a10048ae834d21fa0ebc5758abd15da2b24957871707561b3415f886b0e86142c289872704fe215a1d7c1a3076a45741f08401069a0ebc1d4816f112e0afc5538ab710ae456c68c43af824a0eba55bc7190dca09fa553ce9518b1225e74a8cae8ea71e8c3ee845502fa0b6c68480ab039a3b321d7c3a91a663e348bd914883470ebc83781a31b86464c3a989ee8fdf04bc7c141a3834606ea3cfc3cf0c630d741fa41a3836601640d18bd120de2d5c3188bd906a22adc0928c0f07aa0afc1ef8719075205bc42280f3026e45ac3cf87a302d6040c0be4631981e39e45838f791089092e3d791311366505406c824a8a931af437c91691da10dde30086b6853708b414d82328497196414e41a383760ebc0d187610a920ebc0d1824b0ec22eca125c3af20de068c0d987570ec201641bb80d3211202c41d684130f4e1f84318835f055e34c46568719024a0afc1ea82db04961eaa318c3ad0162104c3d387a106ce04941af884501e604dc7b980fd02d50dde3b080592112150c05883ad02de1d5c3b0871b055e34c438c812506be05f43d187a70fc20ddc65682bf1d010dde1b381750aba11a429980f307be07ec447913d052e1b0c33f86f6834741bc1ef83af077201641bb8aa7158645740d983a708022b2415f854903463a9457692af253e034c38c83d5069a03cc6aa86311aea087407e8d388c633b646d982370fdd0dde0d983ad075e0ee483780590c62) (ReplayFast.packedGroup 6 0x1fa68c98fe88f3f0ccc1b6433986721e7a3f1cf3d02ca3e0a3eec04524891f56011801d01e91f4625e84b108b91ed62ab94268f3f045c392c6c5059d0dbe1e08dda864304ec723402b864200ac5db4321805601645ba802b13ca0c84392871b076a00ac02c80bb02e606a43cf823d07be0e6c200836f0646415457d4725864200ac05d879f047a0f7c0d48bb515f61b341d5841310ae39d4392861f184d1ece03f919e8f3f00ac378479d87b236623c2c12515b11d1e37a8504864300ac5d9431b86424c82085c12f1f0d00ae0158b6f021601643a3831b0f0a0ac46438cad073e1e7c37287f922621f94442882120ce2d123c2c23d07e61dcc07981b88e8f358408546af87d61e12334c05304c916b61f981b886eb0524422427fa2621c64772827e863737bc08542dd874a1ca212ac47519b9042e015810b19810916028925883cb44c43ea8513212d068e2f49212821702ec02c83b722ba06a40d18ea527fe187c32091f90e620d3416e8b171916319463c8bd1048a152c78186e5027602d43d887b50f661edc3e8879d0fd221b418d81e50e8e0de41ba81ef0cb2095414b81cd01b21f8c08584cd0cd21ad216ec0bb076e45740d48b35048a327436b8d1a85b71ecc3f4837a834702ec0d483b722ba016416e847f076e457402c81a907be1cc41a682db048a068c11e84870b5a0afc09d8e470fba215c3578d3315360eac366861f1b651abe09d82bf1e061ecc3f4831703de19cc8b845ad996220342098856848b0f4c1ed8cb0834701641db915d03520f7c398834d05b646642d6861f048a1b5c6078d33074e1b3481d813b057e05c48f681930a1603640d1916b10ad091630f8cb1195e27bc366867310ae32943d784131366091406c8555052e32dc10e86550b7203f47b745ad8b5a1b5c357860119dd1abe33986ae8daf3c0c3d987e90dca0dea2d6c6730d5e180464a42db962e2d245a38b1d07aa0b6c42e8b070c3e18ac52a8b3085bb466405d81a9076e457402c90fd0b5a0d3436b847f05ba187c42e8171240a1ec43d988590fd227bc1bd82bf12ae393c3218ab692af08e41d3877a90bb2d245a38b1d07561b3415f885d0dca1f846df42dd80b20edc8ae81a90b5a1b5c23f834d21fa498472782dd0c0208941338269046e032c5938171240a1ec43d988590fd2203415f837b0dca34cc38b83ab0ef520366578c990a9314dc3fb42dd80b211fc35786590a9205c490287b10fbe255c6998cb10e2e0eac36682bf0ef6203416e49579e4648122d6c3b722ba43f402c81a908020e2436b847f06be498472784870b5a187c4ab92050f621ecc42c87e913de0dec55bc6e5153734cc68583ab0d9a50024f7ccaf07561b34392495796922d1c58e8b3107561b3415f85371d5e2adc93a45ad876e10041c4915d0352498472780590dae11fc1af90fd04d6099c0558185039a255c3008b27240a1ec43d987df0fd2325415f837b0dca34cc1d585ac92af016423f90fd0d5e1adc32c84cd0a92036c90287b50f3a042c04382332132179c8d08fcd00fe055c7eb454996922d1c58e83ab0d9a1b944358740890f190c613437b857e0d4478e4321803a04c20d1c3ab0e5504fe15f837a8057068c19081b901764ffc4ab83c50e361c8c02c85490c6a457409f85b902e60f7c11e916300560e6c360859903fe4a548b8413f80b21d4c69c835f2202016409f82a9090d15261e28a9b0a920f7c200834d1a36016409f8823855e4b1a09fcc87168a32b409f82bf07b61b9409d93be8a932a6c4ab86cb13de440487e85491046121c1af90cd160e0e9c3728ed495370f148ae44058aaa101455049ef981e0abc69849eb86a20b7a2a4c059190e32b415f85489047016439745498e3201646058c571bfe321c5a283a7047235fc4d9817106f50c8605d81a312ae01640d48cd5064227ac64888230dca30b41f5823d0a920db488249eb8176068c0d4832100b24ffc4ab85b9078a1c6c0b983e7185a08f41cd82cb0db121ee062818e864327ac05d41a3817627bc0d181b884eb0f940fd83db0a9621ec7488342834702ec02c83b7157a45740d18d331ff232245a38caf18b2152c15f83df20aa2a6c0f780d90dca04ec92a86590641068e1db915d00b209d41ef84011c6a11fc1a6823d183a2d2465886cd057e04ec72381a2983b0eac1a6823d05b64154209821710ae09945e980cb23e90b6e1d58b1d0d9a1b941ea82bf034621ac16d427584ea13b61548c4884eb13b41db915d22020afc1d590fd0e2e34c462b8dff168a26cc0b887b10f6e1dec436827528292af605d83b722ba2af223fcb1708fe322a55ed2c7055e38d2276c059162e13b460e4aa7a2e6184c1d749ef835233024f5c1a913dd24f649e8d09181a18a4697493d927a18946a2493d927a302a247c3c3091d00ae4f5802b13cf0f0c1cd4901823214ca406c1cd1c611ea613286130f0316f43264663804a007c07a455f87d2156c6e186750ea108fe1f7871d02ea458c4809186817706ec05d81b283470eac3ee885705ba1ea48fe40bb834608fc56680ba847f06cc3c080bb034608fc5d142e186a20c6a11fc7570e660ed4247805922ba214c1708abd090a19043318737047e1af436c81d913cd0b8602c82e1183a0aa440642e18eae0ed48ae8853091e016455387a70fc20b842af8c4885c30ea43ab83b507c6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x166473785c103ba3a1c51d925d1be12a0620687210a5e0e64292851d038a17a47cc81a30b4a11442de85c11cde39dc73f84151d0d01a610c82230e0e3e0c41991850ffe1c84297871f0732149428e871d038a00040348a81081a17a427e81a30b4a1c042e0830d183e39bc9498e86983f4d140f9827110aa37149498ddc950301a4000821904461c1c7c18833230a1ffc540806f20de307c83882791dc6178c2d28eb7096247ec833847327864a6476f8d9304c24a0a838c1f3061a216a60fc397071a0a542f185a51d6e4dcc9498dfd0f863b9a540c2190e0e481c83840698432088c38392070ffe2a0460f906f1ce601a46de506fa68a01bc6e44c1fa0de307c138907100de07cc1888eeaa0e348247394c1f87260e3460f506f9d2e01bc73550679cee01bc76b4fe588a24802540c21904461c1c3ff8a811fca4d146f0870b1b812a061c9838d0432088c1a183971502216a60fc34310b51c1e4188803044608641138f831d3e39ec3838edb0dce089c10c822310623e0c73d88030e0e3b6c14882271e221c1c76d82191cf61c7c38e82791e124cc418691688b4b1c8438f81c50816170c2cc44158b4a11d420a4707844e086473d82230e420e5c29783990a4a0e3428e81c5081a419c75f87071e22068c2cd85bd0b8207647828f0d2526105401e847308ea366c779928308a20a4c6e8827718691c1e11382190446103474f87210e3e0e341c981c50dbe0d0c60f85990b821c1c786506984ee12f46e84c1f9cf60c441cb838d0bca0a547848279183e10f46105067881a39ec74f8721072e14bc38f83990a4a0e3428e8393038a170c22681a30b323c441a185e506220a547848279183d3e0e390852f0732149428e81c51f06103480985c303463eea809c721072e0e3438e90131cd63a4c2e7934326963a9c34286990bca1a0c8d38e9aa0271034390852f0e3e0e64292851d038a404c0d185990bca419c3858ecea0cf4d0c3858f28a0773c5c9a18ec2a02716f42e08fff0b9e1c447434fffa2ea3fa63888f1a9f073e0c7f487151d2e39ac74985a114de3a6c25890151b813fe62e685cf1ce53fa6390871f038a102c2e185990bc63eea7f2ce6b1f831c2c7454fbb8e2a1c247564f839f063e3638a8e969f073e0c38a8ea69f073e5c38a8e6a9ef33de46e48dbd28be37627bcd2070ffe4d1474191e11ce53dbe2d0859f1d950aee23a82ba9dcb0ee4772409580ea087404a4f6b80de00327aec06704ee00327a9c5db0bce08ba006c5cf001912261f284889e7b00dc2d392c4858b0bd41624f358d2206da791c16902ce3d4a78fc2d305aa40d278ec1611eb13c5601a808a9e1705948114ef580c2022a420c47b007a2102437c86f27e51486290856a8a230ed42884ee58ec61ce25a8c541031d20be1dd81d516a10b1e1639295105d3b561dc87611d4918c61cf863095432a84262417f8a7205fa760c3eb232d07e603181f8945b03ac5164b91859a2e4233cc6791d813b461ca80030c3e0e0c1354eb18b9e41c230dceb10c353b362a5943c8feb0f543fa4b7b826e2dea75cc06f23d13abe1de8e171cfa0c22748c3a31d21225e0bb88969a0f10340e38d06908f103c4234e29874a38a2748cedd03053a0629284c29ceb45b42864e6d879a4832727cc0b0c11391e07e80f902023cf271ac5250a5e131a718c5550a01386e3c6830093df04240838f34888f14844f740818102111a6ffc01b002203326edc5ed0b312a8655084469ba741cc27f49178b32090448b4dc38afa111a6dfc2a117c12f1e15282ab178d36ce23884c29b334c342654d81804a03326a2c1c51a8935fe2a3873c9ac3149429784c097cf05d45f34893875a224a6a2c1c904cd34e62de86549a63187c0014d078bda515252dc5b30b6e0c0a525ca4b14b60a7c5384ab19e76041c7af46078776181a28bc517156133562a18498996f16049ee4cad877a39f41828303038a385a648c21509fd302e0e28c0a81ab07a406a4c8785860fa41a04c598b0a164c32a44bf8b7a12fa0aac57d02a9315e009801101e930b62dd86b096ff289c5b082a516fd307673690de9817071c1154b6f8b76108a1bec37d06112d2e1a683f4891312243a84b098092392a57fc71d05864eea50ec5bf0da5282e5058a1c901b01e403d90688de31bc44064851877a05cc8b188510735287657f8b090542284a406cb5f143a2d32378c80d0de12d162c4857d0da529a60e281cb14d12bf632184dd1df12ac628d84c094d3165c2c28ab0941729a457e82a5141529a614f82ab1419287e35684c0943b0a8451249ef8a52132a3f4c3050d7a1fa2378c6f1143d203615582a516951fa69248e1a8de30a7c50e40bb87ae05c405d431782ea27bc0d3427d86f60afc4ab87e684e700ac544413f94d2459c5e940bb8f5e1f9419e819304fa0c5a015c02b0176464c37840bb8fd2203405d817300561c748c9855b1fd245041db83e3080219d433d91630e9a0d341b486df16de13b462b8b45195a321c09f827307a2309415f93a7063104fe62b8b451a5e32b464383d102e21c5c1d5813f18491fa601583e901761fa45d9c3b7229d2dbe2a38eb885b70f4c16d4b319a321b3463d4b27a11e0cda55ec36706d20b3a55bc599003207b254dc5c10db529562de81ec93df0ce41cd49e58faa46f242ec1d71e3d203601580bb0352) (q (ReplayFast.packedGroup 6 0xa623e3c7210e364ae4326826108e634f401e91fa83f307e403382190436357c10b8d4f0e3e1c6c3e387110da635aa3e3c2190436019c0fc8d5f042e353c2b8c5c10e2235aa0fcc1f90432086c10b848d82d23a7a0fcc21903f216942f5848d0e221c2c60f8f2e891b08640fc85a50bd6085c2b88eac83f3086410b848d03f23a4a246c1f9091a3b2c0b1815d1bf21f0c71147018e3e1c742f5833f0e01123610c821703f2122e3888e92844b1c7c38e85eb0ded086603387c90432352c1128e6f082a07e47394415881a1c8429783990a4a14740e287091d16068c2e087c6844b086420a87c9044a39cc292840b038a170c28e87210a5e0e640d18e8b1c7a1c0c743422580ae019c10c8d4b082a1f24112842d00c6122c2328e770d3204247b8448b84321f240338d4b091600c40198d871be2123406e87c78e1e3a1a245c21900ce352c245810301fa361c6de848d251a36d2245c219082a1f240338d4b0b4a089438f871b024239fc245870f02aa3a1c6d08a9a886b1c7c38e911c8433019c10c87c9086a167e3878d6a886b38f420a42198f92086421a806126bd10d610c87ff10621f2c94287c7230a1f242e784150e3e1c6c21a88470b8638442e1840b0e4214bc1cc85250a3a07147c1859f1dce068c3848f2e908f10d471e8f6f108d10d621a8e3d1ede4b5c60bc70f1d9510d67888c17086a3fe63878ee6982f4d042248c171dbd3e0e85a87210a5e0e64292851d1dae3bf40d19218908f173c2f988470d323aea423c5cf0be6018401b91fb0116133c76b909d01fa211c77d4dcda68a4a6c77d8ed7108f12f46e64219882a38f403087c9108e4a6c9a28f831ff23c946ee84bd04323b9a7fcc70f0f913e0e7b7806125364d142e781f7061a17cc34c8f830e063fe401b80f705523bd43c49015a30a4b5a7fcc71f0e3a3b3c8b48ec69f073c9477e84b11bb938f638f871b1c793c462e1871f0e36384617a86da908f01843e485cf082a4a6c4238e111df61a640848f1105ea0bcc7928e0d0b3e00cc7adc5f3266e3bd2788c0612536170c20587210a5e0e64292851d038a3c4479481a31dc64c4499f8da3056e3d6c78b4f1180c24a6c38f871b0e062a6c7924e11908e1f242d28061082a1c7c38d85e31e224d3c99f8e111f06305c3818ff9202a0adc54d8da6a02b1c7c38d8a9b1e353fe62e187210e360bd40ea8f1b1b4e125432a4f838f921054030933d1e213846030933f1dfe36ac34c8109011600cc70882f3056e02247add31512453c462d285e30bca1c7c38d8eeb0e063b9c71ec2f51535305e34a8922908f169402b91c88f93105411280671abe39ec030871f0e3a0b047798109108e1f2478484bd1db64cc496f830d006e00c401991691d7e366c7028f1101420c548ec8e2e8f934a6c34893670f91211e20a822500ce357c73d82c11de61c841cb852f0e3e14941c6851d0e3607141498dd11c6a130c42382770bca16942cc8ebf0b7a17040ee8f05277a3c3423a8c450d9a305a160c0611c7a3b6c25684af1e1237442e9929b01fa1f2c16092851eb538f67cb90151c7a3c22137c2490b4a170c03085e51e123e0c6cd826104de3c147798fe58d1604240db4f838b4a1794784824900c20e5c1c280ab020609ac0db84350d223bca71ec4b11ba1135e0b18e04882b10540b484d68dcf1ab47774415882a135c03381c51abe16dc7158d570dce352c2ec806f0bba35bc96e923a8dcf38ac6ab8d4b0dce35bc71dc5d900de1c7c38e91a50df11b9e6ab86e71a9538de3568d729c571c8438f840d22693876390852f0732149428e8ecf1d6e378620681a29b6b05946f84c4b806200cc6be4c1f8b862a0638f871b0da520960b18dfc8e0f16942e1840b0e4214bc1cc85250a3a07140d185e50e163ca434380888ae31c6c3818b451d55135e03382330ae23a5c73584d70bb61c1a26bce6b09ae1c1e7cb8ea689af135c3508eb289af1c8438e84d70d0515c6390871f038a103420a8e9f0b6e44d220ac0670bde08ca10cc5cf00c24a9a109c4ad1acd07c67358e1f1d2e209475640698e3e1c748944067844e01a40f880671db507c603482270e0e086495a8e7a80cf01a411387070ffe088c74f82191cf6084c717871f0e3a10546e8827700ce29440f8923b0b8e0c348378f10882b089c10c822300d2103438387ff1d3e39ec1098e2f00921c841cb852f073214941c6851d038a12f414a8f091fca174c13c81f3082a0c440d18f10882b3c242de8f050d161ac4625421380d615c4187929b1db607c48348f0880d31c1c90387ff044608641c683931f0620cc8c2806906822a042e79345082a01ac84a929b1b823a9c10984bd1d2d105638f85250e3a14ac70f8db5183e38f420a8e270a0201bc380929b0bc638da20ac7210a5e0e64292851d038a10342f481a30b4a16f42e08e231c6638ec20a84af1c55307e18886e703e6389c13c84bd1c6d2a0603482191c3a088c0b08e6a80d308641118f831066461403485c70b9e307c7fc40698e0e1ffc38f871d00d22a049a281f503ee09c41868de120ce17a4837c4fd0e01419e90387ff03ee0c340fa8271268a10cc42d8dc89bc30c341118de110b637026f0c7070ffe48ec42d8de0950301a410c8707240e2a042198e72950308641118e6b1f0620cc8c28a811f81307e10c840d00921c8438f81c50b4a) (ReplayFast.packedGroup 6 0x176c6b0476d80b60cac10285b70cb63aec38e869717722d8c37293311cdd196e2168ed30d423582102c2050b6e1db4195821900b60714390871f0e362e345cc8ba71226189432d8598840b1db4102832b0432016c38d88250b9a2e9c5cc862526f520964128ef28edb081419582190e421c6c3b68ef70b7a19343428a811de617349bd476d8656086402d883715362e344898ab70eda3c1255bc05b0e421c7c38d81c501f616f46cd85990bea193254dc05b08ee2e6241bc205065608642e6805b17324dec2678a2a863748cc6b04205840a016c195842d08be2e32102c205106e014c02d831b0656016c8358efd0e263a6a540c6a71e01081641b832b043210b4390871b150211d410285b70eda193434d8d608edb16dc02d87210e3e071448985990bc2176c73f87119f2e3c5a102c47708ea016c835876d15360814388805b01f63a8c6b1815d257e38ca54dc76d00b6014c195842d08c22a6c31c812c953711dc02d906b030a1c466c58da70e22366a3b6c05b065610b43b68b8c95030cac10c805b17311db63b6846094b314bc2928577012122ae2168d60906f0cac10c805b1c022e6402d847508ee382407d8d7c904b11d45cc481f8e2a3aaa195c32b085a016c292852b171a118c40f85011741207e024805b27651f262e08a808f871c7c38e85eb06621be23b6c04906370bcc18d45738e0635aa2b6c71b0e3a0ffc2b4876c89a70d0c5bc441780a64e3a195c4d3065615cc40791850e1a105c96781651d264db46fc44178656134c36f85b7150215cc40791851d9600dc79e84170ae211cc13744d3865616dc02d81c515021f0c01b84d30ada022479780fb0d524b3c6d58b631016040c745878f1de915b6390871f0ad91f0e216871f0a4a1c742958ecf0bba46ec71d8e6e89a716dc02d87210e3e0714269856d8bba244c2cc44d38c3e134c2db832b00b61f0c2ed865b0d1615b23e1c6050d5a3cca32dc5f5174915c678d8705011115b602d8ec71e2e3ca401b85a70ae6203c8c2929314b23c948358e0c89af38248358f1a89a7134c02d85b704360e5c1c6871d09ae428414a8b971726196c5b044d780b616dc10d8721072e1c7c1c681c50d5a243c2cc85e1052a11ec74744d380b616dc10d84d30d5a3cb2269c05b072e0e348508295144e2d841548b9288f709e45b0432b80b60cac22d8b090a4a10b402d85b70436380a195c5b700b638dc1958d6b0c0a17743828d6e865716dc540426f8e421c6c354864c8437176c195421980b614bc28e849b01f61262102c05b013107e613c8b6883db07740e285c3137239ec02d826f140d077e38587031d2638f476540679ace352c1cb838d052a019a04bc05b012d07760e285b71c55019e13c8b5c80bf469c41a405b83f2086410b821b09a63a5c76d805b03ba15b202dc7c309ae081410c821b03f2134c76d85a100be3b5c10b8e970ae200dc0ef8067103e07b40ed847b104a3b8c9a18833106e461494291fb01160574239805b00ba389c3e48dc90336496a412c7210e3e48cc45584a18d4a3bba23dcedf0e4214bc38f851d1b261284420825108f63b8c499923283db019c40f84d303f23b7c102821904363b6c2d087210e3e07140f68ab7009e179c6c988411dc5207e10c81f909a6085c74b8571072e0e14135815d02c6389c1c5d2bf1bf9019e10c821b03f2134c76d82171d2e15c4102803700ce1c8438d881f106646148fd815d08e6058c71386551bfa0e2c0eb925c903f017c0fc84d31dae086410d8edb042e3a5c102871b268615b477181d50d3e47023e1c4d700be07e42698ed70432086c76d87210e3e1c6c34286950d1e3b7c77185bd0c9a4a3c26c889089af134c0fc821904363b6c10b8e9700ce135c1c5856d8e3e1c6c3888a9b1dcd135e26981f90ae208640818d93009e03f46e482171d2e49ac0c2882489a7086410d82170ae207144dc85c1091a05a43878eaa840b077c2b88219042e05a474941df8ae207e410c8217038a170c4dc8cac80bf15c410c81f9038a017c2e089b9042e3a5c0ae8e2702c61f0c6fe405f8ae2086410b821b038a15b41028da10bda26e42d2859b03be0774269805f0d2617cc4199185108e3a4c0ae8e2280bf3afc7178109006e11d402f901089a749742698e9f1d2637d4349937a89a7042434b84d3103e20dc8ba84d689a7134c23a81631bf136862b881f90432085c656c1691d2d211e01b93c2840b15c40fc8219042e0e5c29781c5108e102c02b85c30b4a26e410182051d2e057471381631bfa47c4088919d257e474c83e8cac908f211c2b685710432085c6d085bd03be07747518ec31e363ffc419918514760574704925d1c65368642381f90432085c0e289b91d2e1c4477349b98e421c7c2068dda908f07e410c821b0e421c7c0e28edb1e0a10342f689b88adb15c40fc8219042e086c390871f038a171c2d2856d108e3b6c782840d137316f42cc48478432086c10b81f90ae2171c2d28067038a15b442384cd0e421c7c2e48c1f0b7a166420684611dc626e434e8eee983f3fa475148478d3207e410c821b0e3e3b6c7828691081a16f49478f088adb1a5c2b68e931d7e3adc2e58ecf02ba388c27e87008adb15b401b84752416201c40e810909a515c60fc8219042e086c03387210e3e07146af8d4f1aae10342f685710b311f261cb838d24b2))) (q (ReplayFast.packedGroup 6 0x167410c8e6f1eba01846e2909d097a3b1a10cc03d03be017c0df81dd03ce1a4c42391851066248c20a41e79d7e39ec01b85a708ea04243c4920a83bf06fc0ee805f007a077c7618f05006e16840f38e7f040b173c08486991eb5079e0ef81c50e3e1c840df840d03ce3c5c2f285990b823c6c02f8ec3006e0774782803d00b620d41a482711baa042434c805d01161e2c3ed82b90e060fcc04482f1183d079e0ef81bf03ba3c1402f803d099a016c32c868d0d62042451841df83ce06fc0ee840d00be00f4266821900b61c7c0e280fb0b7a196c48993f5137217940ef84771b36368c6c385a11099077e0e281bf0b7a077410281df1d7d084e13c84d683cf017c04381bf03ba00f42668467007a133410c805b171506fe02f8087007a133410c820500b63adc0df846103ce3b7c07d8d9308ee2e2a0f3c2051d6e06fc01e84cd00be021c230821900b611d45c541bf80be081475b8037007a133410c805b038a16dc10d8edf0b4e11d49058807107e06fc12481e71dc60b04342920e83cf1a2498041bf840a3adc01e821b1dbe11d402f80370b4e482c40187ff0b6e100c02d87210e3e07140f3907f003216642ee85e1037e3bac7398ee725ce0bd474b405f807a133410c8205038a017c2db81dd1d6e084c10d8edf08ea3584160c7210e3e176c2cc89c50d423bba10dc20503ba00f426682190cb61a9c7774213840a017c0ee803d099a086434286970cb63b7a02fc20500b6017c6ab8049012200f426680e18a5e14942bb405f80be0384206803d099a086438f81c50f921c3c3848f1b1e5e196c48985e927e9038602f840d007a133410c805b0e420e5c38f838d038a3c1475f80fb0b7a366c4dc859908ee39ec2f28f09052a09e4619843d187d017e02d805f01c21034390871f038a357c6b385e50b3217042cf40e1807a025c6a984750d12196430f84cd0432016c3588b9e812f016c02fc049278900f610288ab01c200f402f8edb012e357a02fc05b0b6e07746ab845b04360b14771403d81c222ac01e820500b6017c75b8edb0806169c2db821326da38f46fe8ee71476200c0df8eef0d5a18120dfc5c70bb617742f08ee31dd639cc30886bb037e20aa109c2051d2e084c2ee870d1dd5084e10282130b6e00f402d87210e3e1c6c0e28599123a1b9c48c862509b22442109c5b700b61c8438f81c50426243c2cc42139d2e0e341c985dd0bc23bac2698e7280bf077407088ab00b60e5c1c6805f058239ea070c0e111560e2c102841b04263e3220dc41b0427025c109441b9c7a08147fc438b81c217bc4558205010e0e2c771841b08c61284670441b8d2a00f21c5c0e111560e2c71e84ad0e1e3c92006c06100190e2e07088ab095a05a475342f38e1e207a162c0490cb2016c29785251c96132a070c8ab01c20b1404bc04900ee114404b42c5915603842e4803d0d0e167402d8397071a0b146a985f310621ffc179805f1cdd0bce13c80f6858b4d0c41884ab115603842e4803d0d0e184402d82c50cbe09c413c88351a950b1602d88ab007a1a1c9a180e105e603f441884ab0b9218441cb838d0cbe12bc8d3827905890bce51884e1144d0b1641a8dbc81c300f432c859d040a3adc4208d93268620cc418918501c2355c1c5805b058a3b9c51d8dfd05e64e2a1c5ce9702ba389c3e48ee714760e2a070c2051d6e00f42ce805b01c2106c9b9906b1bf9106e75b8ee714764c846fe40e180e201d47bc403d840a038475b8edf00b603ec6c9803d08363b6c25f8ee3268620cc8c291fb08e6196c3558eee897f016c3bb8d57097e092407d8d93007a106c76d871b0e3a1a7c32d847323f6201c3ca89ff1b922c2427287671ddd1dde02d80fb1b2600f420d8edb0b7a1c7c081877726863b8c34f865b0f0e11cc73991fb0f13489c77a4787a51e136448747778b42016c07d8d93007a4de220dc05b01f6364c2de87210e3609bc35484732572092420d8d570eee39cc26c90a08eef040c0308ef50f121e1c3c987ff13fe4a6c6e484b11dc5106e02d845b0c15038602d87210e3e071420681dd01c23afc78280fb0b7a366c4dc8599007a39ec2e385e51e1209e426b841b1abd135e08180612585038625680e08837114493d40e18f8e135c02d87210e36038478b80fb257212fc4898da31ace139c0818a2681c3016c9a18833230a1ddc20d8037007a358c0708d9e8eef016ca088913005e1dda3e3c205038a3b0c2de81df83be387226bc40d0e4214bc1cc85250a3a071426b903b268616f44dc81a320263ca471e87031e49135e41887ff038a135c78b85bd13723a0c9a284af1bb1135e41991850b42016c3478a811726114426b85bd0cb61f1c23980372415135e02d93730e1e135a540c8310ffe2a0402d8a9b872e0e3402f4a8180b60e5c1c2838d052a2a04355826b1cfe038413c80f71ac52a0602d8e8f04f203dc5b084511ae522ae1028ed703ba3bcc45582051dae0774779840d0e4214bc38f83990a4a147438d81c50b82068c7088eff0e163a6a489c7210e3634e2455c70f1df91e0603a80908cb71c8438d8780865714bc74042058656081410c87210e36196c76185bd0c9a22ac34e8ed28cb7196c41bc05b1719196e32d832b085a11723b6c1df1d9d196e102832b0432016c390871f0e3607142db865b0eda3b3c2ee8599123a24443128918904b) (q (ReplayFast.packedGroup 6 0x175e019871f0e3a2d748948fa083bf077c77785d9238a2914528830d04e2216c6f241df9f323ccc2eb81df14a23cb425e8de48f0f50949258c708eef00641358267014246aa3b7c01907ca08f416188291c4205e476881e9005a203478c476d871e0e0418041cf849a073a395c35f06c22daa388c0190b7a4a3a383c019013600ea373c01524e11aee35e8dae8d530e8c778469f87460c4232fc3dd0cbd1a1e1ef91708cbf0d8c98c465b87fe08d2308c033049e00122c3c3970b0d16961e7859586c23a42178c3b305e116461278fa48b17168402190ac8b0f00cc133458380660e5c1c28266803300644e74577874a2f4a2b9c3c3230d158e30080928ac31a0c262450f9cbe1002269c3c30c821cda25fc3c3243912860a68508882304c40c7440f8ec21904a0f440d846e143a205cf811efe0b54127872a875f19045424399a28a51ca17ac3c5031d0bc61b18818804f0ecc01342b98ede00aa10dc62d14c106063d28180804f0b0c1b1830480430e94778401980320bd4010401985e2008425f8019081e1044013821b0ac21aa427484d3112226b4299871b070a0e5c01989bb04ce24bc068862b016a367a10dc2f1004212fc2a783af0d4215aa010c54f097e16442c1840d004200642ca840b004e0e6426f845f04361f642b5853f0a82193406780911fee08a411386d304d20ae44f988af055e251215cc3070941086e1cc84df075e153c206840f098616442c5856705721a0c079821b0e361d8c8a981730361086e1cc84df075e153c206840f0986162c2c882b90d0603cc32c80d9097e160c2b186050ed215cc10d88db0fa622e22b9c8fb13f639e40e8898c8ac706bc3b44399873212fa269c0210032490c01d431b8a7e15443aa856a85730ae438e875d0f220c6a15cc1730a820ae225fc40d081626c4255c4df08b90bc629f854113760bc446444a1894242cc87c8f1f12dd128625089c50c562502250c6250c4e24ca245c54d0a0111f61ef9216883714fc2a6856a882b155c29943af8a9e30621ccc58b0b06180a162c2c51d190e2e73a8a4c85e3273c10dc9b104360bc40bd8019004e033c1cc89c1113a0e2c05984eb0ace3ef21ccc01902f6009c4d8821b019e0bc44e0889d071602cc2758d951f7a365c2b191528717227463489d285eb10340108019081613ac22f82f508b90b8615f82e0869302cc23e4329823e3a3210dc4e504350bc617889ce86230f3c1fa42f1803205ec01384cd0436033c205889d138202cc1788fb71b1a158c188421b8a7a086a188c40b1f6e363c188431b8ac60c462b3915285eb180404842f188ee11d42bc42c5a2da213a160c6cb023e382a15cc71d0aa2454a10dc40f0816512424d861f015615e210cc0451b75084e194936883f315f42c3865083e7479406641eda3ca1e320efc31104f207ca0eec063006a1ef20dfc5a30be506de605890a8347168c53740978c260ebc326405b8a7e3b9201ec0570066285c50d40338066025c01e85a500b621840db8e9b05ea3bf43878705034506de386871503473bfc2ee8ef2812f00f402b808b8b86471a033c7151d45017e1d887cf109d00ce04b805f007a170c02d808b00ce105c0d181bf03da00f42d285c700b63b7c76d8dfd01f6176c2f080331b263b8c1098e728347016c01e886100ce0bd40458d571ad607743878d5e80cf022c01e85a50b86102c02d87210a5e0e64292838d0a3a0e4c0e281b71aae353c4dc81a30bca352c1a18d6f0622019a0dbc08b007a16940db85e10bda17ac76d8e970e163baa0dbc1090116016c01e8a07049216940db81ed1db639cc2ed80611e6a3b8a0dbc1090116017c01e85a50b8e016c0fc80fb036e364c74b8e730062135c38582791dd6178c77141b78bde042401e85a50b8e016c50382490b86102c390852f0732149428e81c50346179434c81df043206dc75382131cd506de7e080610e1606dc79441f980b600f450382490b4a3b7c7518e7f0bca1c1c03081b71e2d022e21684cd0e4200f4205871f0b860c6c01e85a5011607e4084805f0b8e016c10d85db0bc63c1407d82192479086e10d810900be00f42d2805b1f2e3c5c78480fb0bba0ae479480311d7107e621684cd104a357a045c1f90116352c8ef8d668117017c02d806304364c44084808b00620ae407d871085733e5c6d1421b80be016c73f8e8301f64c6c6c341f98bde017c01e85a500b6178c0fc821b1cfe3a2c07d8109043251c210dc03d0b4a178c02f821b00c604249a78ef4843717bc01e85c300b600cc10c80fb0112382438584171d45086601e85c300b600c4625841703bd07e601e85a50bc6016c4308d6f0e16353c17a857280bf133401e85a50b8e170c02d852f0a4a071430f805f0432025c6af86930b3a07e46ab84c10bce41d46a541f9872e0e344dc85e51a961ac46b3829503f1025e2668097007a016c02b8a58843300f426685a503ba20920efcd9b1b561c2c6c5405f810e133401e85a503be07b402f8465106d079e0308fe480bf176c02f41df810e06fe266803d0b4a17bc41b843908c9017e2668d60807b07140df81e71372166c0ef81dd00be00f410c8ebf006e11d490581090d2e4f0210cc1df00be00f410c80370d26042415d4219838a06fc0f389b90b823b2c24581bf03ce016c99183310ed9079e0ef81bf03ba017c01e81e70d26) (ReplayFast.packedGroup 6 0x194c55389a108e609c477e8a4910061ffc07b8094812f1a74019800500861c8438d871d08961cec23987bb012e19343ff82710b7203dc072cefd012b1c0c2d3408981ca00cc1cb852f070a147438d81f4800f01040378033072e14bc1c2851d0e36001c04480950d3a03940fac49b155d039698580e180ee038204ac0e50862011404a80931d0601c42518dd881cb039401987010e1e3982072c5c90d3210ca044c06f0082001c2d0869900660e5c29783850a3a1c6c044849b04ca194c34e84310b924d0c072883303ea360a218c0331cba28f46d14089803201bc0f38041000e1c7c044859b0862359c129859e886300cc6a385a10861166e0378041000e168434c80330212166c53d869d1cba4d0c80a88328b37042403781e701121a6453d869902124b042d0869d0b3610c621893428b37071c297871f0a4a3b8c4dc8d07098e16e479285d5251a3832044c033045e02246a580b98212289a044c5a10d3200cc1cb838d17261a7414a8b6104f239746b380430409001e34c80331c9a168c003824d1b1e022473780b91aa615c601a8204817339bc0198e4d0b4601147ae934d1b8902260198e4d000e09346c78089037a354a044c1c70066393434c810925823adc4dc85b9182d001e0198e4d0d32001c6a98109006a1cec9b387be800f0e5c1c280330112099472685a30d32011405c8ec7037a39bc003939f1d6d06f6022809481730e5c1c2803304ca011434e81bd012a02e20dec0450e42149438d871d0d06025c2f2934d0db902e673780331c9a168c1cb838d04e20a4c25e8f6b1d6d022634c80891aa60e5c1c68beb169e1a7410e8ec71cde0a5413c8bbc811300cc726803517d61cec34e91b91d8e20cc2e481be8083079c01983970a5e0e1428e871b0e3a099c24c80411d76393475f8ec30d3206f42d4824f17da2fbc5f1892d169e188c23c8d8f011208bc6a987c3006a3b3c39d85cb0dc202e2044c21d250639bc7ae8dc480831474297849903ce00cc04480410b8a166c2b885d308f600122e9c0190ae21a5401987210e3e11d466e847b13561ac473085990bc61c0c732457180660e5c1c282670ae1166e00c851d0a5e12640198397070a099c390871f0b8e16642cd8e551de6093c23a89308b37071c2e78e7708ea26aa020c1e701121474297849900660e5c1c282670b3601042e585cf0b4e11d45f1824f1cca1f0c72245a79dfe1f0c73b459b80660e5c1c2826703ce15c672a8ef30adb093c23a8be280831a542d3803308f6001423a80330e3642b402091391bd911ee34a85a70086093c806408980661c6c77b8e591e0a1a6402185af08f602249a588332372074c16886568113172c2e780890f8639fa23dc0191e0a00cc390871f0b8a11ec2e385cf0b32071c73f447b80663964219c5af269610c60fa883283cf01bc0198397070a079c2f0821f0f8610c494082670ae200cc1378e610e0a3992137c24f169d09561288d8283cf01bc3908397071a1c7413782550ada079a12ac5df097a1a84149868283cf177c0f38431072e0e3414a8033070a099c12a8be50866093c23d8e7e886700cc7228279186909560198397070a099c2cd8b4e83cf00cc1cb8385071a1c6c38e822908660a5413381e71df63c5c2cd8697125617645f541e783ce00cc0028e771dee093c13c868b04a9079e019869103ce352c6a38d6304f2093c12acbc5124217620f3c0330212079c73f8e5904f2174c03092311e29079e348852f0a3a1a8c71585b50bfa126412a81e68d4700cc495894f049e09e472245d98bfa38aa0f3c0331d7639bc7618d531c9a3b1c12781e684df01bc38d871d0bb21a8413745d980de149429784c10adb1ab42b645d18c161a843568d608b3700cc72e824f1e2d10ce353826f87fe1da20efc71f0e3a177437b406f8f123c4c1378eef03be1e2c0378f2d0ba210cc40a87cd0b364244747459b8a4a14ac2ec4433a32210cc747806d105a3902037c0190f161e24789826f1dde077c0198e690e421c7c292852b0bb601bc48685990b3616d476981f5101e464474785d9905a1f0c28441f5a30a421a037c5db006639a4390871d043e08a47478d730bb201bc8c88035102a1f343c781f51dea09c408486830d463c023c5c7891e2609bc77781df006639a45c7821f04523a3c6b985d900de464401a88150f9a1e3c0fa929b1dea3cb408482a91e021a8c67447898f16077c3e18e8f04de3bbc3c48f2d006639a42d1945e8f1309bc777871f0a4a1c7429587891d1e46ec3c547898f121e2e3848f328f13178c71d47018e3e1c6c2ebc5b90da510d603b930a84df006421a8f330e123c4c2ef87210e3e149428e85d70b3226d42b587d9095a138c1378f2d136e1a2c79045d78b661c1479844359f32390421a8f1303be2e34114815f1ae510d60ef8f991c821c6c3878f3102b644e470a41df9d66077c0b48d7283bf3acc1cb8525071a0e4c29581df00e201d403b80731bca0a4c7478e41068209dc18785d70a1230820f7c6571e61077e0ef8e8f1d6607bc21a878b1d6510d638f85250e3a14ac21a91bb09fd10d621a8eb30e021e2221aceb303df058472041df9d66077c72081ef272e3bba0f7c38d072607bc1a084351c8207bc0198eb30a4a14ac2819247045a2dea0efceb303be1e2e7cc87898e1a3cca0efceb303be1f2c40991911ddd)))) (q (q (ReplayFast.packedGroup 6 0x3401b800100ce01be38f85250e3a14ac8dd8fba80cf00dc000803300ce1c547244067801a00dc000806f0e421c740338e93017204e409986850d1e3f8475341339d26068c0de8ea702664f546c541bd9d2600cc1cb852f070a1474352869d1d363a8c13384990ad904ce75381330b921aac23d8ea283471c8438e8fe118763a9c13d85c927aa37047e98d8a82730e5c1c691a71d361a6451e8d8b026612f43398dc1020229ea099cea71c6a17247e940b98bde00cc6a78235153602e474d40678e2a00da031c5691df9003601b85ef000200cc03182310e3a2e5c38d8b9500de0e141c98fbb0e120bcc3658067001a1da43b381af035a2a7c57a9083012f459c4424067a7720c04933400d8d0a1c547dd80331c92353c7358e930b4600342e78061276211ec1388ea70546019a031c001006600dc2f793a4806f018c04b871b0e3e01bc00081a30e9600cc1cb852f070a147438e81330b6a16c413380370bfa1da43b38569035e126409780d301c202545e640378e361c7c0d1874b026616d42d8860b0d5a1a1409c80331a8e00147268e59021200dc15d413980660e5c1c2826704de3a8c76181391e3504ce00c80330e421c7c09941a3803200cc390871f070a0e4c52d8133826638ac2cc85e1034608ac30541a38bee1742099c58d1c9d0486390871b01ef16c432640e586aa3342070c03301c2392473082d71bd9038670782d505b237d2056c5b101c1025e03193ad00de000404b838d0e3a0e4c05683430dbe3e640ef814901ca15a419580d91646230c67240e580de025c00080ad07260e341a18f990a5e149438d871d0ece1a8450f40ad872e14bc292838d0e361c7405687670d421ab414a885b098d02b603480730a4a1c6c38e852b2402005400b927302a606b427f80990bb21da204bc001071a0e4c04b8069275a0d0204bc001071a0e4c1a280970bc2088480540978a56149428182ef0002025c0388093008e012c0198393071a0d1464981f1015a410472240ad815a0c3c1898e8a815b37a47f68e22812f0e3429281a70a56140c000806f012e14bc28e80ad236203942b481b2815b011c056809281cb0bbc19540e18d4e193a056c01d008e0bbc098800100de14bc1c285250726296c81c84ca812f14bc292838d072614ac0229393012601dc03980710682069c2808069012e061409981b2812f0e341c983410066025c0568e1f1c320b4c6f440ad82c20e5c1c682931d5a370473582770cc1025e0198393070a0c041c68341012e3ab47358e1f062a318a04bc16102ce37a2031c0011d3e018c0b38e0480c7018c0198097212608b204bc09900c712346af405d895e0a72000c00100de0ffc2b486fe800f09ec0188dbc8003001c00087ed01c20002020c2d91af900c629785250a3a14ac13b93ea8003001c02081e700de00cc018805d012e000400290a71caa39646a38e510212018c090802f1ee10006019871d015a2fbc5a7822f01ca20cc41891b9240e1cec0008035256e355a072c0e51dee3b5c34a85cd037d039634c81a3037e1b8c3e18eea815b3bcc7828d5f1db604242d481dc812f0104390871b0b76193c34e8d6080bb010401987210e3601742dd914d0c9e1a1434e8097000a351c7288d832636397204bc24d1b36365c69e8d9302124b0202ec033011202b4084805d1cb23c1440d8ede80bb02b4084809500a200cc12786971caa39440318f708063001c0f3806f006600c402e80ad012e39541278f04815b00cc6a3824f1ac5025e03781e7000e00c402e80890d3200cc08480ad1cb2168c01a82051cfe29ec2f689510106149429580970d6102b604486990066167412780ad045e39145c98f5d0d6212f46dc40ad8066071c4dc85bf1cc21c0c3e18e648113184477b405d885a00cc04480ad000a356c01a805d0e7502b6044804100621a6401985250a562d3c5f5822f0d62020c4a885ed012f19cc8d08331065e140a044c089006200cc72a8ef31e0a357c34b85a9021200d490187bf103a418423984d4811300c4020852f0a3a127c04a80891de63c146af8d9b08f204245204089806202540208089015a025c69e40ad821228fa04bc095020e28fa04ac033012a095472c4095849e09346cf4089885a00cc0028d5b1b2e4fa402ec7bb0ffe017473b81c7137216fc072405d80c23732018c04100661c8438f871b0b76453432786550d0a1a74683822f00ba00c40028d5b1b2e3bec73b810304f2073a018c0310066391474193d51b0d00c601985cf169e02246a38e5d1b0609e401884d68113168c12685711a7901760198e551de6357c6cd8f091cf6042412687d6808300cc1cb838504ca45342c340078032079c019871f0082001c72a8ef31d7e16bc0448249012a357c0848a3903ba01740308edb1ba239ec25e81c70bda3c249fa869114f502561cb8385006609941248e550b5e010c0de8e7b24061eec95a84351db502260f380071d7e00cc72a85af00860104390871b011219542398a4910161dfc0e982d10e3e1c6c36d8ce30d9a3c32044c1e7006639542d780430e3616e4786929310161dfca1281d2800f010403780330e421c6c00380051d76010c2d780891df6172434780952686162c4198473237219540e985b9284a3bf204ac033000a3aec02182490159022675d8033000a1c8438d871d0d3a02246ad80970492) (q (ReplayFast.packedGroup 6 0x17bc0d780cd012a187c15a80410caa3cc2020c5850b2e1c6c36a80410aea2312020c1c50b2202c40cf80411b05164638d84591e610ad638d8979115a235405881251af9022603183850b0a063438d85930eca193c2c882b50ad227c434b80888b2316142cb871b0daa19dc78d42b58b0a165c38d86d5038a189c333824f1cc1018e1c285850b2e063438d86d50b260ad4798893b0eca193c49f8f1b0d2e018a1c2c18d070a1c6c2c8836914d116460c683850e3629a40c683630b211a8e1b483768b230e1438d8a691212165c38e858d0df2247c37283ff1e6506360e481cb031a0ee4351418d926a1a941fe83b7031a1ab42c846db9316189c4c44591838a09442c846ad802e3602352c1c903961a8e351839a8cef27541cec6cd12d506360019163031a0e7222cc6cd11a9102e83b824d1f590e761db83b310e222b444382058a7619dc427418d8006458c1db83b3073a005c01481c5004a03340958205031a22ec483891b11fe17c429d81250f5a218c1fd840a840b08140e381c507f608aa102c017003e024410283fb06ed081635283b70766071422c8107000a09342c280170052165c09582050daa0ad481444598452005c01280cd0b26161400f8029038a024c095860108b2193c7da8f9d1f5a3fb47c246a5802e007c1fd837708b6024a2b1c56306ed1a8e00b801f004a05cc066803a8cf707240e583b51a8a34c41cd466792ee1b344f8466192e61b344f44655915a1b3444346238c960f0c6a2461b87c20ee48b140af876a005c0e481c5004a02bc6a24611838e007c01481cb029e48dc0a945f785560ac449f44a5894a36622f7c017005206bc09545e58ff617663ba88590865175e0bd81b08bab06440d845d38a9e15ba2dfc8cb024a25aa2ccc017004a4e5475280d08a4f13942b5452587860992105c017004a0334247820a893b0ea4240449986a20d544b4430f8c020dda182c1730e360f148b142c78b1a071c2cb81cb06820d1c1f486f6856b24943668942840b249409288bc83e313a424e41e182e607820f1c6f320c507861ee83b722c5063647f80b11175058e1f2823d053205cc1e0839b05920b2c2cc80bf018a00b206ace4713de3d1c0818f74813709c41f9824903c23b4406a83df1c4208f41d9839103d2081420081f1060a0c040ea818d013612640e2876f24be0ad492482c70d02497c32c81730a4e14b40ba816303c62ec2163c5270a5a13fa0f1d25f02ea078c3728af2856b000c7878ee90b9a45d434a92250569078e32c85270a5a0c745df81370a122ebc36782d882c72aa454a831d026e1424552415d82ba3d5c8248163200d05760f18f4f02ba406a0f1c15902ae3d7a0f0c1e103e20f7c1d9840103c60b1c1308ea8858f0f7c1d981e303c20354414914b047a44bc31686070e7a013c21785470a49078e0f083df01aa452c1d99163047a0c3c89781e3009e0b1a292d24500364a82187c1f103c2098418385b907be08f41d98d9d0da5078606a882907be452c11e83b322b209940f08525061e03ac950458780b229e2292c3b3047a09941ef80d5210216f46ce916305b2495403d868683e308f406a83b307be07c47038ed10735126603e8083052507c61ef80d5009a388494e40d587660e4c38d871f00660c0c06a85d70b0d069645a905511b103561d9839300660c0c38f871b0da61c841c983b300660c0c38d83df080206943b289a10ad206bc180811f0d96000429785250a3a1c7429585bf14b6119c24c85d3011e035411681fb23e2025494885031566382c60341a587660e4c019830106061c841cb852f0e3e147438d871d07be10042ea8185001a034c14c8293034a07c42df84990d4a1d9a2eac3b3072600cc181871f0e361b4c2dc809500b2291a06ac0d503d247922e9c0010e361c743b385691fde119a00dc01b0022033a2e8c555086e00222e5c83d0329171629c80b31d2116a617684c5026e196418e45a78d0249522cfc6ef0dd204ca214c469078a151c325842f019630dc214917e8b3b192c5fb459b886e38c22ccc23d0526458438882648b1708f405f80eb282515c62a8875d07c61d320c0c3a303021a7a2b6c3cf0abf0e7c29d84808a1f14fc26bc4df2659123626f831a84bf0efc39c41f78aa214fc3a6848d0e9d018633d8675026500d601a806115e207da12cc25904be0e6a26ac5dd0d8a04ca257d2d524dd12362f191870c2604e2244c6130bca04ca241c54b085911ee3d18857086510c629d8e910862017a21ac41f018e126a219c5f1109e10c6055861f0b5510b61ed87af226226cc3a280d90cb2212a1c6d14500410276028830b085616fc39e401980320272163c019058d0cc600c8488862b006475743138032245a187c0191cf90bfe00c885085e7006470b42ef8032157a16cc019252904a600c812885ab006417f42d3803249da15dc019155909be00c8e2484ab00646fd40e78032039a129c01914ad08c600c8dea840b006430d41f58032204204dc019013507c600c825283cf00649fa41df8032199a0eec019289d074e00c9454839f00649cc41bd803249020d2c0192465068e00c8482827300648ee413380321662016c019005902e61d9850e80df1d9c015406780fe069419d919c806f257c158894c801b01349cd4001801a00dc000806f006e0004033800d038e26e42df82f280cf) (ReplayFast.packedGroup 6 0x1a0c3c6812d029a038404a828120b2056481940e187be0384470418383060fac21883cb04fa268a218c385078619046a2430f870a0f0c15a803708620f8c1874431870a0f0c15a818287970ac4154894c873b007c01281a101e90c3e18281b2830700dc0dc40cd8752115201bc30f03060334182803707da0f941f582b1193e27d40e888f286fb10dc2574281838e430487f8ffb209a0a04470813b129509f6152895e806f060c15283f3006d060e06681af019a0f1413e8183060a268c0d588e7055225341f683e5134e07444bf427d819a0f140e481c504ca09f2066c0cd061f4e541c24301879e0f2c4b2420b8aa21d3a066c0cd04160c020ccc017004a0c041878198819b1d7c1808017004a0334187c623019d0c060e481c5058e14940cc42c7839207141dc8265008106360ba871b0c35060e3af8598825b072c0e283bb060102264e5806389322754465839d13aa018c04488ca80c7232c240834d00c6232c1d18585002e00a42cb812d0da623ac36d843280c7232c03186df0306276415a82c70319060e1a6869f0ff61dd44ea8899069a1a8c5e583bb1269018e4ea88cb073a232c4ea8183079e0f340318585002e00a42cb81cb038a04b436988eb0db60c240c682c70d4a3002163c7590e65060e1a683a307ea16443fd86cb0eea3a3408f839d0db610c40c1419fa83a15aa0c1c9bd071624d2031c18313aa018c465839d069a0e8c0e581c5033e1bcc0c682b509ce0fd42c887fb0d961dd41948308833f0d342c685970df20d9448f86a3031b0eec0cf41838b1a16142cb82c70df20df4369834d0b7e0d942df88cb0746005c014812d0db60c3c3fc87fb22621dd44ec83cf27e6142c0c180ab13aa017c30f85670ad24d940c645bf919612061ce89d486fb161400b80290b2e0df436a812b0b7e19dc81a437d80c61534424834d11960e8c00b802925b60d9409686db061e1fe43fd913113b24fcc285818c861f232c34f891e831b1dd40c1818d11310b1e03183f3002e00a4379836d25b604b436d830f1131063605880b3126102261dd86b880c7184446589e100c60ad474a866701120eec4bb82b1110d0226465861113c2018c333819e80c7018c3ac865506c2018c1d181cb038a022416388e1079616440c683f4858f0e8c0e581c5079a51cc2c8818d8ff61b2c3ba8e8d023e0df472140638052007c0a783f3031a02241a682c700c5022629d83a30d5a218c3938089079a12044b846ad87461e0c3d694731d1a0494471418d839207140c685f101560d848ab86ac831b00a400f814f07e6071c3d68863109e1b841a68c870d720eec0c646e18f5a218c427861f0392071489786ad8d5a0f3437046ad87460fd43fd88590d591b8647982ad11bd0e761ce85bf1c151b6e0e581c50f891ae60e581c506070c0c16083008d5b24e440089dc8d470f3c1d181cb038a14ec2c88d490301184646586a30b2e163437b81c70d5a0d3430883468d5b27844f183cf0746072c0e2853b0b22060436586cd023e25c418483bb12720aac44f46a5855622c2351c8cb0746072c0e286a513f2263c35183c90d5216443fd86cb0d9a1dd44bd8e8d023e0c241dd8947179622c2352c3a3039607141e786a50d3e1fec3ba885913c2017c2c88e8d0be2456c30f86cb023e02ac4b883090b560eec4e180b712711a961ab89828d470d5c4c745ef8aa217ba333c7590d7119562a8942e8c9f1fe43d791310ae917de1d28d3f0e4d0e661d2835d07321fda2f7c759109106360c683550db516468c783f4856b05d415a45759366399ca0a456189061fe2273c3cd0792239224cc385113110cea3987fb0eea216449a83cd112626f421989d488b302c40be43a78ba213d21c2c27d061f0aac49a42f588be08a422e42b58e3a0fbc8b1427d8082265a13dc3ed049b071c0e48aaa8473151c17a41998332067e2fb887d055a22a20ccc88b13460abc49440638932018a0c6c92906aa249a031c96706b625fa020c04107be0f8c0c6859700820f8c1ee858d0df2067c03183df07c20f1c0e3801f005208e41b4814d11ba152c48286e50276411413b8279033108e602083df0472241412688fe8473302c03186a300820f8c2c683df07c2164c00b801f004a03d4049860108a6116c2b0419f80820f7c1ee89270472252a031c04107c2018c1ef88e111be0a8443a406380c601041f183df031b251c4b282a11161018e031804107be067c0c6424d854221e20cfc04107ba0f1c0cf892704730a84444419f833e0a8436b8924833f1c640b8888710fa1b9413e418d92420f741ef894b12921c640b8813b031a1ec46c8418d87ba0f7c4a58351057e0e9c1e387df14e61dea070c94907ba0f7c4a583e1003e00a40a6813b06a20fdc826409584f609e47f840638d9619dc02d893b0cee0104365805b07be0f741f183e113da23bc4c2895b00c625ca044c6cd11c5018e1d381710a9608e43fa4041833e06341c28063008202242c285970e361b542c98017004a000407080cd012a187c3278c590aea139c46284591dfa041c6d340e1831a0e1438d867700c60e142c28597031a1c6c36a8593038a3984798824d049e0ffc6d38f1b030a02b40708377120d067e0c6871b13a902262c285970e361b5438e865500023cc43b383ff061e21e2020c063070a16142cb818d0e361b5400b80250112))) (q (ReplayFast.packedGroup 6 0x1fec1b08158885b0e94a3987f913b610b44df4159874a51ca013c71702e21024203853b07621fcc3f887a30ff2215c3d88e8d14c61c9c8f686cb004e12840ac9473133112866c88195079a26a2013c11f02b636444be802713211226244889b0eb2126615889d089131d744cc41f7886e137c26b9193100a14640fb44878a7a149a240c4ef00c1112e2f289be886b18944274433886e16a2218c1850cd204c2073c0e7034d0fc602c8a6c879708f41bf82c904ce4584027802c84ff0f940fd829504fe0e3c1a68274875f1ebc898827c85c3298c85582e0873b101c20487f0870b136c93c437b873e049476e817c86ef01f492341ed809a07b2198c3e506ce50b2197c4db0db90c8e2c38c6c862b0ac451341878a9e136c0c3431398d60494568430f8c261912012c5b90c2a04ca003c00700490c16003848880c3001c0304301800e167a00bc007002d058e003816285e7001c3b742ef800e1dda00cc00700310b76003833085b3001c71542d5800e0c5204ac00701290b4e00382f28577001c6f042b5800e0bba148c00705b104a600381288503001c16a40af800e02ba13dc007057509be003826e84ab001c12a40e7800e039a096c0070259079e00381e683bf001c0ef41dd800e07720e9c00703a5073e00381ce8347001c0d14139800e04e2099c007026500b6003802c84ef4b6439c400789320924003426387762bfa12cc1372471082e1f6820a849b0fac031423f83b22a12118c1fd01e20a5a114d3231ba5027e2a1873c809308cc024822c80cb0cec19a839a801f019404f800e840b0b24a1041c9810607220fbd22d10b614020fac3c51afd047619783230239078601982588397151421a41c9806640f20e3c1cb09a9071602393b2836f0ed439841a58b6649a2014c3890051066631b8d42831b0d4c435412d952207d2057c55505a5025615d831281130e7c4ba404187a61b5a01fc3dd176500de1e9837a80630f0c11f4029872e08c2012c5570b3e1d32010c2cb0d91007e11e8486802f1d540fb40078932164c2c681c70392072c0108007076a351430f80030062005c01b864100c61a0c1fc8883073a025480182772191005e1da8d45002e009400f81af12b5007e00f81e10b0a165c0d781a90cc61b5445288ef0cc2036c6ee401f8c3e000c018801f005206bc0d4814d0cc6256c4c288ef0276071c45289ed01b60c7413c8fd4804b0ed46a281c9038a099400b80cb0c3e000c018803f011207240e283b504ca032c0e3802503521e34331812d07ee0ffc0208e8f04ee3792044c94b12ca07440d488e0807f072c0e2802506c6386a018c1c903961c741f1839a802f005c4b180af115a0aa44f84017839207141da82650156351430f8579118221c405782a911a1001e24c80071a8a0f0c1e08089132d001e0108499000e00fc1e3818d038a187c0e38017003e1904321803112c6254c1d285370e52218c482878307ea0d342b1822a8063071c00b801f038a0a94456889510f20e9429b87290062218c3c183f5069a024c115403f807e06360c6895f0796220a0c6c2a5054e22a2031c71b13cd00fe30f86410c8600fc4a982a5112900fe00181c9039600fc1cd83c100c503860598578807f1c7400083010062258c1d285370e52241443186010f062d2c1bb4031854a22b443c83a50a6e1804394837710c60d3469d40078c3e000c01084990b2616140e38017003e0714012894d031a02ac1318199134a15e407088c7132a1934342890b036e024c30081a522c61c744d3878d0062196413c865d000e3a3c7228e7b1fa61aac73792e31ac100c60e380311d1e1a747414031929a071413b80311cd237947898e151e5a12f42d1803f1dde422c9014031929a007c012869d006203d40d5899e834b2534445890b002e007c0db80930c020ddc014839d034a0fa415a897f029a239c0dc813b01b61d647ec41a5929a242c29b89a7133e06ac47383f10f3a0d943d890f712d1066601b888a831b187c24c81c9038a09941e183c107762694463820512d1038605580cb0af2231a010c021093206340bd899704e2071c00b81c9038a1a1c07083b508fa160c132924508e6125425e81c7038a06641488e45089639ba0ccce5108963ada0c6c2dd0932071c0e481c5031a0f7c34380e1076a11f438e858304ca164c2c281c70ce603cc32680cb0349063601084990b2616140e380170392007c0e288c70782351413280cb0c9a09ec4d38199121606dc114809309c24dd434e8297052a354406c83eb11ce230c4cd86df0aaa06320dbc1c7038a08bc30089928333005c00f81b70ac6242a010c49906c20fcc0e2802102f609341e183af03310936010817b0111018e03181ba8043164c2c281c9038a0b7446583c11a8a0994065864d049a164c2c282dd11960f046a281c9038a0994065864d04f6187c1f283eb00420a041d289f903a2262a010c8f711d2239401085371c521fea16ec03710e20c141f283ed07d6222445881d110e90b1e1f6839a8503071ca39827f0ff6271c4fc88590a6e0b7213fc64f28e509f644689b2836b1b9413f418d803e00a421b91830a5212820c1c5391d21010633d804081c30f7c33d4037806e1c6c1c283c301c2458c33d81b481c30c3c1c283c30b2616340e3801f005207140128183031a0fdc1fc83df07ba431c1638623073a) (q (ReplayFast.packedGroup 6 0x19d45828b550ce609fa30dc3a50556161e5eb80e51609104e5438587082516561558c088b0f03cc15882ab0cea22fc5aa441384162a1c2c381ab0cee0aac5f98bd706aa1712105ca870253195430d4009950e34441c58645082604a410583f3001206c411e8e8501e61dcc27bc2b1175900265438d1107161914209812904160fcc0d884f71a221914209855302ea14f426d8469010203cc42280090cca0464299871f0522192420e93bc89ef0e2c6888645082604a4543820b07e606c4688864509ee104a2c3c3cf079232aa27bc0f310950b7638f91d4841706ac00f86ac82530fcc46781b107da154438e823d02e60f04065836f0736044c1058263059613dc09482dc89ef1924136805302610b760cc82dc84171a04105856909ed104e1c586a31a2219142ca8a8707e61ab40d88595082614dc6828b2f173636b435c4413878205cc11e8b331a2a1ae41f285871b5a104c42b86228d730e940728c9a8d5b0e941588d2b167e2eb40728dad194d165632a8a870d5a0ac46808ae3167e14dc05983cd0b291ab61f6823d02e61c741e0839b0d02418c3628da522e22c9c37e46a38c8a08f476c8d110c8a0e2c54381ab159a03cc1f5823d05620a4c6808d2b15c62eb40fd80b3079e329c1aa8182804f0ac4628400f804e003a322c645071519de1558ab48c8b311c1528a868c370ac433a438b8cee0e2c65f45efa5e2053a2dfcb05090630221c5cd11071619140d687d90eba11ec59984831a290f662d593ef23590e2e3228d110d461d941c5865507b2341474a8c7705e2325c0d681d1165d0f663518d110c8a0e2c5438e9d0f5a218c3b284e30ce64e1c359421f8c3e000c2d883b5036e08f492a86870c66087c2f08da902661c7c109438b871606b4597876505d234140e88e95192e0bc463b438b8eca2a1c74e87a30f5a1ebc43181ad05d20e2c2df84e307b116fe356861b0a760ed48ae82f10bde1e745d843d99d3a1eb443187a3226202cc5868b4322b60f6458a85790c3e0bc435985bf1ad1186e30d8cab18aa0f4c61246ad97821e7460446a38c8a33d45438c691a25191668886a30c8a1aae3b287d88c8b2a1c68886a315aa06b454c82e915ce14dc3b284e30d562aec1ef86730d6a1acc2d881d1158e0bc432288571086104a355c1ad15320ba4573854b07b614dc3b2879d0f621edc42c886d0e8a1964359861f0e520eac56082f103a22b1a351cae31a221a945438a990d462b9c8668abb03a22b1c73c8aa48d471a8c54346a5835a3442351c75d23260aa455d467b89be119a33bcd11035e32fa33ac2ab180919a61588c048cc70ac45434661854a314232fc2a9199519761aa8d848c9f03946548dad175d19163fb8ac08b230d8c2c8463f855e300a311c7f716e5186e3ce8f03184118565a08c53219a34a2308c1d1195117be3fb8c1a8b7f1b9458d43cb83ce0f2a2cfc547081d16661e1801685b70b6c8f643038776075416183028b2f19647604153822e01fc0a945938eba464a2c8c3b30586220424c458d835e1d9a13ac2c306ca09d22c3c23d07ca20a482a8d9d0b0608240f34585832206ca24cc7b110d222146c886df026e197a1f4c3e90de61262003c675000d159e1b1809a8ac713bc6ef4027804e27322abc43708d213648c045278ee200aa24cc55b093114962ac817309b211a42e88533039613c412a41a78ab207740d345158bba139e26a860481830304063802c89ab16cc2d881f4895f151423484d90ba2072c8c18079005a0184050883a894312ec28444998e9a1d443378770891b03642e84489878a151c04e823900aa037421585bb03e9112e3aa9192885b1d8c24744238c8616aa210c44301250cbe23484e90a7a18fc3af912b19aa1cd4028913e810311a429e81750a9e2114079884b065e19fc04084f90813000429944078a721272013c027135d100e21284230022370a1a4c3ed002d009e26f8027080e0d242168403084221da201c027080e0d24216853f0806154c0d5856b10e61d7c204442d91f206ac46b4349880e009c1a4887711f2108629f84d70806009c3af84208693226c2a9842d0a7e0c6c2b5875f08060d244ed83cf08661fe44e4913108d217448c1819b0cb246d43364349937e0d244e8442d880e275a1a4c4cf0691102615888d2880f226c20389c9081210b40d588cc885b100c2a6802711fa22dc2a0856b0eb2108615888f48813100c44d8407004e23b44ed81750e3a3a54155896d126e10243fd87751d4226fc2f7849888130a94354895910522602176c4371c62373c17684ef09e21a843e8827b08420952203c4030812101c2d284330166112a203c027080d1026013853b080f23340d588ec880726640d688ed004f137c0138409080614fc18d89a90ec6135a201c027091a10b21a4c403080e3a8429c8348885b1024013853f09ae1d7c4fb82b11165102620484df085a2282219c3610d3d1026013853f09be135c3b1875f085a267415889de804f137c01389c883ef150426b4027804e275c38b854d0ad6146429a84371c6204dc0fb83db0a9610220fbc02713b615340fb440982e2102420385150f720652216c54b07b60e7621980d9032e230c3db86df10da371c26f8437262e460a013c9d70912009c2a589da804f12241ce81af004e23321cec489133205c438b84a1073a14dc1b0842c8943) (ReplayFast.packedGroup 6 0x2f7a40ecdbf186108ee158823b05562f1240dd39f0cc3011433047898aaa443a1e5c23d079510563c484148ef7000c3bd8ed09033188440c8e308e4b012c21541458e4a051240bc12f0dd2205a40cc6211921205e32b9229206920562df818528411e5621b8fe7086e155474c87ed25aa1e52171c58305c5105e1b780cb082d1fce7b981031e890c9e37686f5064d1a0e3f9850487c7184c2ed869b0d05001e1f1800690272bb408481011e91104628284ff24e6104239bd4430e6d20462aa84b70e990f2e10383cb0e0e0e6a406c1e30ecd058e23e820702c51c2611e83b50e11202e03c919e8247000c091877b8c3e2a721e5c2cb04120f2a193c3270ef5105638e84148cef3e440a081a708e219da403c43d0bba1412401cff301f23eaa400c69d217518362c0860c8feb3fcc07e8f5e8fe713bc37c47f1871e09041a286ed0265188e2aa8eed0de6188c030402189de0082042c2010296023421f80848fdb10dc91647db88be119402887d78bfe10aa3e7c5bf030a08160a182048f97155426284c3262e11bc3e540218dda00823e6c22f1ea646823e5c5e3247d0536939801b02991f2628284ef24991c268be870904cd053640b814c8f8f3c8c7858f668f8b01ec03882328f8708f41da938922f91efe2be8fda8a5b14b43c447bd8d2a444c34791188d2b1a2c34a91148f7705dc8d947b983aa379c8ac47b78c42495c28247a58f4a3d240818f7a8f4b03f407c8f3e82bb06140ae47958c321a0a3c9d25b00f2110c282441784ca16f420b47918faa315c09845bd84d616f4132478fa3ee1d2a3c5c2dd0c6d1e262958db107351dfe2979183000102a601685bf015110862cd84211c611dee72b81328eef0afc09289ea8ee30674338476f8bca46723a8c141059d1d3e22e804b08c91d3637e826e84f709ec22087108e8b10dc6e7473585620a945b44733a68209a2394c3c30a3213bc39c861b230d093611e824c8e2311a426e84c08bfb17f43584709809e4912380c4e1086e155409a81dd01d236ca25cc25509711bf60bb92868ddf1b6435f84fe897312e4061802c8dd3280c0928a5e8dc7119422f86e18b6a10aa163c71d047a0b1a24dc49b06dd14962a285248dbb01e48ce449b8a8a032c234849a8dab0d8436a46db8296050c01646d783aa44ba36ac35906be317a369c35916ed1ae62be85dd0856118a31fc2c3069518de3248637026512e631f802c8937126c25c849e8d5b10f42fc845c8d4b00cc85746a3837a018a33bc14703ba06f4054467584aa13c425d8e308823146427884108cd3474c023846281cf0fac0734663a09a057c7b3463f837a4e0a2d7c23d0c7d00d62d780348cc3011c11c465f826200b405f82388c9f0aa45af464589de1b2231fc3c110b918c62238e308c4713bc937434f873e0d3a2dfc0bf0b7d186e32386d88c2b0b24031461180ee2f5204ac1e7047e0252176c43708c505160de839a826b1384176412b950e009c00487630ec2348c31f802707fe184404d823d07f200243ab876309ee0ee438d8a870366109c1cd812b05ba18545d5412b99060d7c57081250df632940a29021026a044c217812b19fe01340598fb08c2b223c9118d508c23009c00487630ec22a1c69182a9189d0c1e3b6930f060d179600e8011026116961238013026115be011811327ad13de013844b835e34421c5d1a327790bce3af856e804f00242d2802702a71d7c29f85d2804f17943088153167e009c2d280090e362a1c27b8d2b09061fe469b8c85077e112c57186610d3e1aa41a68ca705e60e2a27bc4db0635112e214838a804f17942d280090e362a1c013844b0c2234ac68083cf09ee2b8c2e2838b069a0d741ab83c3190a0bcc65344f78c2200242d28027089634ac54381ab167e13dc1c58dad03a2329a308c6630bcb054c5908027150e1694004838b07860d2466784f71b5a07446474153804e0fac0ba80090e362a1c42280f309ee0e2c1e1823d07361dcc0a98292804f009c54345a5999216940dc8a870bca3c9c1558c028bcb2a1c1528c4e850311a48fb82808333066409945bf818a00b22d2ca8719920ac469145958c8e18d40994127824e1aa22c3cccf0dca323a209c3e528090e2e209838a89ef13dc5c1412982523022274c3370d8a1bf2209c2ab055e332a1c5c66917b5009e1c5802718550e2e152865e843f16048f1421984324912094c6e517ad00265438d11001204a410f8d290716314c32a8d2d082633341558c07003e2b941d18e850c9e2d02209c21f0d5634a21c5c21f1a5213a415282a1199a301c5d787650c861adc3008cea843f0ac41548ccd18a606b45a08593071634b2105c67309c61acc10f86b4825300246888a87025233341058b4105620aac1528d29180e314c5d786551a5a36b4308420b80122a1c0948ccd1a06344415882a51a52314c32a81ab1a5a2b9405985390b4904a60048d11150e1a945a081291a5a082c1c5cbaf1cf21842105cb4118a618541508765180e2ebc1da915d0c2104a6688875d232634443ae83e300122a1c62982a91c8634a2004cd1107162a1c32280090416165409482ab074a30242c384130b7e1fe22cacd1104160024322838b150e233c1558c0903562ad42f2843288270f3c31882ab179e2c1413a8b5484172a1c1c580091a22191410585950826186c1d282b10556))))) (q (q (q (ReplayFast.packedGroup 6 0x13843f74607a24e2a241d484550f4e1e840928559099a181c0dd8761077204248cd834d02d604dc3168641886e0e72316cbe9054230e2303c84503761cc43398d550ec21a0a193ca8904220dd40dd926d0ec20ee48ae825684230c9c68c81bb076a00e43b0864109a6466c39b8210864f06ec5448ad9075211543d387e100720c9c6578b310d490c9e1d484550f4e1f843b084d30d961a9464e42119e4e0f840ba880902924574077855d0c0e084419341e983aa099c31681e9037909e685f827921f519763b587428c172574517413f82de0d4415f865d14c5003e1d8813f0a961c6400746058c0a3b243054689a1ba1a24879869321d51a2686e86890d1a43a2344c68921b9217e824815f1ebd1ef6324841d10bd1b4e1b086d2827f152c09f4425a19e437c23b8fac813f4fbc212913f013d1e6e1e7886e8e6713c409847078eba201212fc53f04bd18be0c885d68c5730ec1528cb88c4b2dbc399400f82de189400742ef89be0bba287c75f0a1d0b16092916505890e2e26d853d071616aa314cf8502ce3eb2313c57d2441183e29e93bc8b4b16940b481671e9516967aa816520090e0e3cd83830c52189a1c1c62b1a1900ee0bb826f0006187c0b98175002200ec1c1860f15390e560e88a22870700ec38383950706000c30f8a368adf0edc2a38761230e18bc2b7823915f21ef22b7c3b70a8e1d848c3862f0e360fdc2b785a50f7b0fdc1db85470ec21ce48c385b902e609dc36c47a98dca346a3cbc0411a350fc61508c0e858b0afc0928d7483830d841af83f118cd065e2da85bb0d6d00e602c8a88801f0ec421a82c50af2215c01c87af0382065400781968d2b1a543de86910d32447a390c37f22a106fe95381be88b30eb422c439d8a0219ac6e742ef8a960e720ebc1d71aa20bbc390879707821ea20ebc00903ae1e5c07887ce8b1b16343b441d78f2e075c3d4c3b5092f03cc0d842ef8ce635420ebc797014208f40eb81e704ce013c06741e78c3e18f400181e683af35443cb81fb047a028400d8865248a125c17781d7255616c41174721847a1ea48b045b78b624aaa205c71f0e4204ca128c5b728d5093e205824f04a23e4a446cb130d9a2ce2386c88d144243b43869122911b1b2c3828a210e2643ba3a1c6570e851fd63fa810102123d12445cba70d9a2dc2118c2090ce6138c07882311ab922261558be490d3153c29944bf897e00aa0f2c35303c91dfe23492e8879705cc339877e84130f040b9820883cf08f41f282dd03be079a104c58b0ce6079e11e83e505ba45c410483cb03ce099a3bfc5551ca603c438884dd0a8a11a43bf86fd088214cc06084ef10d1221e1538a6a91071a041f68eb490fb21f454582ab17f921f61588879855a290a3c5c23d076a45f4768878a90ef407c1ff903490571554318867f0a012076339882a8fe301cc0a74607871e181a274cbc71039089611284e88e630ee4398461582ee1852126c17504991ee608d87b8886310c4097467582ea19d2250c555094119a6334813087130e243f844e9871e13a2183c3c3060d15be0bb856e8d7317a435c42778e3e09da202c471080921d635387aa904b10ec26146278c4e343a3c4c4690f111e6e4128bf88e9b19cc8c147318ec21cc217ec2fd0f3518ce2aa84690e9904b611e86d70c6604b2439c2ab16b1076e0ed8f8885ff37dc17f48718bf217fc099486d847a3b82416c1ff0bf208ca341c82d0d69156e3a791a88a031a0c28044a78766129a121c2432705132638e855b099121ae23484dd0aaa1c44227844110d3074c22b485d814200b23efc4371d7a1b8423247c3876a45723dcc6c7059d0126116804914a90116022926a8edb38b474447439662440a2f1c5e302ce05a47a845e3a03a05947b045b3822248d21a5c5e302650c9e1a585b3064d09f643487b104f91b3e26a920e831b06343a1461d9af60df22b1d1ed05b61ec438287df0d49090636785628387090430e401980aa00620e0c1c103860cf2263c3bf002d0dde1bb84c6858307548ac87b905821db2357c2bf07aa1aba32ec6af0f45018e02d89610b721d8c1dc853f0e360f7c11e81b70ef6018c13b81af05ce165414886870cba07fc167801510ca1f0a428c4df1d79049e3728126909b140428284ef249a47fa303c60705c9211e1e186470b661cf2421c3c30c8e08fa30ac23d07ca1852410c17307820b1a3fec7970b5e09ba1a7c34f0ffa2082420cad3024a31d211dc2d3031d05b611d816c903f0eec5f347738f7604c232ed2550d0e1c241048594879b0f3432e44fb81e61dda253c3690e61002e2aa8367001612a4258853309f60cc2005c1fb0ee6002c0fd8555052e37cc25391cc879700cc1e547778ce63572144c555086e0a2474c462b8c5634d2144c289225a359212cc43704b1105e6488e3084b344c43d785551d9a3644442852904b10dee1e08416815306f4054435b86b60dea11dc23b103d1a5634b86948bfb18f42fe4007800e5022352c3a90eed0be617c86a484171d9410547b3866a1eca41fc723001120f622693a0906f01c49894797847a1dca0e4ca17039112962aa84a4836b0f440da45a18b4242b22e5c3cd0b951e562a78796821f3a643ca85e306f9003e087800e906b0d5434f4833a1521d3a415c4e11d31209660886251825207e40f8c2f055e2eea40fc2a90542) (q (ReplayFast.packedGroup 6 0xb2e6f186a4858b2c1c0d48ab285332c5c0d48ac2816f02dc0209085166902de0bd81b3016e013c60140b7816e042e0278c82816f345c76a817b016e034c092810a8083345c9458039053232740208c7a85330ba46588a9300b21e5c645427b87a605c419e8237064109e61c7926284d7102c129425d97a2143463c422d8d421d9a108c35f16e907e62a48bf483df07bc3b2875d1a6907be699875b1a5d07763228b91029d076e29e846910d103360278026816f2b5c54180b7140902c612480cd140202c456741d983b205940ad8f3883b33df40af8f36834329d44448cb4802f005c0d0819d0c6106860d08016804b13c47184017802e3b04027802509c6137c0d6831e802f005c027802503b2066c1c084e3035a076a0ecc04f004a138c0d681d883b70a640b641d9908a05b206bc7872069005e06b8016838331f40928ada819b033450040d7804a013c2b480d6802f07040cd85590996052400b8397009e00940ba8565094a18342378569035606b427184df030e07648c386511d820c7a0ecca7515a2336c6708c6919c5073656286e515bd07066e7804f035a211426f8530837f0aa41588c2882731a3c81740178ab2005c295852f0996066c718402f8cae04bc3749229203d005e02781ab02ea0e6c2ac81bf033605ac6e785050ef21b1400b82cf025e0cb40da4017837e066c0278dcf0aca19d40ba839b0a0a1b1427184df02d6035c07980ef035a005c0c38be70f6e070409c86c50df21efc0174139839a04e45bf41cda25214120e0c2fd05ce06d20dfc04f035a005c0ba839b030e156440484cb098a111c7c88471262e15a426f84e30282051c01683390d8a035c14c88190df21efc2ee802f168a499409c80990f4a289a09cc1db226d00be171816c802f013c2ac853f002e03cc14e84cb098a111c237856909fe17ac09c4017802e0096262819b1b9d005e0278025002e09240ba8d9d17ce14fc1cd85590ad2097c8c38f9f05fa0b9c17585950c6a171c0df84cb088e3e442389317103207740e3802f0382073486b90eb217a09747fa41cda1b6482440791b90e763f7482e825d20f107060b38715205a3f4480b825d204d06fe0cd81b5836a05840b39008836b408c0ad904c802f2f9c02780170a7e061c2ac81b5037e15a412f91870da207e4328850103360c3a0dfc04f0a7e061c2ac8175098a1304896819b0a5205ac25091870c1a19420dac04f0a7e1564179413f8ebe15aa012c04f0a7e05d41cd8559027e06d40df84e30ebe130439c918704ee00920dfc04f035a05b20ddc6e9019a21020dac04f0ab214fc0ba81a7036a052419c852d09fd06d60b5804e834f1ce48c382770c3504fe027853f0b12510c39c813f02d715a46e7413f82921d42036c3c110f5013e02781a903822a2401c806d027e0fa42938b310cae0db43378cdf2752214c13c8c48827f337c027813f0912151c1e2806d07de00e40ba843702d605240a08147034e06d420a84630cd219840c780a3005906d621b847103ba198423141a7809e06a40cd91270a8e2a2466084d5034e11bc18090631bdd069e38e855902ea14cc24084ca82d7013c0369127151206a466088451bdd01b6544804f03520ae4036813f091205ac66f417d845a0cdc7d0416b89c210dc0278547078a3af422e86610c024a5c8d481470ce101b6544804f03520ae40e080390ed62cc432b865d06da0dcc186814920b6337c34284370c024444892806d266217340df90cb042e42e209fc04f035200e466f85250e361bfc59881ee809f00e463d80390376013c391835f0d9a04bc3c2865710ed030e31d827b03a5013e56c804f19ee06ec09f8d1907c200e40ba871b0a8610bc32587890b8209a406480c303ba19d40d3413f951204fc0588bfa827f2fec54482af027e345c5448e8524363b540dd413f875a05bc027803919f2342463c812502fa1e8c8938d0b0e3200e463c8a8905560a8465e8c4106ea1cc464c834d0d5d013e544803908e604fc015804f01a603340b581bb07fe06d4157905f18f906d6544813f009e11cc06980cd02d606ec01583ff0072417c5e8416b809e04fc5748ab3055e2a22066c0b3016a2aca027ca89027e0844027816b039a03cc0dd8a8900561d5c1af8c49231a121415f83a9019a1e8c0da8bd8839b2a2409f802b0422013c0b581cd03b2033429c87a70fc206ec1f087571f2204dc8c686a50e0a0b841e890b083b3349454441cd87861c6c01c855907d608f4296831724de337a0b5c02b195e2bac69783510752049406680b3058a1e9c0e687a10562334c1f081d91f220ffc09b816b010e2ed4115806f0b4e214a0ecc0f31f29013e09f8a8906ea3e6c40480ef03762a2401583fd02920dd41f3817503b20b2c027859508821d1a0ecc71b07fe0ff4239839b06820d1426886ed0dea16541c481d904d21f7432d85ff19bd013e1c782c904ce09ac027825484232a2409f8039191231f410883750e5d08465448039005631940dd875719160f541ac86e50ea621140799255049a04dc32c82bd24a21d0209fc03918f62a248df8ad902de0ea422a80b30f460844193813f195e334c60682bf058a0ba471c413f88e62a2406983a908aa1e9c3d085390166181c893812515120ea4316884501e606ec39893a9026e0d340b580fd19de32546bc83d5027d18b654480390c5a) (ReplayFast.packedGroup 6 0x3dca0b7c465000d054e2128fa908ea3eaa09cc461000d04b61c68576824f0ef411d40e587f20ff41cd40b187aa0632003c0070161035e27184c4800f337c0d68a7519be049c3b1800701ae0394568831302fe116466d848f17c9049e00380d701ca2b4418780d701ca2b447388ce2800f2c8c66f80070346339466f876303a205ba003cb2301ca2b4406b8ce31d1a047c1d98cdf000e324c16183630b221fa42b88ce4800f07440728ad101ae338c2f880ab19be339453a8e9d19b614f43ae8009000e136c41d40d799be04b409c8cdf0346035c3d191310f5e049c0a98c731366364444294151e06036409b86df0cb2324c7e58b6c82a7337c09c81a30f4644c43ba8ce5110a12643728c92824f337c09c81a30eea054c0938ce482df0bc464941538272337c0d180d70eea31cc13e8c148273337c09c875d02a504e60a98cdf14ea04e459187a30f5e0d4c2c98c3482a704e406b877519ca2c8c0938c6a827306b466f40d781ae1e9c3f08cdf01ca2b4409c8ceb00b61b2c0a986a51925054e06b8cdf0f4e04e467581a319da016c36581ad164a0f6c1ee871901ca2b441d487e10f4605bc092835f05be0de43b68367171d04e63d6886301ca456c56840d783061eb443187a32262337c0728ad101ae1d743b1915b19e233cc09c8c93035a2cac4429415282e1b7c32c8c3d06622e5209cc7af02a6337a06bccdf0f4e1f8406b8c9301ca2b4435286cb0d9a016c67140d799be06b45918cdf05a21c1c0c187a319ca3384072812f19be0c4c09c865701ad04e6898941512c2016ca2185b90c0604e20c1c0e515a23b1467182d101ca04bc66f83130eca4e5476a832082a73c0c0d68b2a825b06b4591412783a2049a072c0e519bd049e24c8c9281cb06bc058ccb514ea02c41528c34816329d41cb80b10caa0ac467040b199ca29d4155839701ca2b4405881270305039653a8127055603941528bbc81cb02c4093827514ea0f3c1558b01032a2fac7428be30ada17141918354816302c453a82a5024e0c7a058c0b1024e455409680e51926049c0ca8beb0ce602c48aa827f169d04b61558a74824f054c53a80b1034231c40968b2b03e22b441528c3d024e0d420f8c1a1016204b4595815318e200040b981f1187a20a418c41f1854a29d2096c0b1034205d40a98c71032a33c453a82a5187a2e541f5812c83430e5c0f88ad10342032c16b8df707b10b5e0f88ad10342054c53a819518de007c1528c1483430b5c0f88ad106ba068216bc39703e22b441d2815306060b5c649430382a629d41248195054a0cf216bc0e503562c420f8c1f1192620d453a87fb0eea0cdc3fd85d9072d07c653a839705ae0c0c1dd82c308661fec3ba88590be23a3442790830156047c30f86cb06120cdc9a081f086070c0c0a98b6c86070a7c21987fb10b2492c84142d782a6065463e8b93053f0d94181415382a60a7c5688b23073e29d40ca854b054a0f3461a8c930412338214fc3f30bae054e0a982758162338a0a9c397079e06ac2af8ad0816306541cb80b10742054c5459395147d054e05883a315a20e5c1d0819502a609d40d58b2884eb0e5c9ca818383562c020a9c0b107462b441cb8173073e0e8438d819503a20a946498153272a2f245de8275169d054e5f58c7d105230ea058c195079e02c40a98a7b1652152c0e882a5192630ec1b083f50b961e6c47887f9026e1b7c32c87af188603647e58b9282a7054c1cb40b1872e06ac0ba83cf15a20a7c16b80b106c2060c66d42d7872e2b4438d8195079e0fcc9ca8a7b19f218ac2e2834506ae20a4649429f872e14fc0ca84db0102027c1978c3b053e2faa04fc64b0786027c9b24195862a065418b8ad105ae0e5c15891770102285216bc381075a1e8c3fc885705620ab47368a7d147e0d342f88e8d210602ac16b832c875b120c1cb4381872e15848bb82b1055a39b451f83c30c9636b411e826703aa31821aec1ab072d0d561aa8c92865b0b0452e4195879e06541968c9306ae1b9418b8ad107461aa43cd87f90ff6142c8988775066e3a4484f8741142a02c42cb8a4e862f0e5c0d58195062d0cb68bb8195062e0fcc125c375004d06560e88c9322ee36b42a583cf07ca09d40fd832d07021fe43d7913104960654442838f1e0d0cb61ae832c872f339c02785ac83430f3c1d2836107ea1fe40d08c9303a22c8a0d0cb230f5e05cc00083f3136629d406d8c35105206821c4d035206e1c0c8174381a8e634dc1d08bc886a7036c1eb8193001204ec4028c9286a3324c000882902e608f440f932886470c8c1d18455054a00043d191310f5e0ac4091833d1052451c5a7865503f62fbc2ba8d5516010d161d184550eea1fec1e782b105560a9429c86a91926127419ecc6d18fa30545b68bc9272a075a19bcea119b50cb61568bc8862706bc18943278a3214820cfc54d033d0c860698f87016302c443f431f85562ef218cc1d119250c5e1588a14813f4ef4064809e861f05ec1898e8d18e10bf6048809900ee1172179c23d110500ae09580410d0a00aa11bc04f15c1079637283d50e320d4c15f91310fca079419e874106322c3c11b942285d71d7c20d40cd8f523272020c041016f03340dc40418082345c05b876105c502de02080b705c72d1c167c04f1a2102de01c8d17016e32742cf8ad9081e14d426986cb18f6))) (q (ReplayFast.packedGroup 6 0xbec003807900fa03b40b781b10196009c170854d100e1402189cd6d1709029606480c70de2029416f42d78da61334003817f05f6065494681a1033606e40a8927310a21b843d5417f8202041c16b817f2352011c7c0815b1f16066c79542d7906e4c4c03992b105ad0c3e3058b85047a261c0dc430986f6032c0ca42ff893606c207cc2fb1fe603e47d581b1030a406c8ed815b20910bf61878f5685f70dc436987f485f342a499342eb99161b3469942e587861cb417242e185be195437842a597020a945b2422d8e6a08b216fc2df055e0ac45a642df90e62e1a16acb8105622e92160c0d515110ace004812b091d00ae544883f00550a66193848a851f17242d0428789d60baa142c23b00aa0682140c1ad151109fe17e823a84ef1b9c6ff85ee8217042c14c425f886e019a10dd1210f2902e672d8bb680072cd410d8b1f04a62cdc3b2805b167206bc54b8af700062c0c74a8b1306d2075416080b90a22190c0f6425380b62ce459a821b163e06bc54b8af700062c0c50c8e9516260da404d825e80b72cd410d8b1f00062c0c50c8763272a123c031825f166d000e13f821b163e2bdc59a8b0b07be094c59c853f0772068c02d89610ec6457459d86cb0c3e16e425381af1632000c36c8b13152e0f5415f86a5081a09da129c21b163e2bdc5858a19166a1c8c1298b370eca06bc2538a97111a36da13fc2a11431094e59a821b163e094c50c421b9432086c1588b3684372cd410d8b3b143219541528b0a843709fc5968a1905560a9410d8b031616007c54b427f879e0d8457b8a19166a11cc2e28a9705560a945818b0b272a075c2d78b39163214dc2fb86cb111a08c42c581d505a9086e50c8b3505620aac1528b3716062c2c10d86551675097e1548b0a84a706bc5ad8a9684372cd410d939504bd086e59c83cf04a609fc5968b39079e0a044319083109e1b2c30f821b0b8a286210dc34d04362bda140c7830f5a1a7c2f8834d01560b0457b427f84be09fc3218b390156286415285f116162bdc3d6823d10c61b5c446908284ff108c59a425f966e0ac450c42538abe2c4a128c5b52071090e35e834a845b2e1c3278a24844b0f7c3c5421789d2292a10ac7490459030e2aa80c283cb418431241e1872208920afc16102bd072634d85b683331784128416784be00e208ac4c7007104361e9813b021a142c2b1410d85961c1417040b1a1aa1a4486c40838162142c289872703ca215a033c4df245a135a02bc23d076a0f7c1cd403d82ee076a011c02300ce015c2e18a89007a212c215406580421bb48fb852308da1b6a01ec0671512153c2e1805724a6285c9a084490ad6019401e82170bda07240418133021a3f843a484b323ee1c32086c5c30106219c0338a890a9e015c9298a17004600f410b81c909660a0415d870c8107219c0338a890a9e170c02b9253142e4d04011803d042e141c2c78619074e045408c81a080cb008c033803300ae170c032842b142e020c24a8243151200b42a782b309e60c14425406580ce2a242e180570856153c2e1805724a600cc50b9341089215ac0e4803d004607ec032828d050e141c041810d0f560a440ed86c709e6039433280e7036104360198c270fd60bfc48140a59d0a06c2032c44908561a5408640238046170c02b8033142e019c1478065050a219c23585ed026609bc27981db15110196011828b10ce00cc02b8a170b8617b424880f3097609bc279811b02ce094c48183b3077a06c2011d341086e00cc02b8a170b86072401e9341042e219c03280a50976141c041819900461df427a86bf0e190666016811503410296224853d092212f4052406590ce00cc02b8a17268211240e48065023212f418a81db0922029635886951a2d019602b8a170c42066419a821510ce019c0199341089200f410b8083039200b4052806503c2240c17d870c83c302840f0936b0a7a2a220d0c31704fd0666145833b0c41059e27984bd03310436358884b1a2d019e02b9341089200f410b85c30a0e020c0e4806702ce068408687f48343059c03380ab2682112401e82170b86141c42f81090611059e03393410892170c28382df0342059c0b492bf1e9d0b7e03393410892170c28382f902ce05840b482df257e0c3e0808f4285f30c3c033d341089200f410b85c30a0e03540338194823f047c0cac1951561019e9a084490b86141c033811f823e042408187e2823f059c7a781071e6d019e02b8a170b86141c9a08449023e019c0d08109020e058418940678336019c92e908f05f10c3e02b85c3061e10aa18bc1610b490c3e0418057014200b40198a17007a085c2e1850709260c3c0b083150b490c260198057142e4d04224803d042e170c28380830fea3cec050802d0856124c18a830904fd0c5608c84ba8627015c9a084490b86141c01e808303920c4c79b8f39033610dc8704313861e3d2c086c19b24b61eac086430f8142170c3c68309801a075453b43038316034a16fcf4f02023d0216bcfcd02b63f5a13fc5a502bf056c0af8f4c84fb181411d41a182d2068213ac27502b605947ab4275a00e057c7a7423b88ce001a0f8c479183906860b08f56832f0abc5ab410b80b2065c0858b16832f05ec2c2418d832e10aa094c6fb031a161c1558128832b04240818faa831b43940848f648307200c0bfc101020e) (q (ReplayFast.packedGroup 6 0x14ca14408b86ce001c043823f0296040c045925b24b207ec899408b823e138449e86530c5101be04380690016001c0d7805900f600e41db81a903ae315c21b808b047e052c832822924b616f4270862300dd022e0d4879080f70d9c0d4807b01960dbc3c8882d044901ee2a283b7035205cc1b3808b040a063c06080c700f650cc3e2408b8116014c01987330efd022e1b3822b03f61e42005c1af000e002c13984e10395002e0038069035e00e40b983ff0396138468b808b030a062c102823f029603f415782a90f9e2f0c0cb80c1127a194c6ea800a80d306bc00381890396138413983ff00d20614045c169047101a60d78163000e06240e584e11a2e021c01c81a902e608fc93980fd02060aa462484e104e60fe468b806910da065a034c4e104e601643b3906306721384139805901160854202806881170bb4045865a80d306940348b3100ae03447bb4189835e058c00380870352062411f92730fbe06a40d78163031208fc8de84f1101627949398007010e00e41db8173096212a427082731a2e0ffc2f181030d1609340c786290a3a015c329424da4de0f7c2aa817303164964299823d006601a435c865b1b9508fe00380870212068427082fa8313058c00381af086e155402c808700720edc0d48173030a062436e84110b364004294852b09e213bc8e987910cd2015c22f83df100e1e3c25884e1255a1be459887b5127a194c43883ff042243d2084c087021209d20e5c087058206140b280fd02123f3a0b1c1630352072c174800709ba155421b85570ce627941ce41cb88d215540b18545035e01640438039076e06a41398007086e13642ab87ab1d7a072c2ed8215083a102c20888110f2508e604380fd0fe5058e2e88006807300e40d78273063e151c1db80390e7206bc139805927fe16e436c86bf2886112c0b18723047245741ee84010ade19cc35a82c5250108e613986850081058e01c8547035e12fa01cc5470e3606a40b987630eae058c11f827107be0ae4126864700ae08f407880390b7e1854166811b022e0a4414a9047094204aa01cc039076e08e40898430847f1d8c3b08d1703520adc396823e856f151c1db873d05ca0c640d487630eae00e43b08d1707fe058c2a383b7063a063c92d82b700f608ac57d8bb7219a2d9a18ec0390f210c660d487630072058c3ea8c5700e2197a172c7610ec63db20b1c1a90ec61d8468b8163047f0aa411f4163849a191c3b187611a2e1d5c38d82a905ca058c0d4800285cb05cc62d8bb70b16495402b847d065e0b3414841638ec60edc0b182e507be162c92a847d047a1964148831d112e0c64197c5af03fa00b2172c1d11845058e3b1871b02c63122126c7630ec2345c3ab81a9055e3db40cb8b07181e39e495e417f835610dc2e880ef01e6066c0bf832d05ca16ac1c58051097104fe29f813e8063330429f832f049a331c3aa8030849b09346148cc1272a330c1548a6a849b330439f832f000e137c12680f3066232fc74c911b06f90cc61978375197d0cbe6608003065e331c1ed8cbf05de001a197ca6b19824e5466183c3069206fa196c4f109150c8e0bb802c85030c8c5458a7f086a215c3d7800f15120a045478a6500061d741e9813b03262a1c06c825f000d0c8e00782e9151d003e007832303a22992007c00f15162a243b2817b05e2205a007c00f06472a240d68002801f29fc1ed800e822b0fbc08a432187a615ea094c12917e90c7e27184e119bd0c6609d8b7c8043195c01042b5a4de0df427884ef01f209bc3c982b504721da2123c2471aca4cd218bc955185a1c92189c47919f10c3e05088a2861313b468b42fb87fe09ca179c5ff000d0b9626d860e85c312f409c422988be1f5c0b741f18a9a4c8c114848a82a710940f8815285bf1b5434442d786ca195a092cadd024a31fa162d26f0666166a015c04f005508de11b81b285734ffc15c81b9047f345c16b823f27fe2a2416f82af0eae345c0bd8a89058a303c73c819685bf4ffc3ab8d1710462a2216bc23f27fe2a247b682b98ec206e211fc1b918924ffc0fa83c502e619e411e80390e360f7c02b82e50d8208fc14888a70265020e37286cd0756020a151c50b17b908b60bb8900843708f41f288290ee505fe23484db230619b415187d882bb16ec392412990b2152208cc03f036503e608c891481db0f9411e867c807b2e041558b5305aa3c9c1524017802e001c26f830e802f005c07c82e101da0bec179822d0eb219bc33383710da6398c4f28195007a05746a640f98c160bcc5c240ed802e0b841798017045a1d6433786670435005e00380ed12ba08b40bf80171e5604a200bc17f01da08b44ae8007002e03e43b88026802f05fc07686f1000e03bc8d488371fbe009c13484370e9e0f8c00b417f81da08b44ae800705f6216c094c0270a9e190207ccf91201e4ecc21b82f90e9d03b607684fb130e08f416f40ed81da1b4c1b881b123ae03e416f87770ce603c40bf8129252e0f141de86571116438a094c6d306e2001c0ca812910a2155c12240f982fe06c41e0823d23ae1b4c1b880f901e24a5c0ca8f5f06124a340b2901a82ff1b4c1b8817f007903b615c84fb037102960c281a0807b00f426686d3032900f616b83130da60b5c15284cd021202946a782fb014203b4016803d062b13c401340ed899a) (ReplayFast.packedGroup 6 0x4440498b5106de135c26f843700ba1174300876880bb0c2c4338a8480b713dc01f85af08421ccc00583c116a213dc11e802b00b200fc2d787b909e220541378077105501661f68fa2807f002c015803500420f0411e854101324a5c44184d704621da201ac00b007e06ac015859d07820d2427b8035047a1c6c0b980210082245408b839b10860f1c005891502220db40b985410a9a1c6c07c85330cc201cc04983c116a2011c2b481370daa4e5415a86df00b612dc02e805900610176005843715162a3c05882ef061e28445098089141d016e0058437272a00c402c8a8f0b52016a02cc2b1193e0d3c63e404783ee002a020c00b035616741e0834909ee00d42a686610082206c9a6848b109a1ca2020c661011a002c32f8437065900d6005854d0cc20264795809100ee122c2808729100e122401a403f801600fc015802106da16741e083490a82009c0208047108e16bc1158059001615341e0925d16a209840fa910b0ddd0166005832d02620682023c00b272a15042a68041108e083427f848900ba1ca2020c489008d00fe2ce8489000e008401f843d004d00fe0058007005600841b683c106924e540d58541007e139c2d7858b09ae10ec428802d02a21bec05291610b2a1cb45c8403f801619ec003402b805600fc30a87fc807f002c015861507ca08f42ce93950782150401f805916a201b42df93b300f20a74367804080b3002c1f28173047a00ac01f859d272a0f042a081c500b2211c0d3848900bb15a413e4059807e0714015859d047a0f94020c00b078215040b981a7091215a411d403f801600841b9802b272a0f941e0823d0a8205cc1a38515007e19840d38569050900fe01583c10e3605cc10d800b005600841b9861507822d442df80ed00160f040528b5080570f04015836f03ae08f41f2803f03d6072414a403f80161504015836f03ae01b401f80ed012100fe015836f0082075c430800b078208f40d58b5106de02fc01f826680830104023c463000d010611e804107ca12b402e4041847a0f9409c820f052900fe0eb83e5047a03ec0f382950526010495584bd096216ec09c40358ad209fa015c173047a0f941e082dd0056075c6a8916f052100ae0058173047a0f941e082dd061a0084124803f018a014c0238055005609b48d6865706e61efc39593c7111642fc83d90d11ec643b42e78034809f46b4005403f80420dcc1f283c102e6086c92e8393068100e611e938922c100ae8b881df0c7a4582010c1af00172a24167802b016e06cc01c8afb176a02dc01f804f063e002c1db80210056095c3398059042201a406c8101052e362410392971ebe0ffc4094069816e00e4015805900422dd412b804f05d201a45db89b300121ec41e588590a1a2e72034c0b70072013c1748021181e26cc00487b1079604a201fc04f016e00ac17480b880570b3c05b804f05d2008402c806f07ba00ac1b3803f010a06cc005807b189219cc73c83cb03f650dc1758c0f1916342c034835f016a3ebc9418f6280f70b3c02780b700de021401f836707ba01ec174802104e2036c04183f1071e155446187d30dbe19641a18289048e423c101820108de2a82041c03f01b60f5c13882cf009e02dc037811903660edc213808502e20ba4015919907ba008402c82dd0106000407282bd010e1e743e987b10cb2022c04b8c0d12ae322204bc8590042016412e895703f1022e2a2886a810f02dc02782e91a35020e01f80db04e20b3c02780b700de02141b3807b05d2008404186590fa60fc2042c2cf0056002201fc2cf167a01641678b17007e1b341af806f009e02dc01f8021059e2c1c6db823700160d9c01583dd00b20a84587867303f650dc209806901d609e47b186db011e001a037cc9d009e0b3c05b82e900b211fc066806e80f70c7c02740698d761d2c14d403f859e0b8c015c0b7007206ca010c04f016e0ba405b802b059e06cc02783b5041201ec01f8367004213dc034800709c2180404187c5100101a602c80b70216013c01582cf06be06cc1b3800709c202143e78182804300ac02782cf036601ec1048c49063e036c04580690fa6196401084f680d3022c027807b000e180404380b7063e00ac16781b306ce0d7c0348183011a1f3c693408b809e01ec0038601016e00ac16781b304120c7c01f8367076a1f1485d869d010613da010c0b700560b3c0d98039009e01642fe8021015d021e02780b700560b3c0d980590412312406d831f00f60d9c64587d30cb213dc00380838aaa3a6421b86010f8a029a03dc04f016e00ac02c82cf036600e41048c4915fa01ec5ce8bb7075e215c5ba8549176901ee1678afa808348ac41b8264805702dc02782e9009e016401581b308fe2bf4066804f0d0a01040378b1d193232c429b80970fed01be0278685008202dc037803705b61f9c28590f680df020c5a4404f84e604ac0278003032206cc0dc827307fe0fe468b805900721d9c03d806f193a04ec18490630dbe021c1578c0d17a21c5c1d582bf05b609ec1514087a0c6016401c882106722cc432b904a80f701ec68b84ed00722034139400b801601ee01c800880df0d7c1ac8c6480d308d43fa81950f8a09847f1925a801706bc5d181af00b2001c0058069010e00e40d4836700f601bc04580c103f6315c2aa84370e66105a060c22b0466)))) (q (q (ReplayFast.packedGroup 6 0x1740f58d4d01a6018c05080cf00a21c2402b80450d0e00ec11e928d003616c416c83ff01ca1ecc0d0405781164d8c07b8138808b0724170400d80ba008402b800d015a01c4022925b0cfe07da056c00d097a015c24a807d88be001a006c057092a11a400e805d0042022c066844f00fa0f7c0c5803b02360114006812102ae16c416c84bb026201bc05683fd07fe4f1c30b92ad0826467c0d0415780ae1254066802100ba022c234844f0236011411d41218bbe08ea08dc3df00fa096c8d781f680af11a402e80210116069c089805100ae113c02e80210226069c028805724b601e40388583023604841ff92b1034104869588d711c7e055c709411b897a01740108113034e014402b925b00e2045c0ed811b0d86031c9548075024215720edc16f04a204c208dc11700ba008408981a700a2015c92d807900e21f5400e81db09ea06a41ff81a080af00ec2c1826f00ae046c08b41f787be01741da80c923e618dc44b826e8243022c09e801b80ba008404580d3003621946a681eb076a1dec03191f30e1206dc2d88121039240c432680570d0e44b455e82132645076e02681db251907d662b86e2823f047c0ec83f707f6073c03c8855064a0bc4199826b0cae07720f8c74d10b5076613a810703b1019e229806683d7008406980e31a99079e11d840302dd07862dc824283bf2b743668abe83b747ac08b41cf80ba05420a9c269049e054a06dc08d02dd022600e846905760332043c2e90112021c27080410046036c0d841cba3ae0102041c0830361071601186730366125c6c441b9803a115c066869d015d06ce03a86b4835f007c0d481ad80de06c20d5c46901160ddc066409ba616013a019c3b5047a0994019917d0c3e0f7c6bb809a8353024c020415382a62fc20d3c01d00a64ef20d2c3730c7e0dc20d1c08b008103e628b80f8833f0ac41538a0c83331f247184179812605e4191877e82f300740bc915e82ff034c051912e801705fc005413f827e002a0cbd1890015063e14c800a83171aac0054189850e002a0c3d3270015060e12f800a82e30be4005416b8a1e002a0b2c42d0015058e9e6800a827b121c005406780ce002a098c327001504a60b5800a823b48bc0054119833e002a08bc1db0015044e1c5800a82170bbc00541038e0e002a07ec7bd001503ee428800a81f3174c00540ed8b32002a031c0630015038e105800a81b7199c00540d78b26002a040c081001503461a4800a819b061c00540cb870a002a063c5710015031626b800a818311ec00540b98636002a05bcb51001502d63e0800a8163212400540af8fb2002a054c5ab001502960e7800a812f494c00540958346002a049c54d0015022e2a7800a81131d6400540878aa2002a042c7550015020e2a9800a80f706ac00540758eca002a037c763001501a63ae800a80bb06b4005405b89ca002a029c4db001501062b5800a807315a400540238a82002a00fc53f0015007629e800a802f13cc0304015801615040b981ab047a0f040108017003e005400e929700462d442df803907ca0b241cd852b023a1cac6fa81651a9d00e61b581510149008e005801f004206ac1e0823d25f609940298038803b1794005801700ea01fc010801f040e0dac1e081ab007e2d4200ac00b003e005c01083c10356150400a8b5100da1e0400e820700fe0dac01f401d801616fc3e784f103e1005600a83c1047a10c200ac01f002e0f040b98015003a13c4089811100464bcc10d8033102a470a011c00b0a9a17ac2f68508803f002c00b81fd03f6008c27b80410caa411c02d85af0262002c00b81fd03f606ac01184f7008219541e0904700b64674277801f0b5e00848a184e308424bec11d8a292385016e00583c1047a2d442df80e3112e13f4146828b01ad010600584f700464e5400b81fd03f616bc0d5805b008207fc1e080948083002c1e08b51008216fa02dc00b0a9a467402d404189e60b3432b86c8807f4bec0d04035801610dc255402b89be002a011c01703fa16bc01083c1047a05cc01f80230a5214ac1cd828b062a02a2011c00b002e08f41e0803f02e600ac0fd81ab004200d4823871f07360a2c1468023098a137c0034023801600ac00b81fb0df61534010803f06da07f42d783c10a8213f4011805d0ad61da440a80412386066411d405d8c2201ba01ac00b006a05442a6805909fd008e011883d213608d202cc437000d00d601a800a807f002c015801703f600840ff81fd078208f40d5838707261ee43d9803f0f76162c197403f80160f045a885bf059a1be401ac0270a9a140a015c00b002e07ec1e081ab02e61c741f682c70f721ecc83181e10d0201748ca4017801600ac010836d007e06ac00b87c70ede01a200bc00b00b200ac01081ab006a195400b8a09072a28d201ac00b005600841b6803f006a0f040d581730ed21544163807b03424004831407b8f72054419c813d233d0166015802106da00fc01a823d0466001c300807b0f8e01642c6407b805600841b6803f0b5e01ec92e806e80f7002c015802106da00fc11980070c0208ac01985af0356150403d80690ad615340a8407b806a0f0411e913b0ee501be005856900d3198c0b48f1c80bb002c2a081730976122a02dc7330a0500fe0058035005600841e0823d0356150401f85af00b213dc02d891500e6) (q (ReplayFast.packedGroup 6 0x4411d800508b9041e015810e820b1f2c0c341018fb6001a07fc01d02f103e618f831681ef0074319401782ee005a078c00f05a903ae015837c813b007c04e40e580de07ba071c01d0991037e141800e81bb00ac74c40cf80561fb2064c02b0ce1030e01591828177014c77c40b589ee2b8a03bc17700ed02c600f857280db008c0364099877607a201bcc81053e300200dc2d1006e049432b812f19f6347456e835f0a722e9c00d82cb203e0d9c650401b85a2049467d84cf025e0d7c16882af0552006c5ff8c4d203600e40db40379d2a0b4432b8ad303be2b6c1af84cf154600dc1b391030072438a01bcadb15a60b440ef83ab242a215c3f2835f0e2e2b1415f805d04a604ec01b80bb039a035c55c40679f0205847be40578c02003a028c6eb007209d201fc02b019e009a01dc02b0f5500a6066846900a6022c261801d02de01f42ed85b500a204cc9b1849e8023003c392802910ce00443e64029863e063200cc31f0d69003e007831f005201d400c824b09f500660148075001e19cc01d801910723f7c98991c3078206c200cc029063e00fc00c8875000d006601f800f007600a403a808b063e04fc33986791fc6016485484c100fa373c0759317036216d400c81c7260e00541e087e8807f019c014803b00ae1a9c03a800f041200541b88151007e4202033c0df0051015e00780750ce60c7c03386b10476001c21d81b10b160054185807080770c7c02b803b005201d4064800680e3008c093403b80ae019c014807500760262033c00f0ce60c7c0384057805201d4045831f001e19cc35380572152145c388806701d603c40d880b100fa091409383730e56093c06e40b1863e20dc4aa812706e61cac0a94057800e00a403a803b886e009a014c05701160c7c09f800f0ce602c402080f9016a146c28f8023038a03cc24b803b01c60f7c3598cb70b6200a43048dcb2306114c178812f023e205a02bc08b063e04fc00780e500ae072c07180c280af003c339808b063e015c2fa85df01321c44851807c80af003c339831f00ae17a4038c16f098a156c04c405780ea003c339808b063e015c2609317004d015e03a80e50afa1624045831f027e003c33985ed087211042228099000208ec07b84b500e22874386805706e103de045831f2606079a072c31f001e19cc07985fb000d003e007805d054a28aa067c61d1d31024618f8437026a063a007c31f0116003c048801d08d2190c57e9365089e033c8f780df80ea06c2067c6a1015d024606f80e500ea033c048831f01ee05bc11d86b7097a2dbc0c1800881ef033c048800701ee10dc00440f7863e07d40b840e581be0c7c048808b03961a84007823b03ca037c18f80910116072c35080cf0f56002206fc0cf000e0024053c08b063e10dc3a28e99014e052c42d40c38cd6162418f807503661acc2fa8155018606aa007c6f103161bc401082e9019e024400780750042034c06f400f93fa28cc0078a3481bf0c7c56440dd832a290a067c08b063e04fa048d121063e02640488671011604fc00440918c72026418f80730fe2024421b8833030503263d58026817b06fc4438a52815b00742208443097218dc064849e8137033c545405180a22172016c08f011a00b204bc3db0215020e00e80c480ef1c7c2798116802f007400b84c880e31b9c0a78097045901ae8f58e3080cf15fc503807c808f0e8c056404390ce05741344005800a06d402c800708a21134229806702c243c487390d301fe3ecc0c281ed05660132002c00708a201dc226845300ce056c0029321262601c4815902501fe3e1a002c00708a211342298067000a01c4021812f06d2020c04d4043808e001a002c223043a001c226845100ce010c88390c5017a0012021c223043a001c22680dd008601ac07f8fa680d7019c03580ff09464ec47bd84bd1f89037603390c3211a1a6403585cf0b4617cc41887ff25364d1488684bd1ff9010e111821d00ce056c02c80dd203241b40c286990086037c81f8ff081bf12f43ee90c908e60a3a06ec223000e114402c806700d6037406f93b1097a42da06ec067017b01ac758409ba22e442403881ed1f7e11dc0838a7e80e3056c817406780ce4144015800680cf019c82780af01ee001c04d84cd026201c4718816b0011026e033904f000e1334038874f02de414c05780c5030e05740119245013501c6038905281373e3c82b8693062501c60038067209e113405786eb01ba0412033c0af0136133405e800708a6019c07280c519f2007c28b84750392415a033c0bd0136001c0338071099a04c42298e310c024c4c7c7847719e9013602681f2813702bc8298007017a133434c80ff1f1e026c0808fd9008e1f7204dd05315161ad435b8a870232026c082c70f20b503fe34c8418817b3d640828f8f017a03fc7ec928d0dd502f67ac8007018a29fc23a9057020a3e3c181824904c202f48214105820a11dc53f40f7899a022c02089550b6a025c02a86ea81cb133404586970d22415c82c81c9003e0102067cc1105563362049c0930279026e30981e08097012c04d406581260192041c083027902b61d88cd680c70c7c0d9405787ca0692022c5bb060900ee00681b080371b3400d83671115006e01081df0036017459c401b821a3282006c0a1004200343ee80cf00a208ec00680210fba) (ReplayFast.packedGroup 6 0x5e006802b02f6064401980170c3e069c08980cb0ba2013441e827707fe03e40af80fe802f02ac00d803300d615e40728017182500ce00680930011006e00680690105003600680d70065003600680a502f6034c03f802b00d603b47e18fb901c20284072400d808a01ac0068d0f01662fe2006c04501ae019c0598bf08003006c08480070c5e00340358033000101ae04b80088003000467e4067808a311405a8d0f0067040c00440018212000400680090206025c690400d821205ec0c8800901c60f7c11e83b5005610dc00680c905260cac3d9839a801b08f41da8709001a03a42de808080030294084817b0176031c3d187af00ce002412c80330ace000402b403381ae05ec0c88095020e0c8401980d9029a0322033c0090f5e00ac0bd819104b210dc07380d91a9a315c081809107ae064c09b818f00d60ffc0ad8066820700ac21b80e700d2040c42d818e8213001c060c01f02f606440d680c4803718bc057810900d2092408580c11d2a1ebc003801b06421234095410b821201a40b28d2082130064095410780ae043404a40378b660154035401b975200dc65140138026001a002c74902510006002801b0001026e002809a808f0014023410583b2000207fc2fd000103e6084800081e303c4000403d807a0002070c0e1000103de00281c081eb001431340f38fea0002077c00510f903b600283828117022c28040eb800a041a074c08b26c5039e002810481c7048c00040df800a087a06dc08b01cd03563d2800081a3171400040cf800a4842063cc69000102f606a800081773a7400040b5a19a0002059cb5b000102b6002909a814f0aac00040a581660002050c4cf000102560028cb28123001462e4089800a347a043c0050ca10206002864c80ff00143294077800a330a03ac00517f901be0028c9e80c7001468e4061800a2b6a02fc0051a25016600280b480af001463e404b800a2bba024c2b1000101160028cf8808300143b4403f802e2f8201dc019004d00a600280150f220412009c08b02e6038c234871d0046004c37986fd09de12bc336401d8552000200bc2af0003005c02e80010005003e037801f01890006003800f0001006604b800680032a3c00b80c700021bcc5434001802e02545468021012a00041408a02802f29ac0028019002e000454583f314fe0ab4521877b003a1c6c53280bd151e20a41e78a5f002a101c501401d800a2a2c1568a4307e600740028a8b000229fc546857710c61e0c1d28019002e0d841888a668033005c5328005151600641568a4307e600760028001151602f40eb8a2a8033001400b8a8b14ca029443c4017800a21f4002801707e60f240008a8b14fe0064001807b140614e424e86a914be1fe408a9131151e427c0038a5301e600fa00cc005002e0f0c1f98a8b03a22a3c06880bc802f00140008a8b14fe04b4546401187de03b2000c01900020fcc0038011034e107420f801d0176070c0d8808b02ea00a400b80891ab100a6045805308d212e412a8824802300140008a8b10f20044324800107e600640668061104e038c2778a86803b01045214019800a0064545887900010066002801d00020fcc00c80af007606c200cc01d151e2a1c00c80051516000404b819e8033007400083f3003100760458a8700020fcc00e817508d2014c0058081081213bc2788043015a032c0778255009600a2021c00502d901060028a8b055a000201dc59d0ed100be2fb805f1d221fec365861f01561dd4194882e8033014c17f4001800229ac00c8103150d0066057806f07fe00641fe802100ba000c5478499151a0b0c4408a02803300641af8a5e803300840174001800200645478069015d0066543800114e21c7400380138116024c00e84690ba2155c21b800b0dfa46f40cc4001800229aa007c097150d000639f805d150e0004007801103320332008c059150d00069398011086e110c27c800101fd004693980cd019627948de80f709e201dc000916924dd003e0498006800b0014095808b001e00440038087063e10dc1ce885b03e219cc2348018801f004400780130142001c02b8041086e00ec01a81b90086001403a8007010e282c04b82168083004400780e9002500660038057063e117407c816e8027006400380f503360242007c007001e13c40a1859a801f003c0fd8011003209bc0038057001e0c7c009808f0476472c1174019800e015c007831f087e036a008c011103a001a008c01100f600140038057001e0c7c21b803b019200d405380eb023a17443a78471005a1b6c8a1924c8023004400380570075004600280750362001c007808f0e010016045831f000a008c0204005808a002400280110362066c003831f019e06a2008c007063e037c00881a9086e042a008c00701be015c031805d008a001400781cf0dce0d9c17887c322ba1e6432b804904ee0dfc19f807f0bce07740e98019002101160028007001e062402283b922ba073a022c0070312009a00cc00700ae06ec1c44011800e015c0078fc91f7e1c2c3818fb305ae3f1a002c08b000e004418f804100ae037c00c810b008a001411d410b800e015c18f845d0e9e4292008c08b00220c7c0208023027e001c09e8057001e037c00c8cb70f86072c94487d1097a0864021816e8023022c2c0831f000e04f402b80190ce6))) (q (q (ReplayFast.packedGroup 5 0x58a002c43702f606c401280050092007401e808f01b630a2006c17b0362002c07180090e36003c0098015001a023404784371c62141401280db00860f0c0de817d10ce117401c81d50e51003600680158026003c0bd81b1001600240cd81470292050400b8235002a00e406a80d304c202c200bc17b036205040cd819d0026002c0048005011e00b402480170062034a00bc677145a010a009c17b007a06c2007c17b036200f40bd81b10016003c0ce819b028e05240a0801300560056004801f000a05ec0d180f3017a0d841ac86d501a602643898169191a1cb40508f68802717e4179800b01c6002438d845b08a6089c047802d00260f0c35181bd04ce18d400a8595038e090200ac1bd0a5a05147f54013801202e4005817b01a6004651680ea801f17e40bd81b100160024006845b08a60884113808f0172009404580db25120f9c1a087dd0e42010a006c17b034203ec21b8036801700240bd800700b6002c0d740098012331400280c71976009c00080070016000a004c049000b01dc0028009001a015c74a8062801b03c41b08009008e018c29d829f00de0f240178dd6801301dc004800d000205ec07b805706c2007c00181750022022421983cf0302017c3fc80d106b6142c898804501564fcc003842f0c9603f43728d410db201bc20f8064801b00240008361003e000c08a8089079e017c06880450016014c04f400981de01da002c0a700e900060068001000e00ac0b98023032213dc0628437012e002400780050026005c014801b0029005e1e08023018a001421b802b00da02dc37180bf00e61b6c8cf882110b6039a009c4f70322025c004800f0042010c01180c5010a01fc0028021086e00ac831868103c619e418080c301ba49cc009847100f21b8c92c863900e20bcc3cf82de800b10dc002866c802b0444009d273122a1b8a007c0210092005c01180c50042010421b802b001e1224371801d006a30c45c4858b002a0bd4046822705a60c1a007c66100da015407d4009804613dc01080c5012e004c0208429002d000600080070012064400781b0800300040c88007012e06c456f80d702050036000800d00b200cc00c804a806701642ea80d70206001a006c021001a00cc003836102b21fec42c87f90f5e009c3918173032200ac03584370112004c02285370a1a0e6403a8057003601bc19080d901ce1a0406e401b8056006c1314033804201da00dc4370de63fac96a90650a09003600380210046031401d8089010a018a000c0070002030400640178136012401f400d8c5e003400d80170152013c06f80f5019e28740668557015a1bdc05783ff0e19) (ReplayFast.packedGroup 2 0x5fc3568d9d0b29004e005800d02f606c4002819d0336051c0a0814906da0dc40078039002602f2007c009077e038c38d8167032e0b9c2dc839b0c2e021c351825b011e0352002c17b0362002c002800f007a00542668050802b0414009c4370201003e002800d02f6002421b8037025e4d4403e82f70072)) (q (ReplayFast.packedGroup 1 0x140308049159600160138007001600240bd81b1001a00140ce819b028e05240a0836d06e2045400780390026088c0168011077e038c069809d0146) (ReplayFast.packedGroup 0 0x100060174000800300f6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42644 : (runProg 6 (evenMask 217) (s42644,get4 s42644 0) p42644).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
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
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [12] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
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
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [12] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [60] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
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
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [60] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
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
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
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
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [12] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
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
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h20 h24 h44 h60 h64 h72 h76 h80 h103 h106 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u108 := (R u44 Z2242 44)
  have u43 := (R u60 (R u44 (R u12 Z2252 12) 44) 60)
  have u42 := (R u60 (R u44 (R u12 Z2258 12) 44) 60)
  have u48 := (R u60 (R u44 (R u12 Z2261 12) 44) 60)
  have u36 := (R u60 (R u44 (R u12 Z2262 12) 44) 60)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s42644 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3620,Z7165,(R u1 Z3 1)⟩,⟨Z970,(R (R Z4758 u36 36) u72 72),Z970,Z970⟩,⟨(R Z1654 u88 88),(R (R Z5493 u42 42) u106 106),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2673,Z6204,Z2673,Z2673⟩⟩,⟨⟨(R u65 Z129 65),(R Z3992 u72 72),Z7522,(R u65 Z129 65)⟩,⟨Z1167,(R (R Z4870 u43 43) u72 72),Z1167,Z1167⟩,⟨Z1948,(R (R Z5637 u42 42) u106 106),Z1948,Z1948⟩,⟨(R u103 Z2833 103),Z6434,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u24 Z363 24),(R Z4256 u20 20),Z7730,(R u24 Z363 24)⟩,⟨Z1354,(R Z5212 u36 36),Z1354,Z1354⟩,⟨(R Z2237 u108 108),(R Z5803 u43 43),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3051,(R Z6628 u64 64),Z3051,Z3051⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4487 u42 42) u106 106),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1486 93),(R (R (R Z5366 u20 20) u42 42) u106 106),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2508 113),Z6046,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3337,Z6906,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3733,Z7246,(R u65 Z27 65)⟩,⟨Z1025,(R (R Z4786 u20 20) u72 72),Z1025,Z1025⟩,⟨Z1754,(R Z5526 u43 43),Z1754,Z1754⟩,⟨Z2737,Z6254,Z2737,Z2737⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4027 u43 43) u72 72),Z7543,(R u65 Z221 65)⟩,⟨(R u24 Z1204 24),(R Z5079 u20 20),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z1975,(R (R Z5691 u42 42) u106 106),Z1975,Z1975⟩,⟨Z2871,Z6514,Z2871,Z2871⟩⟩,⟨⟨(R u12 Z460 12),Z4314,Z7835,(R u12 Z460 12)⟩,⟨Z1386,(R Z5262 u43 43),Z1386,Z1386⟩,⟨(R u109 Z2318 109),(R (R Z5852 u42 42) u106 106),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6688 u64 64),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u80 Z758 80),(R Z4536 u48 48),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 Z1502 29),(R (R (R (R Z5397 u20 20) u42 42) u43 43) u106 106),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2525 49),Z6086,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3434,Z6956,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3816,Z7318,(R u1 Z44 1)⟩,⟨(R u93 Z1077 93),(R Z4804 u72 72),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u103 Z1808 103),(R Z5554 u48 48),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2775,(R Z6292 u64 64),Z2775,Z2775⟩⟩,⟨⟨Z282,Z4134,(R Z7587 u64 64),Z282⟩,⟨(R u29 Z1267 29),(R Z5121 u43 43),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u103 Z2024 103),(R (R (R Z5733 u42 42) u48 48) u106 106),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u113 Z2928 113),Z6550,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z551,Z4356,Z551,Z551⟩,⟨Z1407,(R Z5301 u43 43),Z1407,Z1407⟩,⟨(R u109 Z2359 109),Z5962,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R Z3233 u64 64),Z6731,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4596 u42 42) u106 106),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1534 93),(R Z5425 u43 43),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2557 113),Z6128,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3495,Z7029,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3878,Z7492,(R u1 Z91 1)⟩,⟨Z1140,(R (R Z4839 u36 36) u72 72),Z1140,Z1140⟩,⟨Z1867,(R Z5588 u36 36),Z1867,Z1867⟩,⟨(R Z2812 u39 39),Z6392,(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨(R Z323 u39 39),Z4198,Z7708,(R Z323 u39 39)⟩,⟨Z1333,(R (R Z5178 u43 43) u48 48),Z1333,Z1333⟩,⟨(R u103 Z2062 103),(R (R (R Z5770 u36 36) u42 42) u106 106),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u60 Z3000 60),Z6586,(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨(R u44 (R u12 Z575 12) 44),Z4408,(R u44 (R u12 Z575 12) 44),(R u44 (R u12 Z575 12) 44)⟩,⟨(R u60 (R u12 Z1432 12) 60),(R (R Z5330 u20 20) u36 36),(R u60 (R u12 Z1432 12) 60),(R u60 (R u12 Z1432 12) 60)⟩,⟨(R u80 Z2470 80),Z6010,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3305,Z6835,Z3305,Z3305⟩⟩,⟨⟨Z926,(R Z4686 u43 43),Z926,Z926⟩,⟨(R u93 Z1582 93),Z5463,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u113 Z2605 113),Z6164,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3566,Z7086,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3639,(R Z7187 u64 64),(R u1 Z8 1)⟩,⟨Z980,(R (R Z4768 u20 20) u72 72),Z980,Z980⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5498 u43 43),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2678 u124 124),Z6216,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u12 Z146 12),(R Z4002 u72 72),Z7528,(R u12 Z146 12)⟩,⟨Z1190,(R (R (R (R Z4884 u42 42) u48 48) u72 72) u106 106),Z1190,Z1190⟩,⟨Z1960,(R Z5645 u48 48),Z1960,Z1960⟩,⟨Z2843,Z6442,Z2843,Z2843⟩⟩,⟨⟨(R u24 Z372 24),(R Z4266 u20 20),(R Z7758 u64 64),(R u24 Z372 24)⟩,⟨Z1358,Z5224,Z1358,Z1358⟩,⟨Z2241,(R Z5809 u48 48),Z2241,Z2241⟩,⟨(R u60 (R u44 Z3060 44) 60),Z6660,(R u60 (R u44 Z3060 44) 60),(R u60 (R u44 Z3060 44) 60)⟩⟩,⟨⟨(R u80 Z710 80),Z4498,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u93 Z1490 93),(R Z5372 u20 20),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2512 113),Z6058,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3352,Z6918,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3763,Z7269,(R u65 Z31 65)⟩,⟨Z1035,(R (R Z4790 u20 20) u72 72),Z1035,Z1035⟩,⟨(R Z1762 u106 106),(R (R Z5535 u42 42) u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2750,Z6262,Z2750,Z2750⟩⟩,⟨⟨Z244,(R Z4034 u72 72),Z7553,Z244⟩,⟨(R u24 Z1211 24),(R Z5087 u20 20),(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨(R u103 Z2007 103),(R Z5696 u43 43),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2878,Z6522,Z2878,Z2878⟩⟩,⟨⟨Z502,Z4326,Z7846,Z502⟩,⟨Z1391,(R Z5273 u36 36),Z1391,Z1391⟩,⟨(R u109 Z2322 109),(R Z5858 u43 43),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3182 u64 64),Z6696,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u80 Z806 80),Z4551,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u29 Z1506 29),(R (R (R Z5402 u20 20) u42 42) u106 106),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2529 49),Z6094,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3455,Z6982,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3825,Z7345,(R u65 Z64 65)⟩,⟨Z1095,(R Z4809 u72 72),Z1095,Z1095⟩,⟨Z1845,(R (R (R Z5567 u42 42) u48 48) u106 106),Z1845,Z1845⟩,⟨Z2779,Z6360,Z2779,Z2779⟩⟩,⟨⟨Z292,(R Z4152 u36 36),(R Z7629 u64 64),Z292⟩,⟨(R u93 Z1292 93),(R Z5133 u48 48),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u103 Z2028 103),(R (R Z5738 u43 43) u48 48),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2942,Z6558,Z2942,Z2942⟩⟩,⟨⟨Z557,Z4370,Z557,Z557⟩,⟨Z1411,(R Z5306 u48 48),Z1411,Z1411⟩,⟨Z2382,Z5978,Z2382,Z2382⟩,⟨Z3242,(R Z6747 u64 64),Z3242,Z3242⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z4651 u42 42) u43 43) u106 106),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1554 29),(R Z5433 u36 36),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2576 49),Z6136,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3501,(R Z7036 u64 64),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3882,Z7498,(R u1 Z101 1)⟩,⟨(R Z1144 u88 88),(R (R Z4849 u36 36) u72 72),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z5608 u36 36),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2818,(R Z6400 u64 64),Z2818,Z2818⟩⟩,⟨⟨(R u103 Z341 103),Z4218,Z7718,(R u103 Z341 103)⟩,⟨Z1341,(R Z5183 u48 48),Z1341,Z1341⟩,⟨Z2070,(R (R Z5775 u36 36) u43 43),Z2070,Z2070⟩,⟨Z3037,Z6594,Z3037,Z3037⟩⟩,⟨⟨(R u44 (R u12 Z585 12) 44),Z4426,(R u44 (R u12 Z585 12) 44),(R u44 (R u12 Z585 12) 44)⟩,⟨Z1450,(R Z5336 u20 20),Z1450,Z1450⟩,⟨(R u80 Z2481 80),Z6018,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨(R Z3312 u124 124),Z6860,(R Z3312 u124 124),(R Z3312 u124 124)⟩⟩,⟨⟨Z932,(R Z4702 u48 48),Z932,Z932⟩,⟨(R u93 Z1592 93),(R (R Z5468 u36 36) u48 48),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2615 113),Z6172,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3575,Z7091,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3645,Z7206,(R u65 Z19 65)⟩,⟨Z985,(R Z4772 u72 72),Z985,Z985⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5505,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2682 49),Z6228,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),(R (R Z4012 u36 36) u72 72),Z7533,(R (R Z188 u72 72) u76 76)⟩,⟨Z1194,(R (R Z4890 u43 43) u72 72),Z1194,Z1194⟩,⟨Z1967,(R Z5658 u48 48),Z1967,Z1967⟩,⟨(R u24 Z2850 24),Z6494,(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4280 u20 20),(R Z7795 u64 64),(R u65 Z434 65)⟩,⟨Z1369,(R Z5237 u36 36),Z1369,Z1369⟩,⟨(R u45 Z2303 45),(R (R (R (R Z5838 u42 42) u43 43) u48 48) u106 106),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u60 Z3067 60),Z6668,(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z724,Z4511,Z724,Z724⟩,⟨(R u93 Z1494 93),(R (R (R Z5377 u20 20) u36 36) u48 48),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2516 113),Z6066,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3372,Z6946,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3793,Z7285,(R u1 Z36 1)⟩,⟨Z1039,(R (R Z4795 u20 20) u72 72),Z1039,Z1039⟩,⟨(R (R (R Z1787 u36 36) u39 39) u43 43),Z5541,(R (R (R Z1787 u36 36) u39 39) u43 43),(R (R (R Z1787 u36 36) u39 39) u43 43)⟩,⟨Z2763,Z6274,Z2763,Z2763⟩⟩,⟨⟨Z261,(R Z4046 u72 72),Z7559,Z261⟩,⟨(R u24 Z1221 24),Z5093,(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨(R u103 Z2013 103),(R Z5701 u48 48),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R Z2889 u88 88),(R Z6530 u64 64),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4334,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1395,(R Z5280 u48 48),Z1395,Z1395⟩,⟨(R u109 Z2326 109),(R Z5865 u48 48),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3198,(R Z6708 u64 64),Z3198,Z3198⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),(R (R (R Z4564 u36 36) u42 42) u106 106),(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u29 Z1510 29),(R (R Z5407 u20 20) u43 43),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2549 113),Z6102,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3462,Z6990,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3861,(R Z7376 u64 64),(R u65 Z68 65)⟩,⟨(R u24 Z1111 24),(R Z4817 u72 72),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1851,(R Z5573 u43 43),Z1851,Z1851⟩,⟨Z2783,Z6368,Z2783,Z2783⟩⟩,⟨⟨(R Z296 u72 72),Z4174,Z7694,(R Z296 u72 72)⟩,⟨Z1307,(R (R (R Z5150 u36 36) u42 42) u106 106),Z1307,Z1307⟩,⟨(R (R (R Z2052 u36 36) u39 39) u48 48),(R Z5743 u48 48),(R (R (R Z2052 u36 36) u39 39) u48 48),(R (R (R Z2052 u36 36) u39 39) u48 48)⟩,⟨Z2990,(R Z6566 u64 64),Z2990,Z2990⟩⟩,⟨⟨(R Z561 u76 76),(R Z4384 u36 36),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u12 Z1416 12),(R Z5318 u20 20),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u109 Z2411 109),Z5990,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3263,Z6760,Z3263,Z3263⟩⟩,⟨⟨(R Z906 u20 20),(R (R Z4659 u42 42) u106 106),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u29 Z1564 29),(R Z5438 u48 48),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2587 49),Z6148,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3528,Z7047,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3978 u72 72),Z7513,(R u65 Z115 65)⟩,⟨Z1148,(R Z4858 u72 72),Z1148,Z1148⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5615 u36 36),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2822,Z6414,Z2822,Z2822⟩⟩,⟨⟨(R u103 Z345 103),(R Z4236 u48 48),(R Z7722 u64 64),(R u103 Z345 103)⟩,⟨Z1345,(R Z5193 u20 20),Z1345,Z1345⟩,⟨(R u109 Z2122 109),(R Z5784 u36 36),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3043,Z6606,Z3043,Z3043⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4446 u43 43),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R Z1464 u76 76) u124 124),(R (R (R Z5345 u20 20) u42 42) u106 106),(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨(R u49 Z2492 49),(R Z6026 u64 64),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R Z3316 u124 124),Z6887,(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨(R Z957 u20 20),Z4714,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1604,(R (R Z5474 u42 42) u106 106),Z1604,Z1604⟩,⟨(R u60 Z2633 60),Z6184,(R u60 Z2633 60),(R u60 Z2633 60)⟩,⟨Z3593,(R Z7106 u64 64),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3689,(R Z7226 u64 64),(R u65 Z23 65)⟩,⟨Z1018,(R (R (R Z4777 u42 42) u72 72) u106 106),Z1018,Z1018⟩,⟨(R Z1735 u36 36),(R (R Z5514 u42 42) u106 106),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2719 113),Z6240,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),(R (R (R Z4022 u42 42) u72 72) u106 106),(R Z7538 u64 64),(R (R Z192 u72 72) u76 76)⟩,⟨(R Z1198 u88 88),(R Z5067 u43 43),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1971,(R Z5675 u48 48),Z1971,Z1971⟩,⟨(R u24 Z2859 24),Z6502,(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4300 u20 20),Z7808,(R u65 Z447 65)⟩,⟨Z1382,(R (R Z5251 u42 42) u106 106),Z1382,Z1382⟩,⟨(R u109 Z2314 109),(R (R (R Z5845 u42 42) u48 48) u106 106),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6678,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z750,(R (R Z4527 u42 42) u106 106),Z750,Z750⟩,⟨(R u93 Z1498 93),(R (R (R Z5383 u20 20) u42 42) u106 106),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2521 113),Z6078,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3384,Z6951,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3800,Z7307,(R u1 Z40 1)⟩,⟨(R u29 Z1044 29),(R Z4800 u72 72),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u103 Z1797 103),(R (R Z5546 u36 36) u48 48),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2771,Z6282,Z2771,Z2771⟩⟩,⟨⟨Z268,Z4124,(R Z7565 u64 64),Z268⟩,⟨(R u24 (R Z1226 u20 20) 24),(R (R Z5108 u42 42) u106 106),(R u24 (R Z1226 u20 20) 24),(R u24 (R Z1226 u20 20) 24)⟩,⟨(R u103 Z2020 103),(R Z5713 u36 36),(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨Z2893,Z6538,Z2893,Z2893⟩⟩,⟨⟨(R u12 Z513 12),(R Z4346 u43 43),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨Z1402,(R (R Z5296 u42 42) u106 106),Z1402,Z1402⟩,⟨(R u45 Z2338 45),Z5953,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3207,Z6715,Z3207,Z3207⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R Z4576 u36 36),(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u93 Z1530 93),(R Z5414 u20 20),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2553 113),Z6116,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3467,Z7011,Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z87,Z3874,(R Z7394 u64 64),Z87⟩,⟨Z1128,(R Z4822 u72 72),Z1128,Z1128⟩,⟨Z1860,(R Z5579 u48 48),Z1860,Z1860⟩,⟨Z2787,Z6384,Z2787,Z2787⟩⟩,⟨⟨Z300,Z4186,Z7701,Z300⟩,⟨Z1327,(R (R (R Z5173 u42 42) u48 48) u106 106),Z1327,Z1327⟩,⟨(R u103 Z2057 103),Z5749,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R (R Z2996 u106 106) u124 124),Z6578,(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨(R u12 Z568 12),(R (R Z4395 u42 42) u106 106),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u60 (R u12 Z1423 12) 60),(R Z5323 u20 20),(R u60 (R u12 Z1423 12) 60),(R u60 (R u12 Z1423 12) 60)⟩,⟨(R u109 Z2421 109),Z5998,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3298,(R Z6778 u64 64),Z3298,Z3298⟩⟩,⟨⟨Z922,(R (R Z4670 u42 42) u106 106),Z922,Z922⟩,⟨(R u29 Z1568 29),(R Z5449 u48 48),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2591 49),Z6156,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3546,(R Z7067 u64 64),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z3986 u20 20) u72 72),Z7518,(R u65 Z125 65)⟩,⟨(R u24 Z1155 24),(R (R (R Z4863 u36 36) u48 48) u72 72),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1940,(R Z5620 u48 48),Z1940,Z1940⟩,⟨(R u103 Z2829 103),Z6426,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u24 Z356 24),Z4247,(R Z7726 u64 64),(R u24 Z356 24)⟩,⟨Z1350,(R (R Z5202 u20 20) u43 43),Z1350,Z1350⟩,⟨Z2230,(R (R Z5798 u42 42) u106 106),Z2230,Z2230⟩,⟨(R Z3047 u124 124),Z6614,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4462,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1477 29),(R (R Z5353 u20 20) u36 36),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2498 49),Z6031,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3320,Z6899,Z3320,Z3320⟩⟩,⟨⟨Z962,Z4730,Z962,Z962⟩,⟨(R u80 Z1642 80),Z5480,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2664,Z6196,Z2664,Z2664⟩,⟨Z3614,Z7126,Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3632,(R Z7169 u64 64),(R u1 Z4 1)⟩,⟨Z971,(R (R (R Z4761 u42 42) u72 72) u106 106),Z971,Z971⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5494 u43 43) u48 48),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2675 u124 124),Z6210,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u65 Z130 65),(R Z3994 u72 72),Z7523,(R u65 Z130 65)⟩,⟨Z1174,(R (R Z4871 u48 48) u72 72),Z1174,Z1174⟩,⟨Z1950,(R (R Z5638 u43 43) u48 48),Z1950,Z1950⟩,⟨Z2835,Z6436,Z2835,Z2835⟩⟩,⟨⟨(R u24 Z365 24),(R Z4257 u20 20),(R Z7731 u64 64),(R u24 Z365 24)⟩,⟨Z1355,(R (R Z5215 u42 42) u106 106),Z1355,Z1355⟩,⟨(R Z2238 u108 108),(R Z5805 u43 43),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u60 Z3054 60),Z6654,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R Z695 u16 16),(R Z4490 u43 43),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1487 93),(R (R Z5367 u20 20) u43 43),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2509 113),Z6048,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3339,Z6909,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3735,(R Z7247 u64 64),(R u65 Z28 65)⟩,⟨Z1029,(R (R Z4787 u20 20) u72 72),Z1029,Z1029⟩,⟨(R Z1759 u106 106),(R Z5527 u48 48),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2742,Z6256,Z2742,Z2742⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4028 u43 43) u72 72),Z7544,(R u65 Z226 65)⟩,⟨(R u24 Z1205 24),(R (R (R Z5081 u20 20) u42 42) u106 106),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z1976,(R (R Z5692 u42 42) u106 106),Z1976,Z1976⟩,⟨Z2872,Z6516,Z2872,Z2872⟩⟩,⟨⟨Z465,Z4316,Z7840,Z465⟩,⟨Z1388,(R (R (R Z5270 u36 36) u42 42) u106 106),Z1388,Z1388⟩,⟨(R u109 Z2319 109),(R (R Z5853 u43 43) u48 48),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3158,Z6690,Z3158,Z3158⟩⟩,⟨⟨(R u80 Z759 80),Z4538,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u29 Z1503 29),(R (R (R (R Z5398 u20 20) u42 42) u48 48) u106 106),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2526 49),Z6088,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3451,Z6957,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3818,(R Z7319 u64 64),(R u1 Z45 1)⟩,⟨(R u93 Z1082 93),(R (R (R Z4806 u42 42) u72 72) u106 106),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u103 Z1809 103),Z5555,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2776,Z6350,Z2776,Z2776⟩⟩,⟨⟨Z283,Z4136,(R Z7596 u64 64),Z283⟩,⟨(R u93 Z1281 93),(R Z5122 u48 48),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2025 103),(R (R Z5734 u42 42) u106 106),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u113 Z2933 113),Z6552,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z554,Z4362,Z554,Z554⟩,⟨Z1408,(R Z5302 u43 43),Z1408,Z1408⟩,⟨(R u109 Z2363 109),Z5966,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3234 u64 64),Z6732,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4598 u43 43),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1535 93),(R Z5426 u48 48),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2558 113),Z6130,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3496,(R Z7030 u64 64),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3879,Z7493,(R u1 Z92 1)⟩,⟨Z1141,(R Z4840 u72 72),Z1141,Z1141⟩,⟨(R Z1868 u108 108),(R Z5592 u43 43),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2815,Z6394,Z2815,Z2815⟩⟩,⟨⟨(R Z324 u39 39),Z4202,Z7709,(R Z324 u39 39)⟩,⟨Z1335,(R Z5179 u43 43),Z1335,Z1335⟩,⟨(R u103 Z2064 103),(R (R (R Z5772 u36 36) u42 42) u106 106),(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u60 Z3004 60),Z6588,(R u60 Z3004 60),(R u60 Z3004 60)⟩⟩,⟨⟨(R u12 Z579 12),Z4414,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1440,(R Z5331 u20 20),Z1440,Z1440⟩,⟨(R u80 Z2471 80),Z6012,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3306,Z6836,Z3306,Z3306⟩⟩,⟨⟨Z927,(R Z4690 u43 43),Z927,Z927⟩,⟨(R u93 Z1583 93),(R Z5464 u36 36),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2612 113),(R Z6166 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3569,Z7087,Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3641,Z7202,(R u1 Z10 1)⟩,⟨Z981,(R Z4769 u72 72),Z981,Z981⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5499 u48 48),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2679 u124 124),Z6218,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),(R Z4006 u72 72),Z7529,(R (R Z164 u20 20) u36 36)⟩,⟨Z1191,(R (R (R Z4885 u42 42) u72 72) u106 106),Z1191,Z1191⟩,⟨Z1962,(R Z5646 u48 48),Z1962,Z1962⟩,⟨(R u24 Z2844 24),Z6444,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨(R Z375 u16 16),(R Z4270 u20 20),Z7761,(R Z375 u16 16)⟩,⟨Z1359,(R (R Z5228 u42 42) u106 106),Z1359,Z1359⟩,⟨(R u45 Z2297 45),(R Z5810 u48 48),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u60 Z3061 60),Z6662,(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u80 Z712 80),Z4506,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u93 Z1491 93),(R (R Z5373 u20 20) u36 36),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2513 113),Z6060,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3353,Z6921,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3765,(R Z7271 u64 64),(R u65 Z32 65)⟩,⟨(R Z1036 u88 88),(R (R (R (R Z4792 u20 20) u42 42) u72 72) u106 106),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R Z1763 u106 106),(R Z5536 u43 43),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2754,Z6264,Z2754,Z2754⟩⟩,⟨⟨Z247,(R Z4036 u72 72),Z7554,Z247⟩,⟨(R u24 Z1215 24),Z5088,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R u103 Z2008 103),(R Z5697 u43 43),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2880,Z6524,Z2880,Z2880⟩⟩,⟨⟨(R Z506 u76 76),(R Z4330 u36 36),(R Z7848 u64 64),(R Z506 u76 76)⟩,⟨Z1392,(R Z5275 u36 36),Z1392,Z1392⟩,⟨(R u109 Z2323 109),(R Z5859 u43 43),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3183,(R Z6698 u64 64),Z3183,Z3183⟩⟩,⟨⟨(R u80 Z807 80),(R Z4554 u36 36),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u29 Z1507 29),(R (R (R Z5403 u20 20) u43 43) u48 48),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u49 Z2530 49),Z6096,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3456,Z6984,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3830,Z7350,(R u65 Z65 65)⟩,⟨(R u24 Z1096 24),(R Z4812 u72 72),(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1847,(R (R Z5568 u42 42) u106 106),Z1847,Z1847⟩,⟨Z2780,Z6362,Z2780,Z2780⟩⟩,⟨⟨Z293,(R (R Z4162 u42 42) u106 106),(R Z7631 u64 64),Z293⟩,⟨(R u93 Z1293 93),(R (R Z5141 u42 42) u106 106),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u103 Z2029 103),(R Z5739 u43 43),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2946,Z6560,Z2946,Z2946⟩⟩,⟨⟨Z558,Z4374,Z558,Z558⟩,⟨Z1412,(R Z5313 u20 20),Z1412,Z1412⟩,⟨(R u45 Z2398 45),Z5980,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3243,Z6748,Z3243,Z3243⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z4654 u42 42) u48 48) u106 106),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1555 29),Z5434,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2577 49),Z6138,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3505,Z7039,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3883,Z7499,(R u1 Z102 1)⟩,⟨(R Z1145 u88 88),(R (R (R Z4852 u42 42) u72 72) u106 106),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 Z1905 109),(R (R (R Z5610 u36 36) u42 42) u106 106),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u103 Z2819 103),Z6408,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u103 Z342 103),(R (R Z4226 u42 42) u106 106),Z7719,(R u103 Z342 103)⟩,⟨Z1342,(R Z5185 u48 48),Z1342,Z1342⟩,⟨Z2073,(R (R Z5777 u36 36) u43 43),Z2073,Z2073⟩,⟨Z3038,Z6596,Z3038,Z3038⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R (R Z4442 u42 42) u106 106),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R Z1460 u76 76),(R Z5341 u20 20),(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R Z2482 u108 108),Z6020,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨(R Z3313 u124 124),(R Z6862 u64 64),(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩,⟨⟨Z933,(R Z4704 u48 48),Z933,Z933⟩,⟨(R u93 Z1593 93),(R Z5469 u36 36),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2616 113),Z6178,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3579,Z7092,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3649,Z7207,(R u65 Z20 65)⟩,⟨Z986,(R Z4773 u72 72),Z986,Z986⟩,⟨Z1712,Z5508,Z1712,Z1712⟩,⟨(R u113 Z2708 113),(R Z6230 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),(R Z4013 u72 72),Z7534,(R (R Z189 u72 72) u76 76)⟩,⟨(R Z1195 u88 88),(R (R Z4897 u48 48) u72 72),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1968,(R (R (R Z5665 u36 36) u42 42) u106 106),Z1968,Z1968⟩,⟨Z2852,Z6496,Z2852,Z2852⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4288 u20 20) u42 42) u106 106),Z7803,(R u65 Z440 65)⟩,⟨Z1370,(R (R Z5240 u42 42) u106 106),Z1370,Z1370⟩,⟨(R u45 Z2305 45),(R (R (R Z5839 u42 42) u43 43) u106 106),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R u60 (R u44 Z3068 44) 60),(R Z6672 u64 64),(R u60 (R u44 Z3068 44) 60),(R u60 (R u44 Z3068 44) 60)⟩⟩,⟨⟨(R Z745 u16 16),(R Z4514 u36 36),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u93 Z1495 93),(R (R Z5378 u20 20) u36 36),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2517 113),Z6068,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3373,Z6948,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3794,(R Z7289 u64 64),(R u1 Z37 1)⟩,⟨(R Z1040 u88 88),(R (R Z4797 u20 20) u72 72),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R (R Z1788 u36 36) u39 39),(R Z5542 u36 36),(R (R Z1788 u36 36) u39 39),(R (R Z1788 u36 36) u39 39)⟩,⟨Z2764,Z6276,Z2764,Z2764⟩⟩,⟨⟨Z262,(R Z4047 u72 72),(R Z7560 u64 64),Z262⟩,⟨(R u24 (R Z1222 u20 20) 24),(R (R Z5095 u42 42) u106 106),(R u24 (R Z1222 u20 20) 24),(R u24 (R Z1222 u20 20) 24)⟩,⟨(R u103 Z2015 103),Z5704,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R Z2890 u88 88),(R Z6532 u64 64),(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨(R Z510 u106 106),Z4336,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1396,(R (R (R Z5292 u42 42) u43 43) u106 106),Z1396,Z1396⟩,⟨(R u109 Z2328 109),(R Z5868 u48 48),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3199,(R Z6712 u64 64),Z3199,Z3199⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),(R (R Z4565 u36 36) u43 43),(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u93 Z1527 93),(R (R Z5408 u20 20) u48 48),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2550 113),Z6106,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3463,(R Z6991 u64 64),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3866,(R Z7387 u64 64),(R u65 Z69 65)⟩,⟨Z1114,(R (R (R Z4819 u42 42) u72 72) u106 106),Z1114,Z1114⟩,⟨Z1854,(R Z5575 u43 43),Z1854,Z1854⟩,⟨Z2784,Z6378,Z2784,Z2784⟩⟩,⟨⟨(R Z297 u72 72),Z4175,(R Z7696 u64 64),(R Z297 u72 72)⟩,⟨Z1321,(R (R Z5158 u42 42) u106 106),Z1321,Z1321⟩,⟨(R (R Z2053 u36 36) u39 39),(R Z5745 u48 48),(R (R Z2053 u36 36) u39 39),(R (R Z2053 u36 36) u39 39)⟩,⟨(R (R Z2993 u106 106) u124 124),(R Z6568 u64 64),(R (R Z2993 u106 106) u124 124),(R (R Z2993 u106 106) u124 124)⟩⟩,⟨⟨(R Z562 u76 76),Z4386,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u60 Z1417 60),(R (R (R Z5320 u20 20) u42 42) u106 106),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2412 109),Z5992,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3292,(R Z6763 u64 64),Z3292,Z3292⟩⟩,⟨⟨(R Z907 u20 20),(R (R Z4660 u42 42) u106 106),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u29 Z1565 29),Z5439,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2588 49),Z6150,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3531,Z7054,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3979 u72 72),Z7514,(R u65 Z116 65)⟩,⟨(R u24 Z1149 24),(R (R Z4859 u36 36) u72 72),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1924,(R Z5616 u36 36),Z1924,Z1924⟩,⟨(R u103 Z2823 103),Z6416,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u103 Z346 103),Z4238,Z7723,(R u103 Z346 103)⟩,⟨Z1347,(R Z5196 u20 20),Z1347,Z1347⟩,⟨(R u109 Z2128 109),(R Z5788 u36 36),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z3044,Z6608,Z3044,Z3044⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4450 u48 48),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R (R Z1465 u76 76) u124 124),(R (R Z5346 u20 20) u43 43),(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨(R u49 Z2493 49),(R Z6028 u64 64),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3317,Z6890,Z3317,Z3317⟩⟩,⟨⟨(R Z958 u20 20),Z4716,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1606,(R Z5475 u43 43),Z1606,Z1606⟩,⟨(R (R Z2651 u20 20) u36 36),Z6190,(R (R Z2651 u20 20) u36 36),(R (R Z2651 u20 20) u36 36)⟩,⟨Z3595,Z7120,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3690,Z7240,(R u65 Z24 65)⟩,⟨Z1019,(R (R Z4778 u43 43) u72 72),Z1019,Z1019⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z5515 u43 43),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u113 Z2720 113),Z6242,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),(R (R (R Z4023 u42 42) u72 72) u106 106),Z7540,(R (R Z193 u72 72) u76 76)⟩,⟨(R Z1199 u88 88),(R Z5068 u48 48),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1972,(R (R (R Z5687 u42 42) u43 43) u106 106),Z1972,Z1972⟩,⟨Z2867,Z6504,Z2867,Z2867⟩⟩,⟨⟨(R u65 Z452 65),(R Z4306 u20 20),Z7810,(R u65 Z452 65)⟩,⟨Z1383,(R Z5252 u43 43),Z1383,Z1383⟩,⟨(R u109 Z2315 109),(R (R (R Z5846 u42 42) u48 48) u106 106),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6680,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u80 Z755 80),(R Z4530 u43 43),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1499 93),(R (R Z5384 u20 20) u43 43),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨Z2522,Z6080,Z2522,Z2522⟩,⟨Z3385,Z6953,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3810,Z7310,(R u1 Z41 1)⟩,⟨Z1065,(R Z4801 u72 72),Z1065,Z1065⟩,⟨(R u103 Z1798 103),(R Z5547 u36 36),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨Z2772,Z6284,Z2772,Z2772⟩⟩,⟨⟨Z269,(R Z4126 u20 20),Z7580,Z269⟩,⟨(R u24 (R Z1227 u20 20) 24),(R Z5109 u43 43),(R u24 (R Z1227 u20 20) 24),(R u24 (R Z1227 u20 20) 24)⟩,⟨(R u103 Z2021 103),(R (R Z5718 u42 42) u106 106),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u49 Z2895 49),Z6540,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u12 Z518 12),(R Z4350 u48 48),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1403,(R (R Z5297 u42 42) u106 106),Z1403,Z1403⟩,⟨(R u45 Z2339 45),Z5954,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3208,Z6720,Z3208,Z3208⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R Z4584 u36 36),(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u93 Z1531 93),Z5420,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2554 113),Z6118,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3488,Z7014,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z88,Z3875,(R Z7396 u64 64),Z88⟩,⟨Z1131,(R Z4825 u72 72),Z1131,Z1131⟩,⟨Z1863,(R Z5580 u48 48),Z1863,Z1863⟩,⟨Z2796,Z6386,Z2796,Z2796⟩⟩,⟨⟨Z308,Z4188,(R Z7704 u64 64),Z308⟩,⟨Z1328,(R (R Z5174 u42 42) u106 106),Z1328,Z1328⟩,⟨(R u103 Z2058 103),(R (R (R Z5754 u36 36) u42 42) u106 106),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R Z2997 u106 106),Z6580,(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩,⟨⟨(R u44 (R u12 Z569 12) 44),(R Z4402 u48 48),(R u44 (R u12 Z569 12) 44),(R u44 (R u12 Z569 12) 44)⟩,⟨(R u12 Z1425 12),(R Z5327 u20 20),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6000,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3299,Z6798,Z3299,Z3299⟩⟩,⟨⟨Z923,(R (R Z4671 u42 42) u106 106),Z923,Z923⟩,⟨(R u29 Z1569 29),(R Z5458 u43 43),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2602 113),Z6158,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3547,Z7082,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z3988 u20 20) u72 72),Z7519,(R u65 Z126 65)⟩,⟨(R u24 Z1158 24),(R (R Z4864 u36 36) u72 72),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1943,(R (R (R Z5633 u42 42) u48 48) u106 106),Z1943,Z1943⟩,⟨(R u103 Z2830 103),Z6428,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z357,Z4248,Z7727,Z357⟩,⟨Z1351,(R (R Z5203 u20 20) u48 48),Z1351,Z1351⟩,⟨Z2231,(R (R Z5800 u42 42) u106 106),Z2231,Z2231⟩,⟨(R Z3048 u124 124),Z6616,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨Z671,Z4466,Z671,Z671⟩,⟨(R u29 Z1483 29),(R (R Z5357 u20 20) u43 43),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u49 Z2505 49),Z6034,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3321,(R Z6900 u64 64),Z3321,Z3321⟩⟩,⟨⟨Z967,Z4732,Z967,Z967⟩,⟨(R u80 Z1644 80),(R (R (R Z5489 u42 42) u48 48) u106 106),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2666,Z6198,Z2666,Z2666⟩,⟨Z3615,(R Z7127 u64 64),Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3633,Z7177,(R u1 Z6 1)⟩,⟨Z972,(R (R Z4763 u48 48) u72 72),Z972,Z972⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5495 u43 43),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2676 u124 124),Z6212,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z139,(R Z3996 u72 72),Z7525,Z139⟩,⟨Z1186,(R Z4872 u72 72),Z1186,Z1186⟩,⟨Z1956,(R Z5639 u43 43),Z1956,Z1956⟩,⟨Z2840,Z6438,Z2840,Z2840⟩⟩,⟨⟨Z366,(R Z4258 u20 20),(R Z7732 u64 64),Z366⟩,⟨Z1356,(R Z5216 u43 43),Z1356,Z1356⟩,⟨(R Z2239 u108 108),(R Z5806 u43 43),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u60 (R u44 Z3055 44) 60),Z6656,(R u60 (R u44 Z3055 44) 60),(R u60 (R u44 Z3055 44) 60)⟩⟩,⟨⟨(R u80 Z708 80),(R Z4494 u48 48),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1488 93),(R (R Z5368 u20 20) u48 48),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2510 113),Z6050,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3341,Z6912,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3741,(R Z7256 u64 64),(R u65 Z29 65)⟩,⟨Z1030,(R (R Z4788 u20 20) u72 72),Z1030,Z1030⟩,⟨(R Z1760 u106 106),Z5528,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2748,Z6258,Z2748,Z2748⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4030 u48 48) u72 72),(R Z7545 u64 64),(R u65 Z232 65)⟩,⟨(R u24 Z1209 24),(R (R Z5082 u20 20) u43 43),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R u103 Z2004 103),(R (R Z5693 u43 43) u48 48),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2874,Z6518,Z2874,Z2874⟩⟩,⟨⟨(R u12 Z471 12),Z4318,(R Z7841 u64 64),(R u12 Z471 12)⟩,⟨Z1389,(R (R Z5271 u36 36) u43 43),Z1389,Z1389⟩,⟨(R u109 Z2320 109),(R (R Z5855 u43 43) u48 48),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3180 u64 64),Z6692,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z767,Z4546,Z767,Z767⟩,⟨(R u29 Z1504 29),(R (R (R Z5399 u20 20) u42 42) u106 106),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2527 49),Z6090,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3452,(R Z6958 u64 64),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3821,Z7330,(R u65 Z62 65)⟩,⟨(R u93 Z1083 93),(R (R Z4807 u43 43) u72 72),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u103 Z1810 103),Z5557,(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨Z2777,Z6352,Z2777,Z2777⟩⟩,⟨⟨Z290,Z4138,(R Z7611 u64 64),Z290⟩,⟨(R u93 Z1286 93),(R (R Z5131 u42 42) u106 106),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 Z2026 103),(R (R Z5736 u42 42) u106 106),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u113 Z2934 113),Z6554,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z555,Z4364,Z555,Z555⟩,⟨Z1409,(R Z5303 u48 48),Z1409,Z1409⟩,⟨(R u109 Z2364 109),Z5974,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R Z3235 u64 64),Z6737,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4608,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1536 93),Z5427,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨Z2574,Z6132,Z2574,Z2574⟩,⟨Z3498,(R Z7033 u64 64),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3880,Z7495,(R u1 Z99 1)⟩,⟨(R Z1142 u88 88),(R (R (R Z4842 u42 42) u72 72) u106 106),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z1869 u108 108),(R Z5593 u48 48),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u103 Z2816 103),Z6396,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R Z325 u39 39),Z4206,Z7710,(R Z325 u39 39)⟩,⟨Z1336,(R Z5181 u43 43),Z1336,Z1336⟩,⟨Z2067,(R (R (R Z5773 u36 36) u42 42) u106 106),Z2067,Z2067⟩,⟨(R u60 Z3006 60),Z6590,(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨(R u44 (R u12 Z580 12) 44),Z4418,(R u44 (R u12 Z580 12) 44),(R u44 (R u12 Z580 12) 44)⟩,⟨Z1441,(R (R (R Z5333 u20 20) u42 42) u106 106),Z1441,Z1441⟩,⟨(R u80 Z2476 80),Z6014,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3310,Z6837,Z3310,Z3310⟩⟩,⟨⟨Z930,(R Z4694 u48 48),Z930,Z930⟩,⟨(R u93 Z1590 93),(R (R (R Z5466 u36 36) u42 42) u106 106),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2613 113),(R Z6168 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3572,Z7089,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3642,Z7204,(R u1 Z11 1)⟩,⟨Z983,(R Z4770 u72 72),Z983,Z983⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5501 u48 48),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2680 u124 124),Z6220,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z177,(R Z4008 u72 72),(R Z7530 u64 64),Z177⟩,⟨Z1192,(R (R (R Z4887 u42 42) u72 72) u106 106),Z1192,Z1192⟩,⟨Z1963,Z5654,Z1963,Z1963⟩,⟨Z2846,(R Z6446 u64 64),Z2846,Z2846⟩⟩,⟨⟨Z406,(R (R Z4274 u20 20) u36 36),(R Z7765 u64 64),Z406⟩,⟨Z1360,(R Z5229 u43 43),Z1360,Z1360⟩,⟨(R u45 Z2299 45),Z5813,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u60 (R u44 Z3062 44) 60),Z6664,(R u60 (R u44 Z3062 44) 60),(R u60 (R u44 Z3062 44) 60)⟩⟩,⟨⟨Z715,Z4508,Z715,Z715⟩,⟨(R u93 Z1492 93),(R (R (R (R Z5375 u20 20) u36 36) u42 42) u106 106),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2514 113),Z6062,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3357,Z6927,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3767,Z7279,(R u65 Z34 65)⟩,⟨(R Z1037 u88 88),(R (R (R Z4793 u20 20) u43 43) u72 72),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1765,(R Z5537 u48 48),Z1765,Z1765⟩,⟨Z2757,Z6270,Z2757,Z2757⟩⟩,⟨⟨Z255,(R Z4042 u72 72),Z7555,Z255⟩,⟨(R u24 Z1216 24),Z5089,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨(R u103 Z2009 103),(R Z5698 u48 48),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2883,Z6528,Z2883,Z2883⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4331 u36 36),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1393,(R (R Z5278 u42 42) u106 106),Z1393,Z1393⟩,⟨(R u109 Z2324 109),(R Z5862 u43 43),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3195,(R Z6700 u64 64),Z3195,Z3195⟩⟩,⟨⟨(R u80 Z813 80),(R Z4556 u36 36),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u29 Z1508 29),(R (R Z5404 u20 20) u43 43),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u49 Z2531 49),(R Z6098 u64 64),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3458,Z6987,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3854,(R Z7352 u64 64),(R u65 Z66 65)⟩,⟨(R u24 Z1107 24),(R Z4815 u72 72),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1848,(R (R Z5570 u42 42) u106 106),Z1848,Z1848⟩,⟨Z2781,Z6364,Z2781,Z2781⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z4163 u42 42) u106 106),Z7689,(R Z294 u72 72)⟩,⟨(R u93 Z1299 93),(R Z5143 u48 48),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2030,(R Z5741 u43 43),Z2030,Z2030⟩,⟨(R u60 Z2959 60),Z6562,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R Z559 u76 76),Z4378,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1413,(R Z5316 u20 20),Z1413,Z1413⟩,⟨(R u109 Z2409 109),Z5986,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3260,Z6753,Z3260,Z3260⟩⟩,⟨⟨Z883,(R (R (R Z4655 u42 42) u48 48) u106 106),Z883,Z883⟩,⟨(R u29 Z1556 29),(R (R Z5436 u42 42) u106 106),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2578 49),Z6140,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3506,Z7042,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3885,(R Z7500 u64 64),(R u1 Z103 1)⟩,⟨Z1146,(R (R Z4854 u48 48) u72 72),Z1146,Z1146⟩,⟨(R u109 Z1906 109),(R (R Z5612 u36 36) u48 48),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2820,Z6410,Z2820,Z2820⟩⟩,⟨⟨Z343,(R (R Z4227 u42 42) u106 106),Z7720,Z343⟩,⟨Z1343,(R Z5186 u48 48),Z1343,Z1343⟩,⟨(R Z2082 u72 72),(R (R Z5778 u36 36) u43 43),(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨Z3041,(R Z6598 u64 64),Z3041,Z3041⟩⟩,⟨⟨Z618,(R (R Z4443 u42 42) u106 106),Z618,Z618⟩,⟨(R (R Z1462 u76 76) u124 124),(R (R Z5342 u20 20) u36 36),(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u49 Z2490 49),Z6022,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3314,Z6876,Z3314,Z3314⟩⟩,⟨⟨Z934,(R Z4706 u48 48),Z934,Z934⟩,⟨(R u93 Z1594 93),(R Z5471 u36 36),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2617 113),Z6180,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3589,Z7093,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3651,Z7209,(R u65 Z21 65)⟩,⟨Z988,(R (R Z4774 u36 36) u72 72),Z988,Z988⟩,⟨(R (R Z1733 u36 36) u42 42),(R Z5511 u36 36),(R (R Z1733 u36 36) u42 42),(R (R Z1733 u36 36) u42 42)⟩,⟨(R u113 Z2713 113),(R Z6232 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z190 u72 72),(R Z4014 u72 72),Z7536,(R Z190 u72 72)⟩,⟨(R Z1196 u88 88),(R Z5057 u20 20),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1969,(R (R Z5667 u36 36) u48 48),Z1969,Z1969⟩,⟨(R u24 Z2853 24),Z6498,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4294 u20 20) u48 48),Z7804,(R u65 Z441 65)⟩,⟨Z1380,(R Z5241 u43 43),Z1380,Z1380⟩,⟨(R u45 Z2312 45),(R (R (R Z5842 u42 42) u43 43) u106 106),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u60 (R u44 Z3072 44) 60),Z6674,(R u60 (R u44 Z3072 44) 60),(R u60 (R u44 Z3072 44) 60)⟩⟩,⟨⟨(R Z747 u16 16),Z4518,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1496 93),(R (R Z5380 u20 20) u36 36),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2518 113),Z6070,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3375,Z6949,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3795,(R Z7291 u64 64),(R u1 Z38 1)⟩,⟨(R Z1041 u88 88),(R (R Z4798 u20 20) u72 72),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R (R Z1789 u36 36) u43 43),(R (R (R Z5544 u36 36) u42 42) u106 106),(R (R Z1789 u36 36) u43 43),(R (R Z1789 u36 36) u43 43)⟩,⟨Z2769,Z6278,Z2769,Z2769⟩⟩,⟨⟨Z263,Z4122,Z7562,Z263⟩,⟨(R u24 (R Z1223 u20 20) 24),(R Z5096 u43 43),(R u24 (R Z1223 u20 20) 24),(R u24 (R Z1223 u20 20) 24)⟩,⟨(R u103 Z2016 103),(R (R (R Z5710 u36 36) u42 42) u106 106),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R Z2891 u88 88),Z6534,(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R Z4342 u42 42) u106 106),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1400,(R (R (R Z5293 u42 42) u48 48) u106 106),Z1400,Z1400⟩,⟨Z2329,Z5871,Z2329,Z2329⟩,⟨Z3205,Z6713,Z3205,Z3205⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R (R Z4570 u36 36) u48 48),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u93 Z1528 93),(R (R Z5410 u20 20) u48 48),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2551 113),Z6108,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3464,Z6996,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3868,Z7390,(R u65 Z70 65)⟩,⟨Z1120,(R (R Z4820 u43 43) u72 72),Z1120,Z1120⟩,⟨Z1856,(R Z5576 u43 43),Z1856,Z1856⟩,⟨Z2785,Z6380,Z2785,Z2785⟩⟩,⟨⟨Z298,Z4182,Z7697,Z298⟩,⟨Z1322,(R Z5159 u43 43),Z1322,Z1322⟩,⟨(R (R Z2054 u39 39) u48 48),(R Z5746 u48 48),(R (R Z2054 u39 39) u48 48),(R (R Z2054 u39 39) u48 48)⟩,⟨(R Z2994 u124 124),Z6570,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R Z563 u76 76),Z4388,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u12 Z1419 12),(R (R Z5321 u20 20) u43 43),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u109 (R u103 Z2419 103) 109),Z5994,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3293,Z6768,Z3293,Z3293⟩⟩,⟨⟨Z920,(R (R Z4666 u42 42) u106 106),Z920,Z920⟩,⟨(R u29 Z1566 29),Z5445,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2589 49),Z6152,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3536,Z7055,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3982 u72 72),Z7516,(R u65 Z117 65)⟩,⟨(R u24 Z1152 24),(R (R (R (R Z4861 u36 36) u42 42) u72 72) u106 106),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z1936,(R (R Z5618 u42 42) u106 106),Z1936,Z1936⟩,⟨(R u103 Z2827 103),Z6418,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R Z347 u72 72),Z4239,Z7724,(R Z347 u72 72)⟩,⟨Z1348,(R (R Z5198 u20 20) u36 36),Z1348,Z1348⟩,⟨(R Z2133 u106 106),(R (R (R Z5796 u42 42) u43 43) u106 106),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3045,Z6610,Z3045,Z3045⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4452 u48 48),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1469 29),(R (R Z5347 u20 20) u48 48),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u49 Z2494 49),Z6029,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3318,Z6893,Z3318,Z3318⟩⟩,⟨⟨(R Z959 u20 20),Z4718,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R (R Z1629 u16 16) u64 64),(R Z5476 u48 48),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨Z2660,Z6192,Z2660,Z2660⟩,⟨Z3596,Z7122,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3691,Z7244,(R u65 Z25 65)⟩,⟨Z1023,(R (R Z4784 u20 20) u72 72),Z1023,Z1023⟩,⟨Z1750,(R Z5516 u48 48),Z1750,Z1750⟩,⟨Z2731,Z6244,Z2731,Z2731⟩⟩,⟨⟨Z194,(R (R (R Z4024 u42 42) u72 72) u106 106),Z7541,Z194⟩,⟨Z1200,(R Z5073 u20 20),Z1200,Z1200⟩,⟨Z1973,(R (R (R Z5688 u42 42) u48 48) u106 106),Z1973,Z1973⟩,⟨Z2868,Z6510,Z2868,Z2868⟩⟩,⟨⟨Z455,(R Z4308 u20 20),(R Z7817 u64 64),Z455⟩,⟨Z1384,(R Z5253 u48 48),Z1384,Z1384⟩,⟨(R u109 Z2316 109),(R (R Z5848 u42 42) u106 106),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6682,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u80 Z756 80),(R Z4531 u43 43),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨Z1500,(R (R Z5385 u20 20) u48 48),Z1500,Z1500⟩,⟨(R u49 Z2523 49),Z6082,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3395,Z6954,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3811,Z7311,(R u1 Z42 1)⟩,⟨(R u93 Z1070 93),(R Z4802 u72 72),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1799,(R Z5549 u36 36),Z1799,Z1799⟩,⟨Z2773,Z6288,Z2773,Z2773⟩⟩,⟨⟨Z270,Z4130,Z7582,Z270⟩,⟨Z1254,(R Z5110 u48 48),Z1254,Z1254⟩,⟨(R u103 Z2022 103),(R Z5720 u48 48),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u113 Z2921 113),Z6546,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z524,(R Z4352 u48 48),Z524,Z524⟩,⟨Z1404,(R (R Z5298 u43 43) u48 48),Z1404,Z1404⟩,⟨(R u109 Z2357 109),Z5956,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3209,Z6723,Z3209,Z3209⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4594 u42 42) u106 106),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1532 93),(R Z5421 u36 36),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2555 113),Z6120,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3489,(R Z7015 u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3876,Z7490,(R u1 Z89 1)⟩,⟨Z1138,(R (R Z4828 u36 36) u72 72),Z1138,Z1138⟩,⟨(R Z1865 u108 108),Z5583,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2805,Z6388,Z2805,Z2805⟩⟩,⟨⟨Z321,(R Z4190 u20 20),Z7706,Z321⟩,⟨Z1329,(R (R Z5176 u42 42) u106 106),Z1329,Z1329⟩,⟨(R u103 Z2059 103),(R Z5757 u36 36),(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R (R Z2998 u106 106) u124 124),Z6582,(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R u12 Z573 12),(R Z4404 u48 48),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u60 Z1426 60),(R Z5328 u20 20),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6006,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3300,Z6807,Z3300,Z3300⟩⟩,⟨⟨Z924,(R Z4678 u43 43),Z924,Z924⟩,⟨(R u93 Z1580 93),(R Z5459 u48 48),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2603 113),Z6160,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3563,Z7084,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3990 u72 72),Z7520,(R u65 Z127 65)⟩,⟨Z1160,(R (R Z4866 u36 36) u72 72),Z1160,Z1160⟩,⟨Z1946,(R (R Z5634 u42 42) u106 106),Z1946,Z1946⟩,⟨Z2831,Z6430,Z2831,Z2831⟩⟩,⟨⟨(R u24 Z359 24),Z4251,Z7728,(R u24 Z359 24)⟩,⟨Z1352,Z5208,Z1352,Z1352⟩,⟨Z2235,(R (R Z5801 u42 42) u106 106),Z2235,Z2235⟩,⟨(R Z3049 u124 124),Z6620,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R Z692 u16 16),Z4467,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1484 93),(R (R Z5358 u20 20) u48 48),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2506 113),Z6036,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3327,Z6901,Z3327,Z3327⟩⟩,⟨⟨Z968,(R (R Z4752 u20 20) u72 72),Z968,Z968⟩,⟨(R u80 Z1648 80),(R (R Z5490 u42 42) u106 106),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨Z2667,Z6200,Z2667,Z2667⟩,⟨Z3616,(R Z7136 u64 64),Z3616,Z3616⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3635,Z7180,(R u1 Z7 1)⟩,⟨Z979,(R Z4764 u72 72),Z979,Z979⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5497 u43 43),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2677,Z6214,Z2677,Z2677⟩⟩,⟨⟨Z141,(R Z3998 u72 72),Z7526,Z141⟩,⟨Z1187,(R (R (R (R Z4883 u42 42) u43 43) u72 72) u106 106),Z1187,Z1187⟩,⟨Z1957,(R Z5643 u48 48),Z1957,Z1957⟩,⟨Z2841,Z6440,Z2841,Z2841⟩⟩,⟨⟨(R u24 Z369 24),(R Z4262 u20 20),(R Z7747 u64 64),(R u24 Z369 24)⟩,⟨Z1357,(R Z5217 u48 48),Z1357,Z1357⟩,⟨(R Z2240 u108 108),(R Z5807 u48 48),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u60 Z3056 60),Z6658,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u80 Z709 80),(R Z4496 u48 48),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u93 Z1489 93),(R Z5369 u20 20),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2511 113),Z6052,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3351,(R Z6916 u64 64),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3756,Z7259,(R u65 Z30 65)⟩,⟨Z1031,(R (R (R Z4789 u20 20) u36 36) u72 72),Z1031,Z1031⟩,⟨Z1761,(R Z5532 u36 36),Z1761,Z1761⟩,⟨Z2749,Z6260,Z2749,Z2749⟩⟩,⟨⟨(R u65 Z233 65),(R Z4033 u72 72),Z7552,(R u65 Z233 65)⟩,⟨(R u24 Z1210 24),(R (R Z5083 u20 20) u48 48),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨(R u103 Z2006 103),(R Z5694 u43 43),(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z2877,Z6520,Z2877,Z2877⟩⟩,⟨⟨Z491,Z4322,Z7844,Z491⟩,⟨Z1390,(R (R Z5272 u36 36) u48 48),Z1390,Z1390⟩,⟨(R u109 Z2321 109),(R (R Z5856 u43 43) u48 48),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3181 u64 64),Z6694,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z776,Z4550,Z776,Z776⟩,⟨(R u29 Z1505 29),(R (R (R Z5401 u20 20) u42 42) u106 106),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2528 49),Z6092,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3454,(R Z6970 u64 64),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3824,(R Z7331 u64 64),(R u65 Z63 65)⟩,⟨Z1091,(R (R Z4808 u48 48) u72 72),Z1091,Z1091⟩,⟨Z1815,(R (R (R Z5566 u42 42) u43 43) u106 106),Z1815,Z1815⟩,⟨Z2778,Z6358,Z2778,Z2778⟩⟩,⟨⟨Z291,Z4146,Z7625,Z291⟩,⟨(R u93 Z1287 93),(R Z5132 u43 43),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u103 Z2027 103),(R (R Z5737 u42 42) u106 106),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u113 Z2939 113),Z6556,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z556,Z4366,Z556,Z556⟩,⟨Z1410,(R Z5305 u48 48),Z1410,Z1410⟩,⟨(R u109 Z2365 109),Z5976,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3237,Z6740,Z3237,Z3237⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4618,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1553,Z5430,Z1553,Z1553⟩,⟨Z2575,Z6134,Z2575,Z2575⟩,⟨Z3500,(R Z7035 u64 64),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3881,Z7497,(R u1 Z100 1)⟩,⟨(R Z1143 u88 88),(R Z4848 u72 72),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z1870 u108 108),(R Z5603 u48 48),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2817,(R Z6398 u64 64),Z2817,Z2817⟩⟩,⟨⟨Z340,Z4210,(R Z7711 u64 64),Z340⟩,⟨Z1337,(R Z5182 u43 43),Z1337,Z1337⟩,⟨Z2068,(R (R (R Z5774 u36 36) u43 43) u48 48),Z2068,Z2068⟩,⟨(R Z3025 u43 43),Z6592,(R Z3025 u43 43),(R Z3025 u43 43)⟩⟩,⟨⟨(R u44 (R u12 Z581 12) 44),Z4422,(R u44 (R u12 Z581 12) 44),(R u44 (R u12 Z581 12) 44)⟩,⟨Z1444,(R (R Z5335 u20 20) u48 48),Z1444,Z1444⟩,⟨(R u80 Z2477 80),Z6016,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨(R Z3311 u124 124),(R Z6838 u64 64),(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩,⟨⟨Z931,(R Z4696 u48 48),Z931,Z931⟩,⟨(R u93 Z1591 93),(R (R Z5467 u36 36) u43 43),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2614 113),Z6170,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3574,Z7090,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3644,Z7205,(R u1 Z18 1)⟩,⟨Z984,(R Z4771 u72 72),Z984,Z984⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5502 u48 48),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2681,Z6224,Z2681,Z2681⟩⟩,⟨⟨Z183,(R (R Z4009 u36 36) u72 72),Z7531,Z183⟩,⟨Z1193,(R (R (R Z4888 u42 42) u72 72) u106 106),Z1193,Z1193⟩,⟨Z1966,(R Z5657 u43 43),Z1966,Z1966⟩,⟨(R u24 Z2847 24),(R Z6448 u64 64),(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4276 u20 20) u36 36),Z7789,(R u1 Z408 1)⟩,⟨Z1368,(R Z5230 u48 48),Z1368,Z1368⟩,⟨(R u45 Z2300 45),Z5816,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u60 (R u44 Z3066 44) 60),Z6666,(R u60 (R u44 Z3066 44) 60),(R u60 (R u44 Z3066 44) 60)⟩⟩,⟨⟨Z722,Z4510,Z722,Z722⟩,⟨(R u93 Z1493 93),(R (R (R Z5376 u20 20) u36 36) u43 43),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2515 113),Z6064,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3359,(R Z6931 u64 64),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z35,Z3774,(R Z7282 u64 64),Z35⟩,⟨(R Z1038 u88 88),(R (R (R Z4794 u20 20) u48 48) u72 72),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R (R (R Z1786 u36 36) u39 39) u43 43),Z5538,(R (R (R Z1786 u36 36) u39 39) u43 43),(R (R (R Z1786 u36 36) u39 39) u43 43)⟩,⟨Z2762,Z6272,Z2762,Z2762⟩⟩,⟨⟨Z256,(R Z4044 u72 72),(R Z7556 u64 64),Z256⟩,⟨(R u24 Z1217 24),(R Z5092 u36 36),(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨(R u103 Z2010 103),(R Z5700 u48 48),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R Z2888 u88 88),(R Z6529 u64 64),(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z4332 u36 36),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1394,(R Z5279 u43 43),Z1394,Z1394⟩,⟨(R u109 Z2325 109),(R Z5864 u48 48),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3196,Z6704,Z3196,Z3196⟩⟩,⟨⟨(R u80 Z819 80),(R (R (R Z4563 u36 36) u42 42) u106 106),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u29 Z1509 29),(R (R Z5406 u20 20) u43 43),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u49 Z2532 49),(R Z6099 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3460,Z6989,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3856,(R Z7361 u64 64),(R u65 Z67 65)⟩,⟨(R u24 Z1108 24),(R (R Z4816 u36 36) u72 72),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1850,(R (R Z5572 u43 43) u48 48),Z1850,Z1850⟩,⟨Z2782,Z6366,Z2782,Z2782⟩⟩,⟨⟨(R Z295 u72 72),(R Z4172 u48 48),Z7692,(R Z295 u72 72)⟩,⟨Z1304,(R Z5148 u36 36),Z1304,Z1304⟩,⟨Z2046,(R Z5742 u43 43),Z2046,Z2046⟩,⟨Z2979,Z6564,Z2979,Z2979⟩⟩,⟨⟨(R Z560 u76 76),(R Z4382 u36 36),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1414,(R (R Z5317 u20 20) u36 36),Z1414,Z1414⟩,⟨(R u109 (R u103 Z2410 103) 109),Z5988,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3261,Z6756,Z3261,Z3261⟩⟩,⟨⟨(R Z904 u20 20),(R (R (R Z4656 u42 42) u48 48) u106 106),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u29 Z1557 29),(R Z5437 u43 43),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2579 49),Z6146,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3517,Z7045,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3886,Z7512,(R u1 Z104 1)⟩,⟨(R Z1147 u88 88),(R Z4855 u72 72),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5613 u36 36),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u103 Z2821 103),Z6412,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u103 Z344 103),(R Z4234 u48 48),Z7721,(R u103 Z344 103)⟩,⟨Z1344,Z5189,Z1344,Z1344⟩,⟨(R u109 Z2121 109),(R (R Z5782 u36 36) u48 48),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3042,(R Z6600 u64 64),Z3042,Z3042⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4444 u42 42) u106 106),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R (R Z1463 u76 76) u124 124),(R Z5343 u20 20),(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨(R u49 Z2491 49),Z6024,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R Z3315 u124 124),(R Z6882 u64 64),(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩,⟨⟨Z936,(R Z4708 u48 48),Z936,Z936⟩,⟨(R u93 Z1595 93),(R Z5472 u36 36),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2628,Z6182,Z2628,Z2628⟩,⟨Z3591,(R Z7094 u64 64),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3675,Z7221,(R u65 Z22 65)⟩,⟨Z1017,(R Z4775 u72 72),Z1017,Z1017⟩,⟨(R (R Z1734 u36 36) u42 42),Z5512,(R (R Z1734 u36 36) u42 42),(R (R Z1734 u36 36) u42 42)⟩,⟨(R u113 Z2714 113),Z6238,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z191 u76 76),(R Z4016 u72 72),Z7537,(R Z191 u76 76)⟩,⟨(R Z1197 u88 88),(R (R Z5066 u42 42) u106 106),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1970,(R Z5674 u43 43),Z1970,Z1970⟩,⟨(R u24 Z2856 24),Z6500,(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4296 u20 20) u48 48),(R Z7807 u64 64),(R u65 Z446 65)⟩,⟨Z1381,(R Z5242 u48 48),Z1381,Z1381⟩,⟨(R u109 Z2313 109),(R (R (R Z5843 u42 42) u48 48) u106 106),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6676,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4526 u42 42) u106 106),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1497 93),(R (R Z5381 u20 20) u36 36),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2519 113),Z6072,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3382,Z6950,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3799,(R Z7292 u64 64),(R u1 Z39 1)⟩,⟨Z1042,(R Z4799 u72 72),Z1042,Z1042⟩,⟨(R u103 Z1796 103),(R (R Z5545 u36 36) u43 43),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2770,Z6280,Z2770,Z2770⟩⟩,⟨⟨Z267,Z4123,(R Z7563 u64 64),Z267⟩,⟨(R u24 (R Z1224 u20 20) 24),(R Z5097 u48 48),(R u24 (R Z1224 u20 20) 24),(R u24 (R Z1224 u20 20) 24)⟩,⟨(R u103 Z2019 103),(R (R Z5712 u36 36) u48 48),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R Z2892 u88 88),Z6536,(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨Z512,(R (R Z4343 u42 42) u106 106),Z512,Z512⟩,⟨Z1401,(R (R Z5294 u42 42) u106 106),Z1401,Z1401⟩,⟨(R u45 Z2337 45),Z5875,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3206,Z6714,Z3206,Z3206⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),(R Z4574 u36 36),(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u93 Z1529 93),(R (R Z5411 u20 20) u48 48),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2552 113),Z6114,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3465,(R Z7000 u64 64),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3873,(R Z7391 u64 64),(R u65 Z71 65)⟩,⟨Z1127,(R (R Z4821 u48 48) u72 72),Z1127,Z1127⟩,⟨Z1857,(R Z5577 u48 48),Z1857,Z1857⟩,⟨Z2786,Z6382,Z2786,Z2786⟩⟩,⟨⟨(R Z299 u72 72),Z4183,Z7699,(R Z299 u72 72)⟩,⟨Z1323,(R Z5160 u48 48),Z1323,Z1323⟩,⟨(R (R (R Z2055 u36 36) u39 39) u48 48),Z5748,(R (R (R Z2055 u36 36) u39 39) u48 48),(R (R (R Z2055 u36 36) u39 39) u48 48)⟩,⟨(R (R Z2995 u106 106) u124 124),Z6572,(R (R Z2995 u106 106) u124 124),(R (R Z2995 u106 106) u124 124)⟩⟩,⟨⟨(R u12 Z567 12),(R (R Z4394 u42 42) u106 106),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u60 Z1420 60),(R (R Z5322 u20 20) u48 48),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2420 109),Z5996,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3294,Z6771,Z3294,Z3294⟩⟩,⟨⟨Z921,(R (R Z4667 u42 42) u106 106),Z921,Z921⟩,⟨(R u29 Z1567 29),(R Z5448 u43 43),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2590 49),Z6154,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3545,Z7057,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z3983 u72 72),Z7517,(R u65 Z118 65)⟩,⟨(R u24 Z1154 24),(R (R (R Z4862 u36 36) u43 43) u72 72),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1937,(R Z5619 u43 43),Z1937,Z1937⟩,⟨Z2828,Z6420,Z2828,Z2828⟩⟩,⟨⟨Z354,Z4246,Z7725,Z354⟩,⟨Z1349,(R (R (R Z5201 u20 20) u42 42) u106 106),Z1349,Z1349⟩,⟨Z2229,(R (R (R Z5797 u42 42) u48 48) u106 106),Z2229,Z2229⟩,⟨(R Z3046 u124 124),Z6612,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4454,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1473 29),(R Z5352 u20 20),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2497 49),Z6030,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3319,Z6898,Z3319,Z3319⟩⟩,⟨⟨(R Z960 u20 20),Z4719,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u80 Z1638 80),Z5477,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2661,Z6194,Z2661,Z2661⟩,⟨Z3613,Z7125,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3694,Z7245,(R u65 Z26 65)⟩,⟨Z1024,(R (R Z4785 u20 20) u72 72),Z1024,Z1024⟩,⟨Z1751,(R Z5522 u36 36),Z1751,Z1751⟩,⟨Z2734,Z6252,Z2734,Z2734⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4026 u43 43) u72 72),Z7542,(R u1 Z195 1)⟩,⟨(R u24 Z1203 24),(R (R Z5078 u20 20) u36 36),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z1974,(R (R Z5689 u42 42) u106 106),Z1974,Z1974⟩,⟨Z2869,Z6512,Z2869,Z2869⟩⟩,⟨⟨Z459,(R Z4310 u20 20),Z7833,Z459⟩,⟨Z1385,(R (R Z5261 u42 42) u106 106),Z1385,Z1385⟩,⟨(R u109 Z2317 109),(R (R Z5849 u42 42) u106 106),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6684,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u80 Z757 80),(R Z4534 u48 48),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u29 Z1501 29),(R Z5386 u20 20),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2524 49),Z6084,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3432,Z6955,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3813,Z7312,(R u1 Z43 1)⟩,⟨(R u93 Z1076 93),(R (R Z4803 u36 36) u72 72),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1800,(R Z5553 u43 43),Z1800,Z1800⟩,⟨Z2774,(R Z6290 u64 64),Z2774,Z2774⟩⟩,⟨⟨Z281,Z4132,Z7585,Z281⟩,⟨(R u29 Z1255 29),(R (R Z5120 u42 42) u106 106),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2023 103),(R (R (R Z5732 u42 42) u43 43) u106 106),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u113 Z2927 113),Z6548,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z550,Z4354,Z550,Z550⟩,⟨Z1406,(R Z5299 u43 43),Z1406,Z1406⟩,⟨(R u109 Z2358 109),Z5958,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3211,(R Z6730 u64 64),Z3211,Z3211⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4595 u42 42) u106 106),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1533 93),Z5422,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2556 113),Z6126,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3491,(R Z7026 u64 64),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3877,Z7491,(R u1 Z90 1)⟩,⟨Z1139,(R (R (R Z4831 u42 42) u72 72) u106 106),Z1139,Z1139⟩,⟨(R Z1866 u108 108),Z5587,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R Z2810 u39 39),Z6390,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R Z322 u39 39),Z4194,Z7707,(R Z322 u39 39)⟩,⟨Z1330,(R (R Z5177 u42 42) u106 106),Z1330,Z1330⟩,⟨(R u103 Z2061 103),(R (R (R (R Z5769 u36 36) u42 42) u48 48) u106 106),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2999,Z6584,Z2999,Z2999⟩⟩,⟨⟨(R u44 (R u12 Z574 12) 44),Z4406,(R u44 (R u12 Z574 12) 44),(R u44 (R u12 Z574 12) 44)⟩,⟨(R u60 (R u12 Z1429 12) 60),(R Z5329 u20 20),(R u60 (R u12 Z1429 12) 60),(R u60 (R u12 Z1429 12) 60)⟩,⟨(R u109 Z2424 109),Z6008,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3304,Z6831,Z3304,Z3304⟩⟩,⟨⟨Z925,(R Z4679 u43 43),Z925,Z925⟩,⟨(R u93 Z1581 93),Z5460,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u113 Z2604 113),Z6162,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3564,Z7085,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3991 u72 72),(R Z7521 u64 64),(R u65 Z128 65)⟩,⟨Z1161,(R (R (R Z4869 u42 42) u72 72) u106 106),Z1161,Z1161⟩,⟨Z1947,(R (R Z5636 u42 42) u106 106),Z1947,Z1947⟩,⟨(R u103 Z2832 103),Z6432,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z360,(R Z4254 u20 20),(R Z7729 u64 64),Z360⟩,⟨Z1353,Z5211,Z1353,Z1353⟩,⟨(R Z2236 u108 108),(R (R Z5802 u43 43) u48 48),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z3050 u124 124),Z6624,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R Z693 u16 16),Z4470,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1485 93),(R (R Z5363 u20 20) u36 36),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2507 113),Z6038,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3328,Z6903,Z3328,Z3328⟩⟩,⟨⟨Z969,(R Z4753 u72 72),Z969,Z969⟩,⟨(R u80 Z1651 80),(R (R Z5492 u42 42) u106 106),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2670,Z6202,Z2670,Z2670⟩,⟨Z3619,(R Z7151 u64 64),Z3619,Z3619⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42644 ok42644)
