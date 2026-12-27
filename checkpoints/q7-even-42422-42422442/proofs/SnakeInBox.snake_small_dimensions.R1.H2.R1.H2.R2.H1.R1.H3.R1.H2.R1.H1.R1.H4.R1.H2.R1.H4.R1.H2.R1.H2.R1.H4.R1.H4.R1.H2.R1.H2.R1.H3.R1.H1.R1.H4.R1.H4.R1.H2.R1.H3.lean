import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1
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
private def s28863 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 954870334661230632) (lf 57349) (lf 57349)) (node (lf 532521) (lf 963882476215304222) (lf 532521) (lf 532521)) (node (lf 2056403) (lf 7896161325630509187124) (lf 2056403) (lf 2056403)) (node (lf 140204444672231) (lf 140751984590875) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 12147925125) (lf 107214464090164) (lf 12147925125) (lf 12147925125)) (node (lf 46734412128261) (lf 1080956277062369320) (lf 46734412128261) (lf 46734412128261)) (node (lf 7852564549) (lf 112156629106752) (lf 7852564549) (lf 7852564549)) (node (lf 115457101795695841518534718) (lf 1044925280483049486) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 88859811084653856798556166) (lf 963882483530252364) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1679437) (lf 9150404810258172526636) (lf 1679437) (lf 1679437)) (node (lf 1925227) (lf 1135023662652194900) (lf 1925227) (lf 1925227)) (node (lf 3408193) (lf 1153040265016705092) (lf 3408193) (lf 3408193))) (node (node (lf 131403384971431) (lf 954855485616750622) (lf 131403384971431) (lf 131403384971431)) (node (lf 9003002018649834406084) (lf 1135002771931004974) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1657386792662138960) (lf 137998642053140) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 3277175))) (node (node (node (lf 1597579) (lf 918841537910636588) (lf 1597579) (lf 1597579)) (node (lf 1564851) (lf 136347495694366) (lf 1564851) (lf 1564851)) (node (lf 1826911) (lf 9372026952319524274228) (lf 1826911) (lf 1826911)) (node (lf 9372063017957162926262) (lf 140754334695542) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 117657878806662) (lf 107214598307894) (lf 117657878806662) (lf 117657878806662)) (node (lf 5839069255) (lf 9150503887250951602216) (lf 5839069255) (lf 5839069255)) (node (lf 7047274567) (lf 131948912312384) (lf 7047274567) (lf 7047274567)) (node (lf 141304291885304) (lf 8707754997987748134934) (lf 141304291885304) (lf 141304291885304))) (node (node (lf 2751782949) (lf 1117009263874179139) (lf 2751782949) (lf 2751782949)) (node (lf 6376005703) (lf 9150503889449974857772) (lf 6376005703) (lf 6376005703)) (node (lf 110016824881924623630630988) (lf 1135039055815114848) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3408207) (lf 1062977062656868432) (lf 3408207) (lf 3408207))) (node (node (lf 12282405043) (lf 1116987273641295902) (lf 12282405043) (lf 12282405043)) (node (lf 135804250415303) (lf 9298113871936450363438) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577896691) (lf 1130537656955863062) (lf 16577896691) (lf 16577896691)) (lf 3473791))) (node (node (node (lf 1105927) (lf 819750800632234030) (lf 1105927) (lf 1105927)) (node (lf 16980091061) (lf 8855211866882985787432) (lf 16980091061) (lf 16980091061)) (node (lf 1585320401457348688) (lf 7822338321638029361206) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 136905775456473) (lf 1044926379994693640) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10551960965571011592206) (lf 10939531328) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 57729796874311) (lf 1144006672785342504) (lf 57729796874311) (lf 57729796874311)) (node (lf 16577781927) (lf 8855392028460266979400) (lf 16577781927) (lf 16577781927)) (node (lf 3178765) (lf 1153030367264423972) (lf 3178765) (lf 3178765))) (node (node (lf 3154468875) (lf 1144031966183538774) (lf 3154468875) (lf 3154468875)) (node (lf 7584096337) (lf 1144008871808598060) (lf 7584096337) (lf 7584096337)) (node (lf 8855504637150434525356) (lf 16844980232) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3490139) (lf 9076897092324469669996) (lf 3490139) (lf 3490139))) (node (node (lf 1098981675319574692) (lf 98960341893150) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 66526963769431) (lf 819754092523339828) (lf 66526963769431) (lf 66526963769431)) (node (lf 136905641320629) (lf 1130512371275055172) (lf 136905641320629) (lf 136905641320629)) (lf 10939269150))) (node (node (node (lf 1006739467) (lf 1135002774548742190) (lf 1006739467) (lf 1006739467)) (node (lf 17114325175) (lf 9150395800859894513704) (lf 17114325175) (lf 17114325175)) (node (lf 1892547) (lf 1116992771199860790) (lf 1892547) (lf 1892547)) (node (lf 2056427) (lf 17180524552) (lf 2056427) (lf 2056427))) (node (node (lf 99517413531813) (lf 139651063988288) (lf 99517413531813) (lf 99517413531813)) (node (lf 119310502125765) (lf 810742495222071340) (lf 119310502125765) (lf 119310502125765)) (node (lf 136905372803303) (lf 1117004865827766348) (lf 136905372803303) (lf 136905372803303)) (node (lf 3211559) (lf 9002983976757023670310) (lf 3211559) (lf 3211559))) (node (node (lf 130304812884133) (lf 1144046257687216240) (lf 130304812884133) (lf 130304812884133)) (node (lf 46734814781461) (lf 7379517380278345973806) (lf 46734814781461) (lf 46734814781461)) (node (lf 140203907735727) (lf 138004682096652) (lf 140203907735727) (lf 140203907735727)) (lf 3309929)) (node (node (lf 1107986125593821334) (lf 1116992771199516702) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 136354006221000) (lf 1144013269854847028) (lf 136354006221000) (lf 136354006221000)) (node (lf 2023543) (lf 1130534361642156102) (lf 2023543) (lf 2023543)) (lf 136350381572126)))) (node (node (node (node (lf 77978150488493595035746308) (lf 107213658783784) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 516157) (lf 1144026463994478622) (lf 516157) (lf 516157)) (node (lf 6510321749) (lf 9371900851529957670964) (lf 6510321749) (lf 6510321749)) (node (lf 136905775440055) (lf 1130538761970434152) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1237015) (lf 1080971125033140276) (lf 1237015) (lf 1237015)) (node (lf 97926681115943859833552900) (lf 7527172394363048755240) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443580645) (lf 1144026463994478656) (lf 16443580645) (lf 16443580645)) (node (lf 141304358887615) (lf 140753058463758) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 100616656707719) (lf 1080976073842098252) (lf 100616656707719) (lf 100616656707719)) (node (lf 59928551661581) (lf 918828887084367916) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906726059) (lf 9372062998708729348180) (lf 15906726059) (lf 15906726059)) (node (lf 3547567) (lf 972886377069412422) (lf 3547567) (lf 3547567))) (node (node (lf 16174669997) (lf 1116985074618007582) (lf 16174669997) (lf 16174669997)) (node (lf 1761367) (lf 900815589428756526) (lf 1761367) (lf 1761367)) (node (lf 16175194349) (lf 1130534358286712852) (lf 16175194349) (lf 16175194349)) (lf 3187075))) (node (node (node (lf 1089541) (lf 963877534184423468) (lf 1089541) (lf 1089541)) (node (lf 2056371) (lf 1135039055815114782) (lf 2056371) (lf 2056371)) (node (lf 6510338079) (lf 900819985864589366) (lf 6510338079) (lf 6510338079)) (node (lf 8121147509) (lf 17179983880) (lf 8121147509) (lf 8121147509))) (node (node (lf 1543675913) (lf 1135007172595253302) (lf 1543675913) (lf 1543675913)) (node (lf 127007083520135) (lf 954855486422417448) (lf 127007083520135) (lf 127007083520135)) (node (lf 7449927719) (lf 1117024657037197376) (lf 7449927719) (lf 7449927719)) (node (lf 3162371) (lf 9076861016248450646038) (lf 3162371) (lf 3162371))) (node (node (lf 7046766631) (lf 1144030862041055299) (lf 7046766631) (lf 7046766631)) (node (lf 7449747471) (lf 8855392013067104190508) (lf 7449747471) (lf 7449747471)) (node (lf 139104127639757) (lf 9372081032898448162936) (lf 139104127639757) (lf 139104127639757)) (node (lf 3391829) (lf 140753461166160) (lf 3391829) (lf 3391829))) (node (node (lf 16308953267) (lf 819750793317302302) (lf 16308953267) (lf 16308953267)) (node (lf 135804116066455) (lf 9150548926545760272430) (lf 135804116066455) (lf 135804116066455)) (node (lf 9224480056519836713138) (lf 137999715794980) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 136352529055779))) (node (node (node (lf 4764803079) (lf 918829992434565166) (lf 4764803079) (lf 4764803079)) (node (lf 1564735) (lf 783718698434543656) (lf 1564735) (lf 1564735)) (node (lf 942181) (lf 9150503894947532996662) (lf 942181) (lf 942181)) (node (lf 141303956185305) (lf 972885277557686280) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 303139) (lf 131952334995520) (lf 303139) (lf 303139)) (node (lf 57729259986953) (lf 9372080988917983051816) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129454227529) (lf 1144024264971386952) (lf 62129454227529) (lf 62129454227529)) (node (lf 3326231) (lf 1071946878650286116) (lf 3326231) (lf 3326231))) (node (node (lf 15772000427) (lf 136347495694403) (lf 15772000427) (lf 15772000427)) (node (lf 62128917192777) (lf 6715425586424339398702) (lf 62128917192777) (lf 62128917192777)) (node (lf 1957999) (lf 138004547862536) (lf 1957999) (lf 1957999)) (lf 3408225)) (node (node (lf 1098981675319459988) (lf 963869282075574302) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 6510288981) (lf 8855256909476329340980) (lf 6510288981) (lf 6510288981)) (node (lf 139104933028053) (lf 1130531062973005892) (lf 139104933028053) (lf 139104933028053)) (lf 112163272884254))) (node (node (node (lf 2080497675) (lf 1144021519413788718) (lf 2080497675) (lf 2080497675)) (node (lf 1597507) (lf 7527091329569755938856) (lf 1597507) (lf 1597507)) (node (lf 1925283) (lf 9298239977124063477814) (lf 1925283) (lf 1925283)) (node (lf 14020088513050138345532) (lf 140753326931976) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 125906229436549) (lf 963880284506996808) (lf 125906229436549) (lf 125906229436549)) (node (lf 1044953874296258756) (lf 7896017206044386557996) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 136904835899593) (lf 9298239989218691383372) (lf 136904835899593) (lf 136904835899593)) (node (lf 3326247) (lf 1153051258119880742) (lf 3326247) (lf 3326247))) (node (node (lf 61027123585063) (lf 1135043458626453624) (lf 61027123585063) (lf 61027123585063)) (node (lf 102762974726248130400632900) (lf 819750796135940142) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 9372026984762366017710) (lf 138001863180302) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3285391)) (node (node (lf 3691421737) (lf 112155286831134) (lf 3691421737) (lf 3691421737)) (node (lf 761931) (lf 900818887963639860) (lf 761931) (lf 761931)) (node (lf 69827109511223) (lf 138003205521488) (lf 69827109511223) (lf 69827109511223)) (lf 138546787147806)))) (node (node (node (node (lf 1335429) (lf 1116999921246863400) (lf 1335429) (lf 1335429)) (node (lf 516139) (lf 1117009263874179102) (lf 516139) (lf 516139)) (node (lf 8389369941) (lf 9298122882434240004148) (lf 8389369941) (lf 8389369941)) (node (lf 140204310323415) (lf 1130538762238869612) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 5838725143) (lf 1144013269854871604) (lf 5838725143) (lf 5838725143)) (node (lf 117111478853765) (lf 8855337967672552390696) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906676933) (lf 1117009263874179136) (lf 15906676933) (lf 15906676933)) (node (lf 9445881521099197104318) (lf 738671708118220820) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 127005338427527) (lf 1144026463994478659) (lf 127005338427527) (lf 127005338427527)) (node (lf 130306960629957) (lf 1080958476085624876) (lf 130306960629957) (lf 130306960629957)) (node (lf 1941613) (lf 1144031961552781398) (lf 1941613) (lf 1941613)) (node (lf 3293509) (lf 8560262136579375169606) (lf 3293509) (lf 3293509))) (node (node (lf 1417385) (lf 810742494416699422) (lf 1417385) (lf 1417385)) (node (lf 65426781003847) (lf 8855355985369596788782) (lf 65426781003847) (lf 65426781003847)) (node (lf 141303419347177) (lf 1130494776001740822) (lf 141303419347177) (lf 141303419347177)) (lf 3416479))) (node (node (node (lf 4630585349) (lf 1080971124496269356) (lf 4630585349) (lf 4630585349)) (node (lf 4362575925) (lf 1144052852273938462) (lf 4362575925) (lf 4362575925)) (node (lf 1040479) (lf 100062001102902) (lf 1040479) (lf 1040479)) (node (lf 8121131113) (lf 891795194289242120) (lf 8121131113) (lf 8121131113))) (node (node (lf 729111) (lf 109964249595968) (lf 729111) (lf 729111)) (node (lf 8486466154191170060422) (lf 9371900844932887904296) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040927463) (lf 1144050653250650176) (lf 16040927463) (lf 16040927463)) (node (lf 3449251) (lf 8560036937906308562980) (lf 3449251) (lf 3449251))) (node (node (lf 57727112224777) (lf 1080981565829988419) (lf 57727112224777) (lf 57727112224777)) (node (lf 12322920488879407054918) (lf 963864884700430380) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 139104396091597) (lf 16844439560) (lf 139104396091597) (lf 139104396091597)) (node (lf 3359063) (lf 1153052360986968152) (lf 3359063) (lf 3359063))) (node (node (lf 3557072917) (lf 954858784151683102) (lf 3557072917) (lf 3557072917)) (node (lf 9076770979996205891734) (lf 1116988373153349678) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 68727597867061) (lf 1130522264866586662) (lf 68727597867061) (lf 68727597867061)) (lf 107213926793246))) (node (node (node (lf 4764917767) (lf 95663954616366) (lf 4764917767) (lf 4764917767)) (node (lf 8523358271) (lf 8855220874082240544808) (lf 8523358271) (lf 8523358271)) (node (lf 942147) (lf 8855392018564662329398) (lf 942147) (lf 942147)) (node (lf 1121531563521933528) (lf 108857020432392) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1351843) (lf 136347495456832) (lf 1351843) (lf 1351843)) (node (lf 57730333745221) (lf 7822203208151649861676) (lf 57730333745221) (lf 57730333745221)) (node (lf 66528037642281) (lf 9150539935839179931724) (lf 66528037642281) (lf 66528037642281)) (node (lf 3440927) (lf 1153040262869221412) (lf 3440927) (lf 3440927))) (node (node (lf 8633859947400709554314) (lf 138551552344160) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7718232147) (lf 7822230230848925761582) (lf 7718232147) (lf 7718232147)) (node (lf 7584210991) (lf 17181925384) (lf 7584210991) (lf 7584210991)) (lf 3514795)) (node (node (lf 7986405399) (lf 1135006070465789982) (lf 7986405399) (lf 7986405399)) (node (lf 8120967257) (lf 900818886352961588) (lf 8120967257) (lf 8120967257)) (node (lf 136905641074869) (lf 140750642249755) (lf 136905641074869) (lf 136905641074869)) (lf 117653516083230))) (node (node (node (lf 5570224147) (lf 918833285130903604) (lf 5570224147) (lf 5570224147)) (node (lf 680003) (lf 8855256902879259574312) (lf 680003) (lf 680003)) (node (lf 8929278100447367282850) (lf 963880277192015936) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 9445872513900345131196) (lf 90165322481676) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 8412526037914533249156) (lf 1117002666804314179) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 127557845983430) (lf 9297969755648862617644) (lf 127557845983430) (lf 127557845983430)) (node (lf 132506789159081) (lf 9372081008709192351820) (lf 132506789159081) (lf 132506789159081)) (node (lf 3457327) (lf 8560181070686570725444) (lf 3457327) (lf 3457327))) (node (node (lf 11142328842320922066958) (lf 1144052852273938499) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 102762974726246480931749908) (lf 9371765740242601426990) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1144045712696983726) (lf 138004279394318) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3482023)) (node (node (lf 450601) (lf 131948912050206) (lf 450601) (lf 450601)) (node (lf 1827037) (lf 9371846808334429126708) (lf 1827037) (lf 1827037)) (node (lf 69826975162455) (lf 138005084799056) (lf 69826975162455) (lf 69826975162455)) (lf 139651063988254)))) (node (node (node (node (lf 1335431) (lf 94568939257900) (lf 1335431) (lf 1335431)) (node (lf 1564861) (lf 1117010363385823262) (lf 1564861) (lf 1564861)) (node (lf 1810645) (lf 1135006070466150452) (lf 1810645) (lf 1810645)) (node (lf 9372063017957968363734) (lf 1130538762373087342) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 84023517546408279781031942) (lf 107214598045750) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 8412634141899923931268) (lf 7822338313941447966760) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15369543845) (lf 1080981565829988416) (lf 15369543845) (lf 15369543845)) (node (lf 141304358969585) (lf 738672807629848598) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 8486285992611741450374) (lf 116554675683395) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 129757137707210) (lf 900814489917128748) (lf 129757137707210) (lf 129757137707210)) (node (lf 62129722466349) (lf 9298276023513268551766) (lf 62129722466349) (lf 62129722466349)) (node (lf 3375433) (lf 1153051260267364422) (lf 3375433) (lf 3375433))) (node (node (lf 131953073684648) (lf 954857684640038942) (lf 131953073684648) (lf 131953073684648)) (node (lf 103367511432038939215151126) (lf 7896161322331974303790) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1990771) (lf 1130522263792844822) (lf 1990771) (lf 1990771)) (lf 3539325))) (node (node (node (lf 4630814725) (lf 1135014320024813612) (lf 4630814725) (lf 4630814725)) (node (lf 8389107765) (lf 7379472340983537303592) (lf 8389107765) (lf 8389107765)) (node (lf 17047478486) (lf 1144014369366474806) (lf 17047478486) (lf 17047478486)) (node (lf 136905775554793) (lf 90165322481672) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1261056275651919880) (lf 116561319460928) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 48933166964805) (lf 9371909852132142661672) (lf 48933166964805) (lf 48933166964805)) (node (lf 16577847527) (lf 9150503904843137646664) (lf 16577847527) (lf 16577847527)) (node (lf 3211529) (lf 8560172045895129923620) (lf 3211529) (lf 3211529))) (node (node (lf 15637749925) (lf 1135024764781297750) (lf 15637749925) (lf 15637749925)) (node (lf 6510223437) (lf 9371909854331165917228) (lf 6510223437) (lf 6510223437)) (node (lf 139104127590573) (lf 107756703145992) (lf 139104127590573) (lf 139104127590573)) (node (lf 3539287) (lf 9076870068527682142312) (lf 3539287) (lf 3539287))) (node (node (lf 134702322573461) (lf 1116988373152940062) (lf 134702322573461) (lf 134702322573461)) (node (lf 53332287348821) (lf 9298239972726016966702) (lf 53332287348821) (lf 53332287348821)) (node (lf 112434528969722038816768052) (lf 1130537658029604902) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (lf 98960543219742))) (node (node (node (lf 13356032135) (lf 1080971124630487086) (lf 13356032135) (lf 13356032135)) (node (lf 4228243487) (lf 7379508369780556333096) (lf 4228243487) (lf 4228243487)) (node (lf 1876163) (lf 9150548930943806783542) (lf 1876163) (lf 1876163)) (node (lf 1040507) (lf 118753162035208) (lf 1040507) (lf 1040507))) (node (node (lf 1351717) (lf 138546787147840) (lf 1351717) (lf 1351717)) (node (lf 48933703852041) (lf 9150368781461153497132) (lf 48933703852041) (lf 48933703852041)) (node (lf 108807456308923179341512744) (lf 9150548943038434689100) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3195173) (lf 1153052357497307172) (lf 3195173) (lf 3195173))) (node (node (lf 15906218155) (lf 1117024662070427760) (lf 15906218155) (lf 15906218155)) (node (lf 16309215443) (lf 9150395804158429397038) (lf 16309215443) (lf 16309215443)) (node (lf 8523735143) (lf 16844980236) (lf 8523735143) (lf 8523735143)) (lf 3260771)) (node (node (lf 135801968320663) (lf 954863182198259742) (lf 135801968320663) (lf 135801968320663)) (node (lf 136903762026697) (lf 98962489475124) (lf 136903762026697) (lf 136903762026697)) (node (lf 9298276040563618513108) (lf 138001997496390) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 13087014942))) (node (node (node (lf 1220629) (lf 963869282075697204) (lf 1220629) (lf 1220629)) (node (lf 1728707) (lf 900812289283194920) (lf 1728707) (lf 1728707)) (node (lf 7047258181) (lf 1135017065582231616) (lf 7047258181) (lf 7047258181)) (node (lf 2089087) (lf 1108015258624950284) (lf 2089087) (lf 2089087))) (node (node (lf 25841275035655) (lf 1144024269602144328) (lf 25841275035655) (lf 25841275035655)) (node (lf 15772262603) (lf 7822239236948668891180) (lf 15772262603) (lf 15772262603)) (node (lf 8855486620552901755048) (lf 9298122900026426048596) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3359035) (lf 1044942872669454404) (lf 3359035) (lf 3359035))) (node (node (lf 16040452267) (lf 819747494782369822) (lf 16040452267) (lf 16040452267)) (node (lf 119311307415701) (lf 963865983540789294) (lf 119311307415701) (lf 119311307415701)) (node (lf 62129856913489) (lf 17181925390) (lf 62129856913489) (lf 62129856913489)) (lf 3342709)) (node (node (lf 8120705077) (lf 918844280247222302) (lf 8120705077) (lf 8120705077)) (node (lf 1827027) (lf 8855355988668131672116) (lf 1827027) (lf 1827027)) (node (lf 113038991888536552793096246) (lf 1130533263338471512) (lf 113038991888536552793096246) (lf 113038991888536552793096246)) (lf 107213658521640))))) (node (node (node (node (node (lf 548869) (lf 963877533915988008) (lf 548869) (lf 548869)) (node (lf 8120705065) (lf 1080976068271767582) (lf 8120705065) (lf 8120705065)) (node (lf 2056395) (lf 8855392017465150701620) (lf 2056395) (lf 2056395)) (node (lf 140204444672215) (lf 1130533264412213352) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 14295408773) (lf 1080962874132037667) (lf 14295408773) (lf 14295408773)) (node (lf 97926090784102505085681668) (lf 1116985074618204200) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7852564517) (lf 1080976068271767616) (lf 7852564517) (lf 7852564517)) (node (lf 141304358953199) (lf 140748494503950) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 88859811120682653817520134) (lf 112161125564492) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 59928820162629) (lf 9297978762848117375020) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449976939) (lf 9298239993616737894484) (lf 7449976939) (lf 7449976939)) (node (lf 3473729) (lf 1153049061109858372) (lf 3473729) (lf 3473729))) (node (node (lf 1071961176664260774) (lf 963862685005709342) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8117540287063797563540) (lf 1144009971319963694) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1657386792527921232) (lf 1130522263658627092) (lf 1657386792527921232) (lf 1657386792527921232)) (lf 3309943))) (node (node (node (lf 1335443) (lf 954857689941966892) (lf 1335443) (lf 1335443)) (node (lf 1564843) (lf 138546787385374) (lf 1564843) (lf 1564843)) (node (lf 6510338135) (lf 9298276004821570879540) (lf 6510338135) (lf 6510338135)) (node (lf 9372058511608756486326) (lf 129749619933192) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 117659959222418) (lf 1080971125167358006) (lf 117659959222418) (lf 117659959222418)) (node (lf 98531217821732469624815622) (lf 9298077839840896450600) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7047274535) (lf 136347495694400) (lf 7047274535) (lf 7047274535)) (node (lf 141304291885296) (lf 972859988790345750) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 22542605918217) (lf 1117009268907638868) (lf 22542605918217) (lf 22542605918217)) (node (lf 7449747527) (lf 9371864818334892130348) (lf 7449747527) (lf 7449747527)) (node (lf 110016382146554406048989228) (lf 1144046255204073568) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3457359) (lf 140753058463824) (lf 3457359) (lf 3457359))) (node (node (lf 12148170899) (lf 1135001672419213342) (lf 12148170899) (lf 12148170899)) (node (lf 119311441649815) (lf 9371900848231422787630) (lf 119311441649815) (lf 119311441649815)) (node (lf 16443662547) (lf 1130538756467507222) (lf 16443662547) (lf 16443662547)) (lf 3506559))) (node (node (node (lf 1006706695) (lf 95661806960675) (lf 1006706695) (lf 1006706695)) (node (lf 1548461) (lf 9297933724652820332584) (lf 1548461) (lf 1548461)) (node (lf 1585320401457315920) (lf 7896125297933001785398) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 141303956283625) (lf 140748628738056) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10551960982613777399830) (lf 6442999872) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 44535120453641) (lf 9150666016837537234984) (lf 44535120453641) (lf 44535120453641)) (node (lf 15503777959) (lf 9150539933640156676168) (lf 15503777959) (lf 15503777959)) (node (lf 3195149) (lf 972867685371740196) (lf 3195149) (lf 3195149))) (node (node (lf 7181033515) (lf 131952334995552) (lf 7181033515) (lf 7181033515)) (node (lf 53331750395977) (lf 9298276000423524368428) (lf 53331750395977) (lf 53331750395977)) (node (lf 9298240007368015970476) (lf 118753161601032) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3539291) (lf 1153055660864077932) (lf 3539291) (lf 3539291))) (node (node (lf 1098981675319574676) (lf 900818886352863262) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 6510288983) (lf 7379517383576880857140) (lf 6510288983) (lf 6510288983)) (node (lf 139104664576213) (lf 107757508788251) (lf 139104664576213) (lf 139104664576213)) (lf 4496818206))) (node (node (node (lf 13557383307) (lf 1135002771931029550) (lf 13557383307) (lf 13557383307)) (node (lf 17114325167) (lf 9297969753449839362088) (lf 17114325167) (lf 17114325167)) (node (lf 1892515) (lf 1135007169977778230) (lf 1892515) (lf 1892515)) (node (lf 2072701) (lf 140751984590856) (lf 2072701) (lf 2072701))) (node (node (lf 125905692598437) (lf 918844288233209928) (lf 125905692598437) (lf 125905692598437)) (node (lf 128106595147973) (lf 7379508371979579588652) (lf 128106595147973) (lf 128106595147973)) (node (lf 132506789404873) (lf 1135019264605683788) (lf 132506789404873) (lf 132506789404873)) (node (lf 3227943) (lf 1153040263003439142) (lf 3227943) (lf 3227943))) (node (node (lf 1062952877763674276) (lf 1144046255204073539) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 64327403610181) (lf 7527091332868290822190) (lf 64327403610181) (lf 64327403610181)) (node (lf 140203773485231) (lf 138005084798988) (lf 140203773485231) (lf 140203773485231)) (lf 3342697)) (node (node (lf 1107989974220062870) (lf 1135007169977434142) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 136354006204616) (lf 7527172400960118521908) (lf 136354006204616) (lf 136354006204616)) (node (lf 69827109511283) (lf 1130537660177088582) (lf 69827109511283) (lf 69827109511283)) (lf 136347495456798)))) (node (node (node (node (lf 1106053) (lf 1080956280485314600) (lf 1106053) (lf 1106053)) (node (lf 499755) (lf 963886874261880862) (lf 499755) (lf 499755)) (node (lf 6510321741) (lf 963869282746941492) (lf 6510321741) (lf 6510321741)) (node (lf 136905775308983) (lf 140754334580840) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 2080563219) (lf 1116991671687995444) (lf 2080563219) (lf 2080563219)) (node (lf 117111747322053) (lf 7822320299542938452008) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638241477) (lf 963886874261880896) (lf 15638241477) (lf 15638241477)) (node (lf 9445881521099734106334) (lf 1108015258624950286) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 127005875314855) (lf 1117004870861127756) (lf 127005875314855) (lf 127005875314855)) (node (lf 100344827939109294114947140) (lf 954857684640202796) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040943819) (lf 9372081013107238862932) (lf 16040943819) (lf 16040943819)) (node (lf 3178821) (lf 1044943972181082182) (lf 3178821) (lf 3178821))) (node (node (lf 1433769) (lf 1134999473395925022) (lf 1433769) (lf 1433769)) (node (lf 65426915254343) (lf 8855337970971087274030) (lf 65426915254343) (lf 65426915254343)) (node (lf 141303419363561) (lf 1130537656821645332) (lf 141303419363561) (lf 141303419363561)) (lf 3219847))) (node (node (node (lf 872488965) (lf 94568939520044) (lf 872488965) (lf 872488965)) (node (lf 2056363) (lf 1144046255204073502) (lf 2056363) (lf 2056363)) (node (lf 778327) (lf 918834384642506806) (lf 778327) (lf 778327)) (node (lf 8121147497) (lf 891794094777597960) (lf 8121147497) (lf 8121147497))) (node (node (lf 188437) (lf 1135014320695902262) (lf 188437) (lf 188437)) (node (lf 127008023044231) (lf 8855392010868080934952) (lf 127008023044231) (lf 127008023044231)) (node (lf 7986798663) (lf 1135039055815114816) (lf 7986798663) (lf 7986798663)) (node (lf 3187075) (lf 1153051257046138902) (lf 3187075) (lf 3187075))) (node (node (lf 57727112241161) (lf 1144030866671910996) (lf 57727112241161) (lf 57727112241161)) (node (lf 5033746447) (lf 9150539918246993887276) (lf 5033746447) (lf 5033746447)) (node (lf 139104127639725) (lf 138005084799003) (lf 139104127639725) (lf 139104127639725)) (node (lf 3424597) (lf 1153049062452035672) (lf 3424597) (lf 3424597))) (node (node (lf 8929043885775664726162) (lf 95661806960670) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 9076798002144061571270) (lf 9298122879135705120814) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2007157) (lf 1130511269750145062) (lf 2007157) (lf 2007157)) (lf 92369915805726))) (node (node (node (lf 1543626759) (lf 918841538044854318) (lf 1543626759) (lf 1543626759)) (node (lf 4362592311) (lf 7822203205952626606120) (lf 4362592311) (lf 4362592311)) (node (lf 827459) (lf 9298077847537477845046) (lf 827459) (lf 827459)) (node (lf 9445854497302812360920) (lf 1044942872669356040) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 319523) (lf 131948912074816) (lf 319523) (lf 319523)) (node (lf 48933703852101) (lf 6641611587432091074604) (lf 48933703852101) (lf 48933703852101)) (node (lf 66527500738633) (lf 7896161338824648720460) (lf 66527500738633) (lf 66527500738633)) (node (lf 3424537) (lf 1098968476817162276) (lf 3424537) (lf 3424537))) (node (node (lf 11745452171) (lf 136352529055840) (lf 11745452171) (lf 11745452171)) (node (lf 1728595) (lf 810743594733699118) (lf 1728595) (lf 1728595)) (node (lf 7584211047) (lf 138004682096648) (lf 7584211047) (lf 7584211047)) (lf 3440993)) (node (node (lf 1499191) (lf 98962489376798) (lf 1499191) (lf 1499191)) (node (lf 5973385289) (lf 9150404814656219037748) (lf 5973385289) (lf 5973385289)) (node (lf 139104933028021) (lf 1130533261996294212) (lf 139104933028021) (lf 139104933028021)) (lf 116559171977246))) (node (node (node (lf 2080497671) (lf 107214463828020) (lf 2080497671) (lf 2080497671)) (node (lf 565315) (lf 7822239234749645635624) (lf 565315) (lf 565315)) (node (lf 1990851) (lf 9372026953419035902006) (lf 1990851) (lf 1990851)) (node (lf 114852565098911132447113276) (lf 140753461166088) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 6641602578041397330052) (lf 109957605818435) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 118760746303684) (lf 810742497369554988) (lf 118760746303684) (lf 118760746303684)) (node (lf 136904835899561) (lf 9372026965513663807564) (lf 136904835899561) (lf 136904835899561)) (node (lf 3391789) (lf 1153052357631524902) (lf 3391789) (lf 3391789))) (node (node (lf 61026049777679) (lf 1144050655733727352) (lf 61026049777679) (lf 61026049777679)) (node (lf 102762089264516544363790356) (lf 8855256906177794457646) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1080995317913796782) (lf 138001997414414) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 3375473)) (node (node (lf 450613) (lf 116553870213150) (lf 450613) (lf 450613)) (node (lf 1007709) (lf 8855337974269622157364) (lf 1007709) (lf 1007709)) (node (lf 66528440148023) (lf 138004279394384) (lf 66528440148023) (lf 66528440148023)) (lf 138551552344094)))) (node (node (node (node (lf 1597573) (lf 1144006675268616232) (lf 1597573) (lf 1597573)) (node (lf 516123) (lf 1135023662652096542) (lf 516123) (lf 516123)) (node (lf 8389369933) (lf 9371909858729212428340) (lf 8389369933) (lf 8389369933)) (node (lf 140204310323383) (lf 140753326931995) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 5838921751) (lf 1144021519816441908) (lf 5838921751) (lf 5838921751)) (node (lf 125908377247941) (lf 9150485872852442087464) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906676901) (lf 1135023662652096576) (lf 15906676901) (lf 15906676901)) (node (lf 9408965512754617893054) (lf 891794095449096212) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 127005875298439) (lf 1144026468625399884) (lf 127005875298439) (lf 127005875298439)) (node (lf 1062970472097464516) (lf 1116987273641459756) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 68726792478797) (lf 9150666042126304673878) (lf 68726792478797) (lf 68726792478797)) (node (lf 3162439) (lf 1153040265150922822) (lf 3162439) (lf 3162439))) (node (node (lf 16174653609) (lf 819749693805658142) (lf 16174653609) (lf 16174653609)) (node (lf 47834326425623) (lf 9150503890549486485550) (lf 47834326425623) (lf 47834326425623)) (node (lf 17248952557) (lf 1130511268676403222) (lf 17248952557) (lf 17248952557)) (lf 3441021))) (node (node (node (lf 4630618117) (lf 1116999921515298860) (lf 4630618117) (lf 4630618117)) (node (lf 4362575917) (lf 6420241649148895789096) (lf 4362575917) (lf 4362575917)) (node (lf 778271) (lf 1080963973643763766) (lf 778271) (lf 778271)) (node (lf 8121131097) (lf 82468740972552) (lf 8121131097) (lf 8121131097))) (node (node (lf 172041) (lf 112155286855744) (lf 172041) (lf 172041)) (node (lf 1035945575395639430) (lf 963862685677174824) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577798375) (lf 1144052852273938496) (lf 16577798375) (lf 16577798375)) (node (lf 3482023) (lf 1153012775078117412) (lf 3482023) (lf 3482023))) (node (node (lf 7046766601) (lf 1080981571400237142) (lf 7046766601) (lf 7046766601)) (node (lf 12322848423588385046542) (lf 8855401020266358947884) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 139104396091565) (lf 137998641561608) (lf 139104396091565) (lf 139104396091565)) (node (lf 3408215) (lf 1153055659521900632) (lf 3408215) (lf 3408215))) (node (node (lf 7852171301) (lf 963865983540641822) (lf 7852171301) (lf 7852171301)) (node (lf 9076798002144061472918) (lf 1135002771931267118) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 66528305913909) (lf 1130531060959739942) (lf 66528305913909) (lf 66528305913909)) (lf 95668450738206))) (node (node (node (lf 4765048839) (lf 107214061436974) (lf 4765048839) (lf 4765048839)) (node (lf 4228309039) (lf 9150368779262130241576) (lf 4228309039) (lf 4228309039)) (node (lf 106994141370981130044981282) (lf 9298113876334496874550) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1153058410315186392) (lf 972886377069330440) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 1368227) (lf 136352529055808) (lf 1368227) (lf 1368227)) (node (lf 48933166948361) (lf 7895990184446622285868) (lf 48933166948361) (lf 48933166948361)) (node (lf 62129453998121) (lf 9298113888429124780108) (lf 62129453998121) (lf 62129453998121)) (node (lf 3473695) (lf 1153049058962374692) (lf 3473695) (lf 3473695))) (node (node (lf 1417261) (lf 139646433230915) (lf 1417261) (lf 1417261)) (node (lf 5839151123) (lf 7896017207143898185774) (lf 5839151123) (lf 5839151123)) (node (lf 8523735147) (lf 137998641561612) (lf 8523735147) (lf 8523735147)) (lf 3539297)) (node (node (lf 65424633159703) (lf 1144013269854748702) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311441764553) (lf 918833285130879028) (lf 119311441764553) (lf 119311441764553)) (node (lf 139104664461525) (lf 140750642700356) (lf 139104664461525) (lf 139104664461525)) (lf 117660831105054))) (node (node (node (lf 10134659219) (lf 918841538447507508) (lf 10134659219) (lf 10134659219)) (node (lf 1614019) (lf 9150404808059149271080) (lf 1614019) (lf 1614019)) (node (lf 1876069) (lf 109957605818432) (lf 1876069) (lf 1876069)) (node (lf 9445872513900345000124) (lf 17180524556) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 8412526040113556504708) (lf 1135017065582231619) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 127557845983428) (lf 9371756731943835041836) (lf 127557845983428) (lf 127557845983428)) (node (lf 136904835670185) (lf 963886874932985940) (lf 136904835670185) (lf 136904835670185)) (node (lf 3506479) (lf 9076689904751377694788) (lf 3506479) (lf 3506479))) (node (node (lf 11142328850567594852366) (lf 1144052856904466556) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 102762974726248130400518164) (lf 900815587818078254) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1974385) (lf 138004682096654) (lf 1974385) (lf 1974385)) (lf 3178869)) (node (node (lf 991287) (lf 136347495432222) (lf 991287) (lf 991287)) (node (lf 1810643) (lf 7822338320538517733428) (lf 1810643) (lf 1810643)) (node (lf 69826975031351) (lf 138005219033168) (lf 69826975031351) (lf 69826975031351)) (lf 774711505823563816)))) (node (node (node (node (lf 1597575) (lf 107213926957100) (lf 1597575) (lf 1597575)) (node (lf 1548467) (lf 1135024762163740702) (lf 1548467) (lf 1548467)) (node (lf 16980353229) (lf 1144013269855109172) (lf 16980353229) (lf 16980353229)) (node (lf 9372063017957968363702) (lf 140754334629998) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 118209782145171) (lf 900827140072210486) (lf 118209782145171) (lf 118209782145171)) (node (lf 8412670170696942895236) (lf 7896125290236420390952) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892455) (lf 1117010363385823296) (lf 1892455) (lf 1892455)) (node (lf 141304224751857) (lf 1153011674626949142) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 8486322021408760414342) (lf 116561319559252) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1062970472097464516) (lf 7822338316140471222316) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 68726792429645) (lf 9372062999808240975958) (lf 68726792429645) (lf 68726792429645)) (node (lf 3391821) (lf 1153052359779008582) (lf 3391821) (lf 3391821))) (node (node (lf 1466419) (lf 963864884028997662) (lf 1466419) (lf 1466419)) (node (lf 119311441748119) (lf 954858784957300782) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986913395) (lf 1130531059885998102) (lf 7986913395) (lf 7986913395)) (lf 3359103))) (node (node (node (lf 11074183301) (lf 1144008871808360492) (lf 11074183301) (lf 11074183301)) (node (lf 8389107757) (lf 7822194198753371848744) (lf 8389107757) (lf 8389107757)) (node (lf 12986944728738600517712) (lf 900819987475267638) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 136905775554777) (lf 1044925280483049480) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 253979) (lf 117653516083264) (lf 253979) (lf 253979)) (node (lf 57729259987013) (lf 1080956277062631464) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911047) (lf 9298077857433082495048) (lf 16040911047) (lf 16040911047)) (node (lf 3227913) (lf 1153029267752779812) (lf 3227913) (lf 3227913))) (node (node (lf 127554691580068) (lf 1135024762163740739) (lf 127554691580068) (lf 127554691580068)) (node (lf 7583965261) (lf 1080958476085887020) (lf 7583965261) (lf 7583965261)) (node (lf 139104127393965) (lf 138001863180296) (lf 139104127393965) (lf 139104127393965)) (node (lf 3359067) (lf 1153052362060709992) (lf 3359067) (lf 3359067))) (node (node (lf 103915996881045) (lf 1135002771930857502) (lf 103915996881045) (lf 103915996881045)) (node (lf 66526426882133) (lf 9298276001523035996206) (lf 66526426882133) (lf 66526426882133)) (node (lf 112434676557187076642734132) (lf 1130538757541249062) (lf 112434676557187076642734132) (lf 112434676557187076642734132)) (lf 107214463729694))) (node (node (node (lf 108862792450183) (lf 1116988373152940067) (lf 108862792450183) (lf 108862792450183)) (node (lf 8523341871) (lf 7527082322370501181480) (lf 8523341871) (lf 8523341871)) (node (lf 1876131) (lf 9298122883533751631926) (lf 1876131) (lf 1876131)) (node (lf 2072827) (lf 127550328799240) (lf 2072827) (lf 2072827))) (node (node (lf 29140078370853) (lf 138551552344128) (lf 29140078370853) (lf 29140078370853)) (node (lf 57729796874249) (lf 9297942734051098345516) (lf 57729796874249) (lf 57729796874249)) (node (lf 108807751456828358694338600) (lf 9298122895628379537484) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3260709) (lf 7305793449980110340134) (lf 3260709) (lf 3260709))) (node (node (lf 130303739125925) (lf 1135039058432458864) (lf 130303739125925) (lf 130303739125925)) (node (lf 14430134419) (lf 9297969756748374245422) (lf 14430134419) (lf 14430134419)) (node (lf 8523735087) (lf 138003205521420) (lf 8523735087) (lf 8523735087)) (lf 3309923)) (node (node (lf 855784546461073558) (lf 963870381587218462) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 119311374647496) (lf 1080962874132135988) (lf 119311374647496) (lf 119311374647496)) (node (lf 9298276040563618513076) (lf 1130522267014070342) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 131952334995486))) (node (node (node (lf 5704687637) (lf 963877534721294388) (lf 5704687637) (lf 5704687637)) (node (lf 1613893) (lf 954855485616947240) (lf 1613893) (lf 1613893)) (node (lf 7047258149) (lf 1144024264971190336) (lf 7047258149) (lf 7047258149)) (node (lf 14093884496544902529118) (lf 140753461166092) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 56628003282983) (lf 954875276826345539) (lf 56628003282983) (lf 56628003282983)) (node (lf 13758980235) (lf 7896026213243641315372) (lf 13758980235) (lf 13758980235)) (node (lf 9150634525732254580904) (lf 9371909876321398472788) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3391803) (lf 1062957271447371844) (lf 3391803) (lf 3391803))) (node (node (lf 12819226791) (lf 92363272028190) (lf 12819226791) (lf 12819226791)) (node (lf 134704738771093) (lf 95663954591790) (lf 134704738771093) (lf 134704738771093)) (node (lf 62129722695761) (lf 1130485979774369812) (lf 62129722695761) (lf 62129722695761)) (lf 3162487)) (node (node (lf 434217) (lf 963880277192015902) (lf 434217) (lf 434217)) (node (lf 1827019) (lf 9150503893848021368884) (lf 1827019) (lf 1827019)) (node (lf 140204444672243) (lf 1130534362850115672) (lf 140204444672243) (lf 140204444672243)) (lf 900827139132686376))))) (node (node (node (node (node (lf 548871) (lf 92369916264488) (lf 548871) (lf 548871)) (node (lf 991297) (lf 1117004865827602462) (lf 991297) (lf 991297)) (node (lf 1126021967398977738) (lf 9150539922645040398388) (lf 1126021967398977738) (lf 1126021967398977738)) (node (lf 140204444672183) (lf 1130534363923857512) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 14295670933) (lf 1080962877555081268) (lf 14295670933) (lf 14295670933)) (node (lf 97926681079912863791333380) (lf 1134999473396121640) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6778560549) (lf 1117004865827602496) (lf 6778560549) (lf 6778560549)) (node (lf 141304358953183) (lf 130849266335758) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 88859811120685952352403462) (lf 112156629106755) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535388872717) (lf 9371765739143089799212) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040960235) (lf 9372026969911710318676) (lf 16040960235) (lf 16040960235)) (node (lf 3506497) (lf 9076861041537218084932) (lf 3506497) (lf 3506497))) (node (node (lf 11745468585) (lf 92365419511838) (lf 11745468585) (lf 11745468585)) (node (lf 9003002018649834406036) (lf 7527172397661583638574) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132507192107241) (lf 1130531059751780372) (lf 132507192107241) (lf 132507192107241)) (lf 3342711))) (node (node (node (lf 1597587) (lf 954857684640227372) (lf 1597587) (lf 1597587)) (node (lf 2056383) (lf 139646433230878) (lf 2056383) (lf 2056383)) (node (lf 794719) (lf 9372062981116543303732) (lf 794719) (lf 794719)) (node (lf 2039929) (lf 90162369511432) (lf 2039929) (lf 2039929))) (node (node (lf 963870385950048390) (lf 1116992771199623222) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 127008023060679) (lf 9371864816135868874792) (lf 127008023060679) (lf 127008023060679)) (node (lf 7986864231) (lf 138546787385408) (lf 7986864231) (lf 7986864231)) (node (lf 141304291852528) (lf 140747555340310) (lf 141304291852528) (lf 141304291852528))) (node (node (lf 57727112241189) (lf 1135023662652096579) (lf 57727112241189) (lf 57727112241189)) (node (lf 5436399631) (lf 7896161321232462676012) (lf 5436399631) (lf 5436399631)) (node (lf 139104396091627) (lf 1135043453861691488) (lf 139104396091627) (lf 139104396091627)) (node (lf 3539279) (lf 1108015258624950352) (lf 3539279) (lf 3539279))) (node (node (lf 16308936883) (lf 1144008871808172062) (lf 16308936883) (lf 16308936883)) (node (lf 135804250415255) (lf 963865984212058158) (lf 135804250415255) (lf 135804250415255)) (node (lf 16443662515) (lf 140747554906134) (lf 16443662515) (lf 16443662515)) (lf 3539327))) (node (node (node (lf 1543577607) (lf 95668450885678) (lf 1543577607) (lf 1543577607)) (node (lf 16980091053) (lf 9371720700947792756776) (lf 16980091053) (lf 16980091053)) (node (lf 1585320401323098192) (lf 918834385984782390) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 141303956283609) (lf 891820483057057800) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 10551960982613777399822) (lf 13087014976) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 57730333745223) (lf 9298239969427482083368) (lf 57730333745223) (lf 57730333745223)) (node (lf 9076870068535266164902) (lf 963880277863219272) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3244301) (lf 1044925280483409956) (lf 3244301) (lf 3244301))) (node (node (lf 11745468587) (lf 131948912312387) (lf 11745468587) (lf 11745468587)) (node (lf 62127843418185) (lf 9372062976718496792620) (lf 62127843418185) (lf 62127843418185)) (node (lf 9298226494919463764140) (lf 138003205521416) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3318163) (lf 1153056760375722092) (lf 3318163) (lf 3318163))) (node (node (lf 1098977826827436180) (lf 918833285130780702) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 5973401673) (lf 7527091336166825705524) (lf 5973401673) (lf 5973401673)) (node (lf 139104664576181) (lf 138001863278660) (lf 139104664576181) (lf 139104664576181)) (lf 13086752798))) (node (node (node (lf 1207006482449645572) (lf 1135014320159031342) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 139650796011694) (lf 819747495453573160) (lf 139650796011694) (lf 139650796011694)) (node (lf 1990891) (lf 1144014369366736950) (lf 1990891) (lf 1990891)) (node (lf 14020088513050675347548) (lf 140753058463752) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 125906229469349) (lf 954873077803057219) (lf 125906229469349) (lf 125906229469349)) (node (lf 128107668906183) (lf 7527082324569524437036) (lf 128107668906183) (lf 128107668906183)) (node (lf 136904835915977) (lf 1144026463994642508) (lf 136904835915977) (lf 136904835915977)) (node (lf 3260711) (lf 1153049059096592422) (lf 3260711) (lf 3260711))) (node (node (lf 1433647) (lf 1144046259834699888) (lf 1433647) (lf 1433647)) (node (lf 51132995510293) (lf 7822239238048180518958) (lf 51132995510293) (lf 51132995510293)) (node (lf 140203773452463) (lf 17181925388) (lf 140203773452463) (lf 140203773452463)) (lf 3195245)) (node (node (lf 9076653868811560468630) (lf 1144014369366392862) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778333) (lf 7822320306140008218676) (lf 778333) (lf 778333)) (node (lf 66528440377431) (lf 1130538759688732742) (lf 66528440377431) (lf 66528440377431)) (lf 136352529055774)))) (node (node (node (node (lf 1138821) (lf 1080971124227833896) (lf 1138821) (lf 1138821)) (node (lf 499739) (lf 116554675683358) (lf 499739) (lf 499739)) (node (lf 8389402717) (lf 8855401024664405458996) (lf 8389402717) (lf 8389402717)) (node (lf 140204310421719) (lf 1130534364192292972) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 2080563207) (lf 1116999922052169780) (lf 2080563207) (lf 2080563207)) (node (lf 125907840344261) (lf 7896107275837910876200) (lf 125907840344261) (lf 125907840344261)) (node (lf 15638241445) (lf 116554675683392) (lf 15638241445) (lf 15638241445)) (node (lf 9445881521099734106302) (lf 140753461166094) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 100617059360903) (lf 1135019264605519939) (lf 100617059360903) (lf 100617059360903)) (node (lf 100344827939109294114947084) (lf 963864884029161516) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040943787) (lf 1080981565830070358) (lf 16040943787) (lf 16040943787)) (node (lf 3195205) (lf 1062958370958999622) (lf 3195205) (lf 3195205))) (node (node (lf 16174669993) (lf 1144006672784883742) (lf 16174669993) (lf 16174669993)) (node (lf 48934106488855) (lf 7822338317239982850094) (lf 48934106488855) (lf 48934106488855)) (node (lf 16175194345) (lf 1130538756333289492) (lf 16175194345) (lf 16175194345)) (lf 3375485))) (node (node (node (lf 1409359877) (lf 94564442988588) (lf 1409359877) (lf 1409359877)) (node (lf 1126004373065187498) (lf 1135043453861691422) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 8523604055) (lf 954863182198341686) (lf 8523604055) (lf 8523604055)) (node (lf 8121147481) (lf 747680004065902600) (lf 8121147481) (lf 8121147481))) (node (node (lf 188425) (lf 1144021519950659638) (lf 188425) (lf 188425)) (node (lf 963880284776317062) (lf 9150539916047970631720) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7986798631) (lf 1144046255204073536) (lf 7986798631) (lf 7986798631)) (node (lf 3293443) (lf 1153052356557783062) (lf 3293443) (lf 3293443))) (node (node (lf 2751766537) (lf 117654187327555) (lf 2751766537) (lf 2751766537)) (node (lf 7449698319) (lf 9298113870836938735660) (lf 7449698319) (lf 7449698319)) (node (lf 139104396091621) (lf 17181925403) (lf 139104396091621) (lf 139104396091621)) (node (lf 3473749) (lf 9076861052532334362712) (lf 3473749) (lf 3473749))) (node (node (lf 1482805) (lf 900815587817930782) (lf 1482805) (lf 1482805)) (node (lf 8191327264458147414166) (lf 9371909855430677545006) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 68727329415253) (lf 1130512369261789222) (lf 68727329415253) (lf 68727329415253)) (lf 107213658325022))) (node (node (node (lf 2617368583) (lf 954870335063883822) (lf 2617368583) (lf 2617368583)) (node (lf 4362592303) (lf 7895990182247599030312) (lf 4362592303) (lf 4362592303)) (node (lf 843843) (lf 9371864823832450269238) (lf 843843) (lf 843843)) (node (lf 1153058410315284712) (lf 1062957271447273480) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 352291) (lf 131954482479168) (lf 352291) (lf 352291)) (node (lf 57729796874309) (lf 6715398563727063498796) (lf 57729796874309) (lf 57729796874309)) (node (lf 57731139051561) (lf 954875277631717452) (lf 57731139051561) (lf 57731139051561)) (node (lf 3359007) (lf 1107975676206120996) (lf 3359007) (lf 3359007))) (node (node (lf 15772016811) (lf 138549404860512) (lf 15772016811) (lf 15772016811)) (node (lf 5839167571) (lf 7379508373079091216430) (lf 5839167571) (lf 5839167571)) (node (lf 8523751535) (lf 138005084798984) (lf 8523751535) (lf 8523751535)) (lf 3473761)) (node (node (lf 3691307031) (lf 1080962874132037662) (lf 3691307031) (lf 3691307031)) (node (lf 8120901717) (lf 9297978767246163886132) (lf 8120901717) (lf 8120901717)) (node (lf 136905641205973) (lf 1130534361507938372) (lf 136905641205973) (lf 136905641205973)) (lf 116553870237726))) (node (node (node (lf 3154370575) (lf 900818886352986164) (lf 3154370575) (lf 3154370575)) (node (lf 581699) (lf 7896026211044618059816) (lf 581699) (lf 581699)) (node (lf 1990819) (lf 9372062982216054931510) (lf 1990819) (lf 1990819)) (node (lf 141304224719085) (lf 140753863868424) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 8412526040113757855906) (lf 109964249792584) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 127556839325892) (lf 8855247897879028072492) (lf 127556839325892) (lf 127556839325892)) (node (lf 136905372803273) (lf 9298276018015710412876) (lf 136905372803273) (lf 136905372803273)) (node (lf 3457325) (lf 891820483728162884) (lf 3457325) (lf 3457325))) (node (node (lf 11142112669538808283150) (lf 1144050653250650179) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 102762974726248130400632852) (lf 9150404811357684154414) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1144046262788374702) (lf 16844980238) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 3408241)) (node (node (lf 4362526761) (lf 117653516058654) (lf 4362526761) (lf 4362526761)) (node (lf 778323) (lf 9150485879449511854132) (lf 778323) (lf 778323)) (node (lf 69826975260759) (lf 138004547862608) (lf 69826975260759) (lf 69826975260759)) (lf 139648916504606)))) (node (node (node (node (lf 1138823) (lf 810742501865848876) (lf 1138823) (lf 1138823)) (node (lf 1007679) (lf 1144030862041055262) (lf 1007679) (lf 1007679)) (node (lf 14832804045) (lf 1080962874132398132) (lf 14832804045) (lf 14832804045)) (node (lf 140204310192311) (lf 140753327054956) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 30238650327059) (lf 100066497396790) (lf 30238650327059) (lf 30238650327059)) (node (lf 8412670172896167502018) (lf 9298059825442386935848) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443547845) (lf 1144030862041055296) (lf 16443547845) (lf 16443547845)) (node (lf 141304359002361) (lf 9076861015148939018260) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 6715398561535624495238) (lf 963886874261880899) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 120960038027460) (lf 1135001672419377196) (lf 120960038027460) (lf 120960038027460)) (node (lf 68727060930637) (lf 9298239994716249522262) (lf 68727060930637) (lf 68727060930637)) (node (lf 3293511) (lf 1153049061244076102) (lf 3293511) (lf 3293511))) (node (node (lf 1974445) (lf 94562295316510) (lf 1974445) (lf 1974445)) (node (lf 65426780905495) (lf 9298077843139431333934) (lf 65426780905495) (lf 65426780905495)) (node (lf 17248952553) (lf 1130512368188047382) (lf 17248952553) (lf 17248952553)) (lf 3473789))) (node (node (node (lf 2483200005) (lf 1135001675037114412) (lf 2483200005) (lf 2483200005)) (node (lf 8389140541) (lf 6641602578033813061672) (lf 8389140541) (lf 8389140541)) (node (lf 8523603999) (lf 1116992771199598646) (lf 8523603999) (lf 8523603999)) (node (lf 8121032793) (lf 972859988789870600) (lf 8121032793) (lf 8121032793))) (node (node (lf 729109) (lf 112163272884288) (lf 729109) (lf 729109)) (node (lf 1646665) (lf 8855401018067335692328) (lf 1646665) (lf 1646665)) (node (lf 15638257863) (lf 7822338331533634011208) (lf 15638257863) (lf 15638257863)) (node (lf 3547567) (lf 7305793448880598712356) (lf 3547567) (lf 3547567))) (node (node (lf 11342766245) (lf 1117010363385823299) (lf 11342766245) (lf 11342766245)) (node (lf 12322920488879407054862) (lf 9150548925446248644652) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 132507057627309) (lf 137998775795720) (lf 132507057627309) (lf 132507057627309)) (node (lf 3424599) (lf 9076861061328427384936) (lf 3424599) (lf 3424599))) (node (node (lf 7852171285) (lf 95663954444318) (lf 7852171285) (lf 7852171285)) (node (lf 9076798001593970114710) (lf 1144009971320225838) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727329169461) (lf 1130533259983028262) (lf 68727329169461) (lf 68727329169461)) (lf 95662008287262))) (node (node (node (lf 11208417415) (lf 1080959575597105187) (lf 11208417415) (lf 11208417415)) (node (lf 4228309023) (lf 9371729708147047514152) (lf 4228309023) (lf 4228309023)) (node (lf 1892581) (lf 9371900852629469298742) (lf 1892581) (lf 1892581)) (node (lf 2056315) (lf 1044943972181000200) (lf 2056315) (lf 2056315))) (node (node (lf 1400995) (lf 138546787123235) (lf 1400995) (lf 1400995)) (node (lf 57729259970569) (lf 783720899605282860) (lf 57729259970569) (lf 57729259970569)) (node (lf 108807751488355205487820872) (lf 9371900864724097204300) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3490079) (lf 9076861023945032040484) (lf 3490079) (lf 3490079))) (node (node (lf 11068532865973856059428) (lf 139651063988320) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 14430150867) (lf 810743596881182766) (lf 14430150867) (lf 14430150867)) (node (lf 69826438324271) (lf 138001863180300) (lf 69826438324271) (lf 69826438324271)) (lf 3162467)) (node (node (lf 100617327796375) (lf 100059853537310) (lf 100617327796375) (lf 100617327796375)) (node (lf 136903762043093) (lf 954862082686713908) (lf 136903762043093) (lf 136903762043093)) (node (lf 139104664461493) (lf 140754334285892) (lf 139104664461493) (lf 139104664461493)) (lf 10939531294))) (node (node (node (lf 12013707411) (lf 954862082686738484) (lf 12013707411) (lf 12013707411)) (node (lf 1630403) (lf 9297978760649094119464) (lf 1630403) (lf 1630403)) (node (lf 7315726437) (lf 1080973869248479296) (lf 7315726437) (lf 7315726437)) (node (lf 9445872513899808129212) (lf 1044953867785797644) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1368103) (lf 1135017070347386952) (lf 1368103) (lf 1368103)) (node (lf 1663051) (lf 819749694476828716) (lf 1663051) (lf 1663051)) (node (lf 9150666052579048063176) (lf 8855401042256591503444) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3522863) (lf 1153030369411907652) (lf 3522863) (lf 3522863))) (node (node (lf 11142328850567594819598) (lf 774711497837576222) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 117112149942421) (lf 918829986595995694) (lf 117112149942421) (lf 117112149942421)) (node (lf 62129856946281) (lf 138005084798990) (lf 62129856946281) (lf 62129856946281)) (lf 3228021)) (node (node (lf 4362510377) (lf 138546787123230) (lf 4362510377) (lf 4362510377)) (node (lf 1810635) (lf 7896125296833490157620) (lf 1810635) (lf 1810635)) (node (lf 113039213253971786519593046) (lf 17181925456) (lf 113039213253971786519593046) (lf 113039213253971786519593046)) (lf 783718705078321192)))) (node (node (node (node (lf 1204363) (lf 900814488306475052) (lf 1204363) (lf 1204363)) (node (lf 1548459) (lf 1144031961552699422) (lf 1548459) (lf 1548459)) (node (lf 1810637) (lf 9150666023434607001652) (lf 1810637) (lf 1810637)) (node (lf 9372063017957968232630) (lf 1130538762775740532) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 118209782145159) (lf 963877534855512118) (lf 118209782145159) (lf 118209782145159)) (node (lf 8412670172895966150788) (lf 918826689403387944) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7449944167) (lf 1135024762163740736) (lf 7449944167) (lf 7449944167)) (node (lf 1157564759124410608) (lf 7305658333195195957270) (lf 1157564759124410608) (lf 1157564759124410608))) (node (node (lf 8486322024707295297670) (lf 1080980466318344259) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 129757137707204) (lf 7896125292435443646508) (lf 129757137707204) (lf 129757137707204)) (node (lf 59930162339885) (lf 9372081014206750490710) (lf 59930162339885) (lf 59930162339885)) (node (lf 3457357) (lf 1062968266563715152) (lf 3457357) (lf 3457357))) (node (node (lf 3691421747) (lf 94564442800158) (lf 3691421747) (lf 3691421747)) (node (lf 135804653084887) (lf 8855392014166615818286) (lf 135804653084887) (lf 135804653084887)) (node (lf 7852679251) (lf 1130533258909286422) (lf 7852679251) (lf 7852679251)) (lf 3383707))) (node (node (node (lf 13221666949) (lf 1144021519279570988) (lf 13221666949) (lf 13221666949)) (node (lf 12685058221) (lf 7895981175048344272936) (lf 12685058221) (lf 12685058221)) (node (lf 12986944728738600517712) (lf 9150485880549023481910) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 141303956300009) (lf 140748494503944) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 1810581) (lf 117660831105088) (lf 1810581) (lf 1810581)) (node (lf 40136939708425) (lf 1116985074618466344) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911015) (lf 9371864833728054919240) (lf 16040911015) (lf 16040911015)) (node (lf 3293449) (lf 891802891542118436) (lf 3293449) (lf 3293449))) (node (node (lf 1400875) (lf 1135024766928781398) (lf 1400875) (lf 1400875)) (node (lf 6510223433) (lf 1116987273641721900) (lf 6510223433) (lf 6510223433)) (node (lf 9298240007368016167116) (lf 108856348991496) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3391835) (lf 9076870070726705397868) (lf 3391835) (lf 3391835))) (node (node (lf 134702322458773) (lf 1144009971319816222) (lf 134702322458773) (lf 134702322458773)) (node (lf 5973401685) (lf 9372062977818008420398) (lf 5973401685) (lf 5973401685)) (node (lf 139104933028083) (lf 140754334040102) (lf 139104933028083) (lf 139104933028083)) (lf 100060054863902))) (node (node (node (lf 4899282953) (lf 1116999921649516590) (lf 4899282953) (lf 4899282953)) (node (lf 8523341855) (lf 810740298346299432) (lf 8523341855) (lf 8523341855)) (node (lf 1925351) (lf 9371909859828724056118) (lf 1925351) (lf 1925351)) (node (lf 2089211) (lf 129749620490248) (lf 2089211) (lf 2089211))) (node (node (lf 88255274378863047984037892) (lf 139648916504640) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57730333745161) (lf 9371729710346070769708) (lf 57730333745161) (lf 57730333745161)) (node (lf 108807751488355205487591464) (lf 9371909871923351961676) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3309861) (lf 1071947978161913894) (lf 3309861) (lf 3309861))) (node (node (lf 12684992677) (lf 1135039055815114819) (lf 12684992677) (lf 12684992677)) (node (lf 1744981) (lf 9371756733043346669614) (lf 1744981) (lf 1744981)) (node (lf 140203907735787) (lf 138004279394316) (lf 140203907735787) (lf 140203907735787)) (lf 3178857)) (node (node (lf 1107989974220161190) (lf 100062001020958) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 136354006221012) (lf 1116991671687970868) (lf 136354006221012) (lf 136354006221012)) (node (lf 9150688575524852891828) (lf 1130531063107223622) (lf 9150688575524852891828) (lf 9150688575524852891828)) (lf 131948912074782))) (node (node (node (lf 12147925139) (lf 98966986031156) (lf 12147925139) (lf 12147925139)) (node (lf 46734412161093) (lf 963862685005905960) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852630117) (lf 954875276826345536) (lf 7852630117) (lf 7852630117)) (node (lf 14093884496544902398014) (lf 972859988789870606) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 88858040197222780681601030) (lf 954875284275494988) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15772246155) (lf 819749696624312364) (lf 15772246155) (lf 15772246155)) (node (lf 9150666052579047833768) (lf 1080980466318442580) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3350935) (lf 140750642348100) (lf 3350935) (lf 3350935))) (node (node (lf 16040452263) (lf 900812289282998302) (lf 16040452263) (lf 16040452263)) (node (lf 121510330671253) (lf 1080959575597252654) (lf 121510330671253) (lf 121510330671253)) (node (lf 1657386792662171752) (lf 1130494775867523092) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3211639)) (node (node (lf 8120606761) (lf 109957605818398) (lf 8120606761) (lf 8120606761)) (node (lf 2056415) (lf 9298077846437966217268) (lf 2056415) (lf 2056415)) (node (lf 136905775538391) (lf 1130537661385048152) (lf 136905775538391) (lf 136905775538391)) (lf 918826693899681832))))) (node (node (node (node (node (lf 548883) (lf 92365419733032) (lf 548883) (lf 548883)) (node (lf 991273) (lf 1135019264605519902) (lf 991273) (lf 991273)) (node (lf 1810525) (lf 9298113875234985246772) (lf 1810525) (lf 1810525)) (node (lf 136905775440087) (lf 1130537662458789992) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 954862087049461892) (lf 1080962874132160564) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 97926681115941660810297348) (lf 1144006672785080360) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906709733) (lf 1135019264605519936) (lf 15906709733) (lf 15906709733)) (node (lf 141304358887647) (lf 140751984590862) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 100617059377319) (lf 112163273048140) (lf 100617059377319) (lf 100617059377319)) (node (lf 59928820162573) (lf 900814488306450476) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906726091) (lf 9298276022413756923988) (lf 15906726091) (lf 15906726091)) (node (lf 3522881) (lf 1153051260133146692) (lf 3522881) (lf 3522881))) (node (node (lf 1433773) (lf 1080956277062172702) (lf 1433773) (lf 1433773)) (node (lf 9003002017000365523092) (lf 7822320302841473335342) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 141303419363565) (lf 1130533258775068692) (lf 141303419363565) (lf 141303419363565)) (lf 3449251))) (node (node (node (lf 7158066364012550996100) (lf 963864884029186092) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1466539) (lf 1117024657037197342) (lf 1466539) (lf 1466539)) (node (lf 8523620447) (lf 9372080995515052818484) (lf 8523620447) (lf 8523620447)) (node (lf 66528440393833) (lf 127550328258568) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 117659959222406) (lf 1116999922186387510) (lf 117659959222406) (lf 117659959222406)) (node (lf 118210990497927) (lf 7896161319033439420456) (lf 118210990497927) (lf 118210990497927)) (node (lf 7449927751) (lf 139646433230912) (lf 7449927751) (lf 7449927751)) (node (lf 141304157634800) (lf 1153040261929697302) (lf 141304157634800) (lf 141304157634800))) (node (node (lf 2751782921) (lf 1135023667417153620) (lf 2751782921) (lf 2751782921)) (node (lf 6376005647) (lf 954857685445673004) (lf 6376005647) (lf 6376005647)) (node (lf 132507057873101) (lf 9298276037806919712880) (lf 132507057873101) (lf 132507057873101)) (node (lf 3375445) (lf 140753326932048) (lf 3375445) (lf 3375445))) (node (node (lf 12282388627) (lf 810743593928343582) (lf 12282388627) (lf 12282388627)) (node (lf 118211661586583) (lf 8855401021365870575662) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577880275) (lf 140754333909014) (lf 16577880275) (lf 16577880275)) (lf 13086752803))) (node (node (node (lf 2617319431) (lf 107214061174830) (lf 2617319431) (lf 2617319431)) (node (lf 2072765) (lf 6715398561528040243240) (lf 2072765) (lf 2072765)) (node (lf 843877) (lf 8855355989767643299894) (lf 843877) (lf 843877)) (node (lf 136905641238745) (lf 107757508788232) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 86441664369572064459407374) (lf 131948912050211) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 48933166964745) (lf 9372026945722454507560) (lf 48933166964745) (lf 48933166964745)) (node (lf 1908841) (lf 1135017065582428232) (lf 1908841) (lf 1908841)) (node (lf 3162383) (lf 1062939679261327396) (lf 3162383) (lf 3162383))) (node (node (lf 11611234443) (lf 131954482479200) (lf 11611234443) (lf 11611234443)) (node (lf 62128917192781) (lf 9372080991117006307372) (lf 62128917192781) (lf 62128917192781)) (node (lf 9298240007367613317292) (lf 138004279394312) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3375457) (lf 1153055660998295662) (lf 3375457) (lf 3375457))) (node (node (lf 9002857884217955877012) (lf 954862082686615582) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 66526963769429) (lf 819754094670823476) (lf 66526963769429) (lf 66526963769429)) (node (lf 139104933028069) (lf 1130522266879852612) (lf 139104933028069) (lf 139104933028069)) (lf 109964249595934))) (node (node (node (lf 9887797121270128132100) (lf 1144009973803499566) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 175926223028284) (lf 7379517376979811090472) (lf 175926223028284) (lf 175926223028284)) (node (lf 1925315) (lf 9150666024534118629430) (lf 1925315) (lf 1925315)) (node (lf 14020088513050675216444) (lf 1108015258624950280) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 125906229502117) (lf 954873085252239432) (lf 125906229502117) (lf 125906229502117)) (node (lf 128107668906181) (lf 7822230229749414133804) (lf 128107668906181) (lf 128107668906181)) (node (lf 136905372803301) (lf 9150666036628746534988) (lf 136905372803301) (lf 136905372803301)) (node (lf 3309863) (lf 9076861025044543668262) (lf 3309863) (lf 3309863))) (node (node (lf 61026049810471) (lf 1135043453861691459) (lf 61026049810471) (lf 61026049810471)) (node (lf 64327135043605) (lf 7896026214343152943150) (lf 64327135043605) (lf 64327135043605)) (node (lf 1144046262788374758) (lf 137999849668622) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 3244397)) (node (node (lf 4362526773) (lf 109955995140126) (lf 4362526773) (lf 4362526773)) (node (lf 761939) (lf 7896107282434980642868) (lf 761939) (lf 761939)) (node (lf 69827109511255) (lf 140754334302278) (lf 69827109511255) (lf 69827109511255)) (lf 138549404860446)))) (node (node (node (node (lf 1204357) (lf 1116985077504344104) (lf 1204357) (lf 1204357)) (node (lf 1007677) (lf 1080980466318344222) (lf 1007677) (lf 1007677)) (node (lf 6241820749) (lf 9150548929844295155764) (lf 6241820749) (lf 6241820749)) (node (lf 140204310421687) (lf 1130537662727225452) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 3691241495) (lf 1135006070465912884) (lf 3691241495) (lf 3691241495)) (node (lf 112713432342661) (lf 900812290893873192) (lf 112713432342661) (lf 112713432342661)) (node (lf 16443613413) (lf 1080980466318344256) (lf 16443613413) (lf 16443613413)) (node (lf 9445881521099733975230) (lf 675621313334919188) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 127005875364007) (lf 1135019269370642508) (lf 127005875364007) (lf 127005875364007)) (node (lf 130305886871749) (lf 94564442964012) (lf 130305886871749) (lf 130305886871749)) (node (lf 9224444023324234301610) (lf 1117010363385905238) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3227973) (lf 140750776565830) (lf 3227973) (lf 3227973))) (node (node (lf 1974447) (lf 783720896249823262) (lf 1974447) (lf 1974447)) (node (lf 65426915254295) (lf 7896125293534955274286) (lf 65426915254295) (lf 65426915254295)) (node (lf 17248952559) (lf 140754333892628) (lf 17248952559) (lf 17248952559)) (lf 3391869))) (node (node (node (lf 2483101701) (lf 107213927219244) (lf 2483101701) (lf 2483101701)) (node (lf 1548349) (lf 1144050653250650142) (lf 1548349) (lf 1548349)) (node (lf 6376054815) (lf 963870381587300406) (lf 6376054815) (lf 6376054815)) (node (lf 66528306077785) (lf 882787994900283400) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 5972877321) (lf 109955995164736) (lf 5972877321) (lf 5972877321)) (node (lf 1035937878814244998) (lf 9298113868637915480104) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 6912794663) (lf 1135043453861691456) (lf 6912794663) (lf 6912794663)) (node (lf 3416479) (lf 747687703466000420) (lf 3416479) (lf 3416479))) (node (node (lf 7046766629) (lf 117660831187030) (lf 7046766629) (lf 7046766629)) (node (lf 7449665551) (lf 9371900847131911159852) (lf 7449665551) (lf 7449665551)) (node (lf 132507057823949) (lf 16844423176) (lf 132507057823949) (lf 132507057823949)) (node (lf 3539285) (lf 1153051261475323992) (lf 3539285) (lf 3539285))) (node (node (lf 3557187621) (lf 918829986595848222) (lf 3557187621) (lf 3557187621)) (node (lf 9076798002144061571222) (lf 1080959575597514798) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 68727597867093) (lf 137999850012710) (lf 68727597867093) (lf 68727597867093)) (lf 94568939094046))) (node (node (node (lf 2617434119) (lf 95668451147822) (lf 2617434119) (lf 2617434119)) (node (lf 4362592287) (lf 783718700582027304) (lf 4362592287) (lf 4362592287)) (node (lf 876611) (lf 7896161326730020814902) (lf 876611) (lf 876611)) (node (lf 1153058410315284696) (lf 140750642249736) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 417827) (lf 136350381572160) (lf 417827) (lf 417827)) (node (lf 44535120437257) (lf 783720897457799212) (lf 44535120437257) (lf 44535120437257)) (node (lf 66528037642313) (lf 8855392030659290234956) (lf 66528037642313) (lf 66528037642313)) (node (lf 3408159) (lf 140748494864420) (lf 3408159) (lf 3408159))) (node (node (lf 15771984011) (lf 138546787385411) (lf 15771984011) (lf 15771984011)) (node (lf 7718215763) (lf 7527082325669036064814) (lf 7718215763) (lf 7718215763)) (node (lf 69826572574767) (lf 138005219033096) (lf 69826572574767) (lf 69826572574767)) (lf 3490145)) (node (node (lf 7986405415) (lf 1116991671687872542) (lf 7986405415) (lf 7986405415)) (node (lf 6510288969) (lf 9371765743541136310324) (lf 6510288969) (lf 6510288969)) (node (lf 136905641205941) (lf 1130538759554515012) (lf 136905641205941) (lf 136905641205941)) (lf 116561319460894))) (node (node (node (lf 9961448981879698046982) (lf 900827139937992756) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 614467) (lf 819747497601056808) (lf 614467) (lf 614467)) (node (lf 1597603) (lf 954873077803057216) (lf 1597603) (lf 1597603)) (node (lf 9445872513900345131228) (lf 972859988789870604) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 8412490009117514285188) (lf 1080973869248479299) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1044953874296258756) (lf 9150395803058917769260) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 136905372803241) (lf 9372062994310682837068) (lf 136905372803241) (lf 136905372803241)) (node (lf 3359023) (lf 7969885260326791331908) (lf 3359023) (lf 3359023))) (node (node (lf 11142328850567594852390) (lf 1144050657881211000) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 102762974708232082422267924) (lf 9297978763947629002798) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1144046262788341934) (lf 138003205521422) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 3457393)) (node (node (lf 532535) (lf 6442975262) (lf 532535) (lf 532535)) (node (lf 104576584825608356753915930) (lf 9298059832039456702516) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 65428660084791) (lf 138004682096720) (lf 65428660084791) (lf 65428660084791)) (lf 139646432993310)))) (node (node (node (node (lf 1204359) (lf 819749701120606252) (lf 1204359) (lf 1204359)) (node (lf 94905178124558540946620442) (lf 1080981565829988382) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 16980353237) (lf 1116991671688233012) (lf 16980353237) (lf 16980353237)) (node (lf 135805189939383) (lf 1130537662861443182) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 47832447049751) (lf 100060054945846) (lf 47832447049751) (lf 47832447049751)) (node (lf 7822338331541218279556) (lf 9371846801737359360040) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443547813) (lf 117654187327552) (lf 16443547813) (lf 16443547813)) (node (lf 141304359002353) (lf 1153051256911921172) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 8486322024707362447522) (lf 963886881576763476) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 129756131049668) (lf 1144008871808335916) (lf 129756131049668) (lf 129756131049668)) (node (lf 68727060930605) (lf 9372026971011221946454) (lf 68727060930605) (lf 68727060930605)) (node (lf 3342663) (lf 9076861042636729712710) (lf 3342663) (lf 3342663))) (node (node (lf 1974441) (lf 918828887084204062) (lf 1974441) (lf 1974441)) (node (lf 103366625961301253300994070) (lf 9371864819434403758126) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1153054011731837160) (lf 137998776270870) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3506557))) (node (node (node (lf 4630683653) (lf 1135001672419401772) (lf 4630683653) (lf 4630683653)) (node (lf 4094074925) (lf 774711499179786280) (lf 4094074925) (lf 4094074925)) (node (lf 17114587351) (lf 1135007169977516086) (lf 17114587351) (lf 17114587351)) (node (lf 141303956300021) (lf 747687700647411720) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 729097) (lf 116553870237760) (lf 729097) (lf 729097)) (node (lf 44535120453701) (lf 9150548923247225389096) (lf 44535120453701) (lf 44535120453701)) (node (lf 15638257831) (lf 8855355999663247949896) (lf 15638257831) (lf 15638257831)) (node (lf 3178761) (lf 882795692287361060) (lf 3178761) (lf 3178761))) (node (node (lf 15637749927) (lf 1117010368419266646) (lf 15637749927) (lf 15637749927)) (node (lf 12322920488879004368910) (lf 9298122878036193493036) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 139104127590605) (lf 137999849668616) (lf 139104127590605) (lf 139104127590605)) (node (lf 3490135) (lf 1153051262549065832) (lf 3490135) (lf 3490135))) (node (node (lf 99517816152213) (lf 1080959575597105182) (lf 99517816152213) (lf 99517816152213)) (node (lf 1777753) (lf 9150666020136072118318) (lf 1777753) (lf 1777753)) (node (lf 112434676557187077582258228) (lf 1130534359494672422) (lf 112434676557187077582258228) (lf 112434676557187077582258228)) (lf 107214061027358))) (node (node (node (lf 13355901063) (lf 1080959579020197934) (lf 13355901063) (lf 13355901063)) (node (lf 8523341879) (lf 810740296198815784) (lf 8523341879) (lf 8523341879)) (node (lf 1925349) (lf 8855401025763917086774) (lf 1925349) (lf 1925349)) (node (lf 1024123) (lf 140750776483848) (lf 1024123) (lf 1024123))) (node (node (lf 1466531) (lf 138549404860480) (lf 1466531) (lf 1466531)) (node (lf 57730333810761) (lf 8855220876281263800364) (lf 57730333810761) (lf 57730333810761)) (node (lf 108807751488355205487820840) (lf 8855401037858544992332) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3522847) (lf 1153051257985663012) (lf 3522847) (lf 3522847))) (node (node (lf 11611234469) (lf 1117024657037197379) (lf 11611234469) (lf 11611234469)) (node (lf 16309199059) (lf 8855247898978539700270) (lf 16309199059) (lf 16309199059)) (node (lf 7449960495) (lf 138001997414412) (lf 7449960495) (lf 7449960495)) (lf 3195235)) (node (node (lf 105015642742935) (lf 918834384642424862) (lf 105015642742935) (lf 105015642742935)) (node (lf 136903762043081) (lf 963869282075672628) (lf 136903762043081) (lf 136903762043081)) (node (lf 139104664330421) (lf 108859906195526) (lf 139104664330421) (lf 139104664330421)) (lf 6442999838))) (node (node (node (lf 12013723795) (lf 963869282075574307) (lf 12013723795) (lf 12013723795)) (node (lf 1663171) (lf 9371765736944066543656) (lf 1663171) (lf 1663171)) (node (lf 7852597349) (lf 1117002666804314176) (lf 7852597349) (lf 7852597349)) (node (lf 9335178535360133824700) (lf 140751984590860) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 30239724216359) (lf 1144024264971190339) (lf 30239724216359) (lf 30239724216359)) (node (lf 630859) (lf 7527091331768779194412) (lf 630859) (lf 630859)) (node (lf 9150666052579048063144) (lf 9150548947436481200212) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3195187) (lf 972885277557784644) (lf 3195187) (lf 3195187))) (node (node (lf 11745452199) (lf 783718697226534942) (lf 11745452199) (lf 11745452199)) (node (lf 134704738771141) (lf 954858784151830574) (lf 134704738771141) (lf 134704738771141)) (node (lf 62129856946257) (lf 138005219033102) (lf 62129856946257) (lf 62129856946257)) (lf 3277173)) (node (node (lf 532533) (lf 139646432968734) (lf 532533) (lf 532533)) (node (lf 2056413) (lf 918833286473154612) (lf 2056413) (lf 2056413)) (node (lf 113039213253971786519593014) (lf 1130531064315183192) (lf 113039213253971786519593014) (lf 113039213253971786519593014)) (lf 92369916002344)))) (node (node (node (node (lf 1335435) (lf 900827139401121836) (lf 1335435) (lf 1335435)) (node (lf 2056381) (lf 131948912312350) (lf 2056381) (lf 2056381)) (node (lf 2072797) (lf 9298239976024551850036) (lf 2072797) (lf 2072797)) (node (lf 9150697582724241866934) (lf 140754334679156) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 100065692762246) (lf 100062001127478) (lf 100065692762246) (lf 100065692762246)) (node (lf 1630279) (lf 8855355982071061905448) (lf 1630279) (lf 1630279)) (node (lf 7986815079) (lf 1144031961552699456) (lf 7986815079) (lf 7986815079)) (node (lf 1157564759124410608) (lf 891795194960723990) (lf 1157564759124410608) (lf 1157564759124410608))) (node (node (lf 1384489) (lf 1080980471888609364) (lf 1384489) (lf 1384489)) (node (lf 5436432455) (lf 918828888426643500) (lf 5436432455) (lf 5436432455)) (node (lf 68726792233005) (lf 1117024657037197408) (lf 68726792233005) (lf 68726792233005)) (node (lf 3359055) (lf 140751984590928) (lf 3359055) (lf 3359055))) (node (node (lf 92487031301390908245950482) (lf 1080958476085461022) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 122610110881943) (lf 9150539919346505515054) (lf 122610110881943) (lf 122610110881943)) (node (lf 7986896979) (lf 1130534358420930582) (lf 7986896979) (lf 7986896979)) (lf 3408255))) (node (node (node (lf 13221798021) (lf 810743593928343587) (lf 13221798021) (lf 13221798021)) (node (lf 1548469) (lf 774711501327269928) (lf 1548469) (lf 1548469)) (node (lf 1585320401457348696) (lf 9371846809433940754486) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 141303956299993) (lf 891803990382395400) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 14765490324) (lf 6442975267) (lf 14765490324) (lf 14765490324)) (node (lf 48933703852103) (lf 1134999473396383784) (lf 48933703852103) (lf 48933703852103)) (node (lf 16577781959) (lf 954873078608461896) (lf 16577781959) (lf 16577781959)) (node (lf 3326217) (lf 8560181053094384680996) (lf 3326217) (lf 3326217))) (node (node (lf 3154485291) (lf 1144031961552699459) (lf 3154485291) (lf 3154485291)) (node (lf 7583965257) (lf 1135001672419639340) (lf 7583965257) (lf 7583965257)) (node (lf 9298240007368016167084) (lf 138001997414408) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3440987) (lf 1153052362329145452) (lf 3440987) (lf 3440987))) (node (node (lf 846776247694688404) (lf 819754091852234782) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 53332287348809) (lf 9372080992216517935150) (lf 53332287348809) (lf 53332287348809)) (node (lf 136905641320661) (lf 891820486613844036) (lf 136905641320661) (lf 136905641320661)) (lf 107214597963806))) (node (node (node (lf 9740205152082650513412) (lf 1135002771930857507) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 12819292335) (lf 8855247895680004816936) (lf 12819292335) (lf 12819292335)) (node (lf 1990887) (lf 1080963973644025910) (lf 1990887) (lf 1990887)) (node (lf 2056435) (lf 130849266335752) (lf 2056435) (lf 2056435))) (node (node (lf 88255274414891845003001860) (lf 139646432993344) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 99135754527527676485877828) (lf 6715425585324827770924) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 108807751488355205353373736) (lf 1080976068271931468) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3162407) (lf 8560262118987189125158) (lf 3162407) (lf 3162407))) (node (node (lf 15906218149) (lf 1135039060579942512) (lf 15906218149) (lf 15906218149)) (node (lf 64327135158341) (lf 819750793988456494) (lf 64327135158341) (lf 64327135158341)) (node (lf 140203907735783) (lf 138004547862540) (lf 140203907735783) (lf 140203907735783)) (lf 3211625)) (node (node (lf 1107989974220161174) (lf 1080963973643681822) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1117012018962530504) (lf 1135006070465888308) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 9298262528114529304756) (lf 1130533262130511942) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 131954482479134))) (node (node (node (lf 14295408787) (lf 98962489499700) (lf 14295408787) (lf 14295408787)) (node (lf 55531042086981) (lf 92365419708456) (lf 55531042086981) (lf 55531042086981)) (node (lf 7315693637) (lf 963882476215304256) (lf 7315693637) (lf 7315693637)) (node (lf 14093884496544365527102) (lf 90165322481678) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 88859811120685952419553314) (lf 963882476215304259) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1053954476615417994) (lf 8855256905078282829868) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 9150666052578913616040) (lf 1117009263874277460) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3375425) (lf 8560262135479863541828) (lf 3375425) (lf 3375425))) (node (node (lf 16040583343) (lf 918826688060915742) (lf 16040583343) (lf 16040583343)) (node (lf 134704470204565) (lf 1116988373153087534) (lf 134704470204565) (lf 134704470204565)) (node (lf 1657386792662171728) (lf 1130512368053829652) (lf 1657386792662171728) (lf 1657386792662171728)) (lf 3252619)) (node (node (lf 991285) (lf 954875276826345502) (lf 991285) (lf 991285)) (node (lf 1728715) (lf 9371864822732938641460) (lf 1728715) (lf 1728715)) (node (lf 136905775538359) (lf 1130538760896692312) (lf 136905775538359) (lf 136905775538359)) (lf 918841537642201128))))))
set_option maxRecDepth 524288 in
private def p28863 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19b4818853ca0cf418c05680b31d323a44832c3a51f4d418e0ec903aa0c3168482fc66d0bb141762c88ecea0b7187c0ec8e98805b3b1482b802ca0b3053411642af85c60aba817c031205d415e81684b504ea0b94157402d9d8e3b1475e802d205941567db90539d920cbc73f5049807a4122828c0cb095e040a016c0490052017c35f86fd0e2e09b40168ecd09560a8c1c4904d209f1924767504d809200a402f86b90f161c3413680b31d220f74822c35d06f20a1c75b402d805a3abc822903aa0971e443a4843ca08b12dc06981d9208704dc08d402d809200a402f86bd0e8a1b9c35f86fd0e2e09b406584af20863b3481081031d32072c8224029805200c4016904aa08b12bc13686bf0dfa1c5c15183890145410e25780cb009219048228e99209a1af4821874503961b9c081504d80be02a4014803120973a4475b837904e6122c824c2e70535411625780cb009241240e58103208a1b7a824c3a5016602940398e90a08712cc25780cb04da1ae435f86bd20861e2c37e87450b1a1d5c38b86e71d92411c281859908a5411e13680cb095e040c15181cb0712187a821c4af019609b435c86bf0d7a1e2c37e87450eae1c5c37382a302020e240b290430c3d1c4e75e8ec300923b348208713208b1e2435b9036a0071a0c25780cb04da400c30e8465071215a415181650e2a40e4080504388ca16642b584530a063b22820c26d09560e2c1514fb782fa3eda81fc59b0bf1409e81386e8a07b015c81dc0ad1d3140e63a286e6a06f39c402f503588ea136a2b8c4b90c4611942b8439f873e0e6c20250339fd21d72818c4650bb140be135848106c60a1a816c0b71d850ece30d856308e10ec61d883f907653e5e02c8f96a0570d541d750298b421254238470784e61c1a0e4c1d30391409e37e876309ad409615a82e109b6408e23c8eb69ce300bc0158e70a04312ac1ca82a283c71d1435e41e183c208840f14035819200d20e4c0cb0391407e06581cf0252040c7fb84dca03b0e8c158501b801602820e4c4a3009e040a0e2c1c90436071280cc0bb0cb2109c12e867d1eb2030a7c3c0591f0d405e80b8bdf04762b8280bc235046208cc57840a787ee0fc4130868e8147029c00b80a2a02b18147dd4547849e10a47eb45438a8e115c2a150138f2a1bb63b886eca023128426d500f827e05ca806c49901e50dd61ba8404a017097c0ed500980e60282803c6fd0ec5188632e865b0d41187630e845f0c414016260811ca00712e4341861a86af0d5c2d4500181aa051c0134fff839e040a344c01908e105fe0bf86890ad11dde136805305451b6e36d87690eed3ff60d0822c9ff7034c25e84709ff315bc35b4ff78ade1d727fac2db058234fa7f9c3690f261cae3c3872a8edb195c3b645a788e2197c2d384049fe309b406586df0e26040c2f582a29fdf0b9c27a478f896213da357c78f0d5e1d2421f4fed881a19927f5c26b05093fa63c4871281bb032406e41b184d611e41668284806b06c423d803501bd0b4623c82d109b53f9e2eb86729faf3f5c21f4fe5882a0a2c18a4fe38cba10dc30a868e9fc302ec12a808f01853f7e05d825900da03127d5c24d1f553f762e985c308e13f6e11d851f0cd13f662208fd784ce3f563a787510e093f4e32d84170b9219da7e8c4130a2a1db27e7c3991f9b1ac43684675883619d27e5c3410a9a3ca27e4c65b0ce619d42d0848f08e13f1e01e82968567015c1594fc58cba17ec34783f90b513f0e220867f1f833d5c3a346cb8f0e1b2a159c275075212fc1594fbf84c61a4a7dec48b05293eee130868c9f730dec1ee4fb781a612dc09b81189f6b17e422484da9f67105418c4fb18ba219427d7c1a103b93eb601e80869f5708d41334fa986fe021a7d3c07301491a4e32e86929f4b0d542024fa3893200fc14c46d98f161b627d0c4b51f393e7e01d81bd010d0ab613a82ac9f3b09d41574f9784ea3e72366cf970d990cce1998f678d661b4a332c6570cc91c8e7b387229f3b130c1574f9b8982046a03bc077013d3e66039809e8e3f1c7c7cbc79d0e8d01fe041807f004d3e5620a83829f2709d41594f918e6e11027c7c5490a2215fa3bfc69519491b163bf86c49f1b1e7438f47678efe1d9a7c5c65b0ce93e263c5870c9f0f130c08d47318f3a1cc2359c6b30e451bae3c886ea8e6f3d7c3a447118ea21cda358c6b10e691b7638887450db93e1620d831a9f0714442c1468d8cba1a327c0c70d0f161d7a7bfc5b10472199a3b5c5050a7d13fe3b5857e89fb13f422a84fe8f37115422b85668ed71e6c3ce876a8edf1acc3b74f7d9eae1e3233dc6590862153433d4f7b83ca089c0c14f7981aa035c1164f558cb215347aa4f778dbe1e243854f758cb6091429d86769ee713442c04f7184ee09e42024f6f869a0e627b6c2750976015c1574f6b83423da60a2823d04591d567af87008e0f125414d456f8f121b7a2b6c56d08ba15ba35ac6b50e0d1bd635a86f48d571aac3aa84529ecf1dc43d04f6582e61e84378c7710de11bbe3ce86ee9ec70d541c24f618266160a3b6c57f0cd21db47afc7910f1d3d7637f8f5b8f3a1b327acc7a30dab1d4436a4f578f3a1e6a7aac251086219fc7a9c2671ea31e6c3ce86fe9e9f0d047a6c42508813d2e05d8429049e030a7a4c2f9062511161a0833919cd110e22283e50885) (q (ReplayFast.packedGroup 6 0x106c7ba410b844e088c0ee41038946032c08581028e5315d426a47178c4e40fa386c4bb1f391ba612f8f6a8dc31bf4374411d82520472215c073004e107417d831886cb12e48294287886e3efa142c03704da1b84374878b0dfa1c3438b8285050e0a8c1b2836108560bdc1f7873507310a6e094862b095a042e7fb84da805b034c0ec8f9a805300a471c81331c7200a408582d51d6e09cc16e8ec305923af415a872906f200f414d8455005a3a641d187868ec701647ce47299d2238e235ec3690c3f1d241bec7910e510dd613690448217042c8238ec2822b0df41ba410b9c72042c08a83a3207516661358286822b38e42cc8115206e38e208ace39022a16660218e7e822b042c13a80290d7e1af437e87450ec61b9c2cc8057022a3b3424f862b095a409475784c30561045601484bf1d8a187c812849d09463b2408a8eae8c3f00a430f8ecf039607647648eaf093a1c4e0658102823b032c25187128217042c75e411582fa4012085ce39009200a40858eaf005a3a6408a83a507123b3431581cf1f6904560858eaf1c72012408e86bd022a1d1476686e70959047671c8049206d0456065802909421afc35e86fd0e8a1d8c37381030202072c0b28115206a137476385730aa23b2425c85ee822b00a431286310c3e3b2c25c8ec90aa239c426c83772045042e0858e39009200a40168e9900aa0474766862b2072034c01484a10ec61e14825901109ba046408a8449097a072c82785f69d9f00a431286311d963b3c2d090538d061862085c029098e04ec71c80490b32042c81cc6fd0d7e40da08ed04b2009042e02a80d3005212843b1878520964014766862b2072404481a84dd1d96112423984791d8e3adc1bb810b023a117c767864520bd042e2b981cb021617dc2f7904f8a9a3b22802c05501a60764802504b82fa414a30fc0290c4a18c430f85a11d953ed625180cb02061ba437e87630f0a3ed2823c0b71c7141161c682a28f0f015c15847358e6a1e1c39f503da0961ca281cc4770c4e4042738c02909ba1364318847308ea3b2c7388ecea05b1d843a286bd00bd401e80386be85cb015c1724ec584ea015c1d482b0805338e4816903d205a00a415a8fa11d893f0e2138fc28ecb1e2c3b246c78f121b1a818c39f07c140b675e8029205a3b0c1638e38a05b38e475e80291d8a0af475b8e910df3122c37c47798dd216e437e87789d2302cc74846f986f240c2364c79d0df2085a2ccce99005b02b471c4029805a00a481e8e3880533b14014802c8aaf168430c40299c723af4014902c89571bf43644029808240ec02a8eaf024e16640598e91095e049c065802904da017c25586b91d9a1e2c1d2870d07ba155c822501d88ca15aa016c02d1c713e1e0698f86a007182c0f046df80a61b7a7ffc60b07613fc6139829a9fdf115c2b54fbd87fe0fec1d54e71a0c23b1a0e8c1d10bf11c4e0e681028aaf0de41bd85571d6d1b7e82082af095b032c25643b38a06148a172c4b504ea0b9480e41d384da074c8109051055f40e438a402d9d8a00b41d982af1fe20abc08f8473096e13ec05b8ec305ca39c2255c047039e040c36f87890d6e12ac02f455789023b2a157d02d209e0aba1efc5fb08e10abe82b8ebd00920abc25b84b31d5e3b3438980290aae017a157cebd07be1c4c76680490052017c35e87450dce0abc75781cf20a10abe1578473026e400a1efcebd205a012415784730896111c014805f0d7e1af437e87450e2e1b9c151838907be3abc82385a11f790f7e23983df1f7b3b2c2408eb720ba3fba1efc5a120c6187a157cec708fe3adc13983df096a0aba1efcec708fe3adc139847d1d9611cc75e83df08be12cc38982e706ee40c47de85d90bba106c12080be87bf0124763847f1d6e11f4765844b088e0f7c76190370d7e1bf438b90411d9a168422584470d7e1af437e87450e2e1b9c151904707120e3482d8eae87bf012401482e706ee017c35f86fd0e2e0a8c1c483de805b3b147ff802ca09b0b8c27c47578f161d5c229411b81a6046a824c5f920871dcc3bdc7890ef53ffe82b8e709fe3049c7574e719d7a049c82a8eae805b3b1482b802c9b53032c02384ad895a3ffa280c5050a810e761358031050d00b60168ec51d7a0e7475785010b3240b22f7c5050ad5166602480290c82017c76685578d7a073c3a286e720a1140675e8e71095e032c024826d00be1ae435f86bd0f161bf43a287570e2e1b9c1519051020205942cc8ecd0bde114c28085571d9230f62c284b10ad5166625780cb020205941368598895700a4816439d9d8a0e741d9d04f20590e768168ec5096e034c016839d0396410a1cecebd009200a402f86bf0dfa1c5c35c878b0e1a3fc4136839d1d9a12ac151838920990e7601484b701a6121c6d49063023a229c61e82e71d6e0a1c1ae839d1d960d9c74880ad20ca3a621cec5a120c2187c30d83b3073a098c348503184e641227f8cff11d791666259904708ca166422985571d9216142b55003a0ba13da7f8c625009209b405b8ec30052017c35c86bf0d7a1adc3c586fd0e8a1e243ab87170dce40c475780cb095e41440808ff103963b3425990470b32114c2ab8ec91d9e16148015031809202dc761802900be1ae43c5870d096e00a4312826d090e41747f78eb7050e0a141ae830120ce3b343148ecb1d9e) (ReplayFast.packedGroup 6 0x399c7458043006a3c14018805f0d6e15bc0178ee7016e02b47968ea908f6072c3898eaf09463c5c1728f3488cb11942ee447ba07601cc14b8e671d16010c01a8f050062017c35b8fe9005e3b9c04f80a300ae0e2478b84af05450a5e01a8f05204a399a01ac0351cf102be0178ee7024e399a01ad03b007a00bc7738e8b1cce02bc79a812b094600d43838f4108ee0a5c79682dd0c5e40e480384da852f02bc79a903b007a00d40178ee71cce04ac74580610056010c1bc8297060211ec35c8eb700bd11ee733802b0d86019201ace8b08f63cb4170803488f700bc7738e67015e3cd42518e8b02560ad481c86b70ade010c38981e30ec211ea36cc45f203911ee0178ee70946399c095903b007a073431a8ea909b601cc23d84771daa3d040de8fa8815f3a2c057803485c7015c1d740afa0760b8c37c8f2d1cce3e8402b80af1d51169637f82668aaf126480f41ab8b4a06aa0abc03b092e06f4078413785c2155a064c499007e0a72017c1371cce00bc064858d02ad05762868150819304dc0be84bd1fde04dc0be84bd023e046400580c9022d055e0998f348193047c73381371c2204b476a80ef01e205740ab81a1045a09842b6402f826e00bc79a8fb700aa408c754402f826e12f47458e67005e032415a82c90ec63c5a064ce67207239e2017c13702fa12f4745802f1daa04d408c8059006b3c5c1928f24805f04dc7d1813702fa399c25e847b005e1ae436c80c9035a120c7a080351d2a3cf478b8059026e399c7c98f9d0ad6119422b903706f60f5c2ee4f3d83c61d8409b8e670592128480884d90c4a18d42b98f2d0ad60dec18ec46508ae177209bcf3d204204dc79a8f45063a3b5481f847b093a3fe426c503f9e8a39e48108e670ec2078c74590398056010c02f431d9e7a04dc79a831d1ff315e4792431da0723cb47fc81e30ec23d1479e81371e6a1274810878b09b23c1423984771e4a00fc7a0832306ee3c5c18e8ff0a07302dc7334ff99cce3fe47a28e671cf200ac810805ea05318d4168501f807e3fc27a2c1371e6a399c75bc2db1e49137e01e87068533122c14c44838366120a09bcf3d1cce04dc15a8e8b065e02b478b8ea90953015c7d041379e7a137c09b8ee71cce39e4015902109523a2a26fce6709be40da241c4830191137e26f8f451daa3c9415a8e671cf200ac81c90211e7a017c35c8f891d6e41447824eb7890a3ada7a2cf3d203e3c948258f05205240fc2468e671cf200ac81c9021060a017c35c81951f1213dc7f584811e8a190c7a0504ba07e123479e904b1e4a413c828c2e306463c5a827c19509f1412e79e901f896a407a814c2b52052137c796504785f2143a822c1a103bd40fe24680ef007640ee74a80b31ccd40e67338ff980863a2a254c4a9008e05ac02f8ff90201137e26f8f44a0433cf48108f351d160cbc78b8e67207202b475450399cce0b9481bc0b71e5940a673382d91e4940961678f24a04702b473350218266399a80fcf17065e3a2a14cc2e3053140362618118a00b013c0e687129fcf1cac39d4fe38342097c0ef4fdf87e20eba7edc48d01dd3f4608d811901e21ba40774fc7893203c27dac49901dd3e8e2c78f44863b0ad41708f051e4a15e43c54317862e0fd418e479d8f3a1e021bac05106e93e6e2de84709eff1d1c21f4f7b887e1aa43a44f7580e63eb27b5c1a906ad3b3e0a684709d9b0dfc14e4ecb87a20f0c6894ec9860606c2763c26104590476027811c9d8b168431b83649d8711dc31884da8f0300cc3c04599890216622abc3791fe1137e3248ec289bb12cc31c8556888f137c22384dc8e0f0dfc38347518c561d42761c59509f93afe17d80629d7b0cf44c24eb984be3dea75bc3051fd53ad632383868f3b3e043c547698ed23afc1668eb48f233d6c061478b88f21362158c4bb05611e261578eae8f030c140d8477183de2f1a3b4c2c1056e3ae23adc17d097a04623acc4c305611d46251901e8e9f195c7e8429b89460a6a3a2c2732051074e02981d28e8709b4810417f8b1e05fa3a0c6571fb519ae32d8fe6818b02ec06240df8cae19aa064c0c901bd0a0e1358282851309ac14440c78176031a061c0bb0185030605d80c0820b032c08240fd819603f2151c26d05450406065810081ff032c07f46818cb21a0233ec6590cf91c2632b8f7e8ccf195c33346698cae19a233fc6590cfd1b5e38486d68def1d4437b46fd8ea21d3a35fc6fd0d7d1ab63a286ac8e2b1d1438a471d8ee21c72354c7910d51085e3c882168e371e4438d46fb8f3a1bea39fc7690f01067e3c5819e8d871e2c36140098f120022229c75b08a51cf63ac845287df1d0c1f7473b8e7e0fba37dc73b07dd1bde3a083ee8d531cf41f742178df6085a0cfc6f7033d002635480088d5b1ab40044eaf80a6414274cc0d120190d5e32f83568ceb196c33a4e9188663f7a01ac12f006939fe1398fc68b53197c2d4415181aa0542345c65d0d151a3e32e868e8d231974348411981a6046208bc0d3022d0bfe13b82fe81e7034407940f181a203c2076c0d101d903be06880ee852f09cc14b429d84e60a72287c6610a1d19ce32d86728ce3196c338466f8cb619ba158c275056106ae06b81aa81d7034407546778cb619da14cc27305310a561398294805b01540164e71897e3b1271cc2611fc51e1e1398fa28e6b))) (q (q (ReplayFast.packedGroup 6 0x3d6406142e5a05e0b9406141a381ae068a79ec3f11e79448e33081490459448611e80e70b9e070288fc6992029447627485cf0ca1446e04080bea233066c06c81bea11b0a2c846511780aa04627e2c07d0102009a344c261034213b434c8fc5202a18148798e390aba157c0ee81df0d123fec01280a0a22b0fc405f511388663f82630c20503de3182887d10f04cd44461458316a21f3d74062510d849a093c4da510b8dfe44267ad8e909fdf11547f74ecf844e08747675107844e08740e05105882219a2881c1a50b5144060e081c321ff00ec07750fd8ede1c0a87dc24b04cd43e6415882f08e1250e4a1894708e143de28b8b1e9f8b06942e08fc4a1eb08f4873c08521cd0a1e30182868347068c01350f38b9e1932189c41505160c4c1c046f39d22096437950f1883a02fa870c61321c143be17c82fb02a13b3e7bc8ecf045943b6127824b13b943ae09e8162a1d3069411650e7883202fa872c22d1ef2052423850e38aca11c2870c60f08e1437e35a8266a17b1b5c85e50dd812e10bc061431387fe0c4a826c5152099434e2388609021e0772860c1a1033d42e60db81628b5b16b43ab46098bfe1824238507f883a41fa745c25b1d153f0e32c8fc2855f12bc15750a78946429a814c40920511e76166879ca15b17448694295892a0a527d1c25b1f45425621190c086eb12741ba508b88ee42b283cc33921153a762179094806b04a401a419f847a3a72067c0cf033d40be21a90788d73095c35c5025848242e27dbc41f20491d0e2088fb6850b12d414240af85a640ba01bc037015d04de01e813680a301443a14075837201d2394c4950e513ed601f8fb4a0df107c837475980b21d6274cc03f1d31436612e8f5b1eae436286dcfa91f823d3a86cc43520f2030c2f08089075d435e205834708813c9621383411e49435604180bea1a7068404281c2a0f3097433e500b820e402a35cc42d0d710a5614a841d20f14346213843ea19f0fdc05f50cd811e3d2a865c341218d356e6ad84049f9f3f3c06150c9885e024406150c78786110a862c43f21873f0433e50c187723dba85fc2511d1542f617b840f07dd42ee1f383e504a2179c2cc867ca173172c33850b7846a1c4208ac03d022a3cd285ac53b0ce9401613185610d190f7e30083de86230c3c18884049d9b123c84e41ab88660ccc060407580ea06aa394c03d1d990dd623a8728855f0dd41579004a167024404989e0a1631414857c4bb0acd42b624f862709b542ae0e68102a09f172433940dd8072121406e468980361a227c8cf910cd11b1e02a80a0812b00fc04a46bb8c2a079207ec4b90ad502560af904e80df019436286ba8013032c363856f020203f4037844d012a0022854c4350189429e23a812b09b1403602c900ca14b1bb438146b7886a1adc7ac8fe0a147180c1d54c3d8a0a30f2850c6950ce5427e2de85a8a0cf00ec833509d8a0a3fea177c27304ea0bba84dd09b0c9219ca84dc4890c8e13d284cc30905aa3faa84bc42920e913c627882eca12b0244060466b882e0904335452f8a4e14bc23850938922123c1c050258d364092848c69b048e107c8378f8b0b7a4222847c53108360d541e9828b20fa0e047a48fdca11b0d541e98382a0cf06f4833508b88160c32844c52d0a4a11c2843c5c50baa11c2842c423084e327a841c45f08aa1772840c6cd088541fe05f84df062d41f6271907b854a0ba283cc4df017d41de1ff83fb075d41d606290738d9a10fa77cc427085227da72dcef91cb60af47855071859e0b347324f039dfa393c16d8f02a0df091c339506d9eae3ea2835c34d077a0db2834c41f2049419e24b80f2a0cb098c733c603086e1a3a3a0c40b1cce1d02831c5310625418608381e09ecb15847b244ff8a2e13fa82fc33b09fd3d9613186909ea33d4433e46818ab63d94340505d8982045a82dc40d0e11415e2688f3aa0ab04fc07b816e82e704fc0368172a03f407c3c950538a9e414612e84350cfd06be0d786c8a09f124c077462f82e618bc19a4465891e11942a0504d882619a2825c5cb03811bce379817281db124c076503f8c0a1a3a379c6d50de540ee07b816ca06f125c2498676a0530f1c1b65025848e3e2a1ddc4130e810c3617b830c87330d341dd8398a047172c3394501891e140227fc2510a9a10c427f502187da0db280fc72b06d940760448398a02704348055007850209fc35684529d6f10b475b4ff984a219f276ac4311da93ede11c85b50ccd16662cc83989f5310cc12e8ed49f47153c33f4f458342070a7a0c6b306693cf61fd83189e6b12447f84f2d8bc202240f046b7886a1ada3aac7550cd13c962a684fe9e2f0bdc1854f05897a045a773cf570cfd3b562a6867e9d6f179c33e4ea9886601b40634e9d81c2070274ac2f706693a2e2a784fe9cf314cc7c54e678f2e1bf421d44ff89fe19fa71fcf67066938b680981548e471c8c1984e118ab619fa3b1cf5f0e111c4620885af0ccd1c1e7be86668d871bdc3d146b98be619f235bc2570bd219f2317c6f50e49166638887a288f7125c076436785fe1012075c03b01d50b9604485e103bd0a5e02b82ac808b011414b805300a238b214bc0451c7e013c7184045808a011c0248e9c850b122c826415d82ba08b2057c3670b31010e0e582850e2500be057802e806b128c814402f852e) (ReplayFast.packedGroup 6 0xba2823c529208d496e29b85d30ced49660368e3ea4af108c1e0843ea4ab01b471b501f8e8616d480f52538efa17e2338c2450ce142b611f90ac8013012c0044f91881a3e42637c3cf079231ba928c4091dcd493e30583aaa49b096c3db4ee7884e3b9c21f524b87a20f0c59a52498476199a923c42708522632922cfc120a1490e25f8622a483109c2148423143948fe12790c8a47b0154804523b9d8e110291cc4c308e148de12e8fc2a46b102c2048a98829f053c2874edf8266049c76f5233848219da8fdd1fb0f45430e86184409dcf3b9c3a35231884e3fe2917c22104320702916c5d1070d48ae20f8676a4530f64178522785da09cc1468470a44b09447e14f11813e0eb277fd2251dfe0af4788522585920b5477752238816102463e5221881610245c6521f877626ea90ec40d0812249a8b7c23522dd486e05e8f711f894866244848d0381485e2068409192548567ae9186a42709447eb521187920f0c645520f87920f0c67c4a1194220f041e38a0a942328441dc8a18a41b102c20488fca41709048438676a18b109c8625209839e18ac53941a3847e068c0e181c101a23f12903c0891d6141ce2149073018148161278266a1cb08f4872520384321a4a900c25916e93b1e36680c29d6310a483980c29c7719740d08ec6825f38ec0998129025d38ee71d8121025a04ba71dceb1024e38ea661c3d107920f3c66151ff881a102c5034835846608d441a51fd881a102c64351fb8dfa11028fcc3d1079228428fbc429049e47d622086cd018947ce1e883c9192147c612c9096a3df09347d59187134547b6206840b0812334a83ac429049e41d267bc3c307a20f2467b51eb87860f4464d51e9959e08ec5c051a78b7e469a8f3c46b08b217728d8c41723614796128824f14491406837850120d1478e2478540a3c304fc0b740ed9f6a03b418b51df882e3f743394f7d9efa19a28eed00903c12f1e24b85da82bb00740d3815c94df2f1c5378a5d03ce29fa8e9c419070546f68de91d317b1476e21b86909d0307d40fe8ca29c4b38940998e808ce314e42e38670a17f144485f51d9882e0e028ebc24321e1475620c824321a901de02a8076a3a746f41028c168ee307dc3b851d1846a19a28e7c5fd06b20eaa2d3c4bf0b4d462e03d906aa2e30f4c8c54217827e08dc10b40df8472037a75bc25d22e23ada893c25f020e097421a900b224e07728cbc60b07aa193a87bd0f719c62cfc28c8d20a1ef465c28a90f6a32f465c59d50b5848a42d28e6c2450b7a19ca8e5c24504594726249853ca37f180c8df51c78c0a1a4a8e2c46308d2159a8e1c5c90e69470611c904c81eb03d4801504f882e413a8d9d1c123662ed28e0c55b0a9a2eba8dfc3d5205546de20d91b6a37b07dc8ddc1ff194546e604485e10a923ae28dbc537236b171c337513d84c244f27cdc41b0cea19cc29485371f3512d625a8470a367154469151b18b9219ba8d7cf571f45463e0838eb88423089c8c74175835216fc1ab417182ea08440b851ad8a220c5a740c12d1d0146ae2e685bf21c5437612a90dca353417478286929f8f095c76a403f807e3f1a5e3d1a9178e07d461851a983d207b45ec51a78b9a11c28d2c3fb062916ee13c8273070116de2dd84490b6d468e1288ed482ab08cc0aa50e38ac6438a8d0c241220219da8cfc1c101ca15028cec43504ba030a8cdc2410bae105c33b50a984ba42a2630d19b18c230c28cdcc6103e6328a8ccc4890bb2117c27b5141a28230c40f88a7e9c8704a472151978a3e337a8cac14b1d7d464e03c80be9f2b0f4c1aa828b1f290716247853e81d3020407481c4a31f1a0c8c750e7847e439a077c1bf230603ba8c8c4930a7d17060d085cf0b82434a82cc66120b1463e0c081dca31b0d541e9841523170a2c1c050e98cbe43a2850c2410b9642827d2c4151f4933ce1e68cf2a313172c34a906ea237107411f911aa30f08cc13351858b5601e483549039206241c013517b8ba210648bd42e5886a09747ad8f5705c940fe130903ea30706fc24b81c2a303015c052517f827e38da8bec1c1045a036409e8154a2bb10bc1de915ca2f702147b151798826145406f51018382124c880468188621a028bbd0ef045945d620e831aa2e7106c2988676a2e31e8c36a90c8a2df09441334e1184b638427b1c3d51ec545b630281dea2d713bc7ed4e418c2a411271bc5510de504be71b812f1c8145a620083f70705455625891549f9f10bc7e75167808e1c4a89dd13b14fe081c651516588c2119c2b35163897a15a28b0c4b709ed449e2f08089224d457e1ac85fd0b82440a8aec34d1f9d449612e8435224a41428adc2bb1ca145667ab86b8a2af1e3c27b915589661a4a8a1d1431c85389e3b385229c4b38940978e26a2a7382c0998d50812f10bc12e86b9012e44920dbc1b704594546721812d1d65453e75380ad1cc545360d0860503b9452e13d836aa29310b47d15147840220227b7c3bd1edd451621a8fe0a28738f40928e64a263068489086e90cbe44c28a0c20103de29ba89fc2350ccd44f630a8692a27708141008abca273172c89bc69b20dd44d604480c2a26714cc34d9024a2630684374825f0cc2434a897c6950c0a029c339512d8b9e03940e2501d8bc24072895c5110cda055406c81c0a25314c433a4e1188623842893d02f224b)) (q (ReplayFast.packedGroup 6 0x159c6a54045827208a411281db023e197c32e8045039a351c69b8d351a9e128c08e84bf0ade29e4311861b0eba34ec1d0862505a235120e6c681039a12fc31b41cd808e09d4330865f0cba034453c847108e6125c0e68c3f1af6188c1d08b609af7368c70e863121552d8625180470cbe0ff432e8401075e186c31290ab09b6364c6d08d9916c21d7a61fc0ad1b352d867c480ae839b197c32e81cd1c12372431182d3074237da0e6c65f0cba0b7416a8dcf1b8e059e1d08622808b04e4114822503b6047c0b38a79008a28e463881cd05920b546e041cd82d234fa022c0450cbe19745b08c3f1a8e34dc6a78d3b039a186c23c8625020530fe0568b618cbe19746cd8da31b2a364c53386230c360e2431282a320661d620b3c1671a6e1a060568d9082cf059c25c8d4f0c6f02b46d14167808a04e4114822503b613140b381cd1b2a367c1918d96871b02dc0598d9906f235ea0b3c49b0272047c1fe84010e261b9c38a816707120eb41c68d95015a34fa1c6c2a3056a05a41648d9b147202ac2ab816b86f236120b4c2b51a8e34d415d80ab1a7634cc1bc855682cf047c24d87130ade1d7422a81390cc2196c32e861d0c4a05ac0b48167030a063429f80ad1a8e352c6a482af88ea15d426b416b8936047c6ee816b1d86379c31b8de282d734fc16e8be31bb5059e32e861d0c4a047c24d87130ade1d7409c816902ce15cc0b580ad1a8e0b046a0416b823e111c0568d4682d334d46cd82c91d86369c31b8da082cf197430e8167056a0abc0b48b6b16e215346fd863f1c3505a632e816b18d615440b4416b8ab605a20b3cb6102ce05a60568d4a82cf197430e816b02ce05a43408c5d071a30fa5b0c65d0c3a2d845b3838d871a393c31f8df705923512727ce0b0592354271ecde71baa0af46a84c7198e235146ed82bd1b8d31c66388d3b058e3702638c2b905a634fa614c35d07b504de24c813697cb18ac7104be38c7e379a5e1c4bf0752188a562cdaf00a63762548c63f1c1529e6330865f01a209cc24c847094cf12842518dac947337746e482bd1a8d1dde1a385151f211d6623c82bb20211b8e25184da8dbb094420692728d8b153c7e1463d849e10a47ec45b780da45fa275c23b0a2e3e42257c429081a47d2241c23d1ed2448c2b542898d8a1b8a0f3c1cb1d5d046e0f3828902363c4a144c2c705b23c3a0f3ce631cc20afc72b412da2a2049c940405d80ba3c3c77a82cb1e25046e1618f1e80bb017478082b71e3d017614f82bf00b90376257877680bb3bf415c8f0e8073122c320863d00723c0431e86410072398c31e864109d2079c93d80398236079c02e848b090e123423986390c7a189406e80b7025a39b471e803906c606cc2db8482825b18f424580b71c9d037606e8e6905a63c1a06ec0b70a2e145471e8e6d1c9e0d8c06e80390db9046e0f384eb0916123427484b30c8218f4096927f05a60ae493c8e3d0c1604848a88e5700b2046a0f4c2891eee04120f3c48709d218f40f381e920d231e20f4c1e700ba13ac245848709d218e4320863d0eb22a548d88671236e2a2c51c81e915111d6631e86410c7213a4243848b09d601740f381f50eb240941008a948eb32fbc8d88671236e2f945718be303d3146477441e780ba13ac24384e7091a13a431c86410c7a1d640f48a7903ce29640f68bc283cf29e431e86410c7213a424684e7090e13ac02e875903d22a440f38a669523017431e86410c7213a424684e7090e13ac3ac81f503d129e602e863d0c8218e4274848d09ce121c275875903d21784305860514f22a440fa8a969523178431e863909d2123424384eb00ba1904273875903d2182c3028a79152207d45464a918c7a190431c84e9091a139c24384eb00ba1d640f485e1078929e65f883c517cd07a65e881e90c0a31ec3cd854d1db206cc7a341e994f22f440f48c288eb32a443ac8c2903e229e23acca790c160684638912103822c1c3ac85171e5e3c6476b838d005a3aaa548c1ef04021784533860b0c0a2a3454b83c584a210b47a8916e80bb13ac27384e900ba2a441008c7480bb18f432084e7091613ac1e28f01158a080402e4ac595022b1455a860b03de29c2562c3bf15750f161e2863d0c8213a41e5927c878b13ac2738ac505960ae4942863d0c82139c275805d03da0f1431e863909d21234941860b034207043ac8f0e958b18f43208639091a139c24384eb20d22b14941805d08e607bc1e281a1224208045208f2f0a3e3cca1e2c20114e10176540805d03e230cc3058c99078a398a942c3cf15754a0e27384eb25062f6c1008a5ea3f7109c8fd8ff8a50707ec27584e703ee2a023acc219043639c43ac81da958b13ac2738cab04022b12096c12d1c9d49e693c9281824238f293cd1511c9e1d6415c8e56a1870ffc1fa83809dd349e47a14ebb884e430a096c12d1d753b5e76b81211dd149fe768812d1cc549f6731927b857a02b47898e711d4d3cce7688f330072120c36ec6dd051149e679783631e0d49de28a8f428db743643a345b78db616da81ec409084640f48355275811e09547585273a1a243143a48f5f24e318a489f526f846a145c3aa9186a467172c919526d868215347a7926b8afe1dbc3a652698a62497a933c3d108854996131868c81db03b4931c0db005149867e08442a4bf1a6c8d8525d89ca) (ReplayFast.packedGroup 6 0x3fa40808713054605940e583890ae203fa01bc0b5023e010c01b80490592014401880afa05a1d62028c2c9009212846d580511b9e040c057844682070b2402484a10cba1d742b78fe902021c4c151816503960e242b88dcd065e35a2028cda91fee040a01bc043016a011408f80d1006e36ac02380511b5215bc3ae810305b63712081c4a30ea202be81a85730392372a028cdc10cbe19746e78365075212fc73884730c460ad40e58102806f010c022811f08f20b5408e80af006e3e243af84db0dc6299c1598dba806f047c0228043023a02bc16a80510aaa04dc6dc80371af904de16a84790cbe19740238103039602cc1e28d7f074a490a028c47900620b547f58301073a0d7408f80450086047405786610cb6034401d8073026e011c05b81030396021c07280e10a8a0b146ef80511aad0b16330840307fa0fdc13a91810b4e0e8c6ff413780e600ec330840307fa0fdc0688dad1b7609d42d380e5010d02be16a8479044a08a42f0849f03ba136c3af875d1f1215bc6d48dad1b72015c05780371b6235f41d18fa6823b0b5423c811f0cbe196c24b811d093e136c3af875d1f1215bc1ce8da906ba177c0de82d0823b125c16a84790cc2100c32f83fd07ee196c068811d04ea11c42d3849b09b61d7c7c4839d0aaa0d740de85de823b0b5423c865f0cb636b46f286e30ebe3e241ce80b706ba0b146ed4043816a011408f865f0cb6197406886250c6a18ac318811d092e17645e3835d037a45a409b804306ca0b541ce870b0ade15541d2861d0c32072c24d84bf22ce36b22aac0b31b190d96330840307fa0fdc6e78dc104ea169a09bc47908ea37546e585930391010e02280b50c4a18d43158631023a197c32d8bc7037a125c2ec82d1059201248b4862b0c6a189408f86210942189404486550cba2f946ea8d8f1a5a0e94021861c823b197c32e8dfd1c3a387c1d283650c32385c25f8de3064637c205ac11d026e155405a86350c6237f205ac0b5023a04dc2aa811f0dca18dc36f8477016e37f236fc2c90dc61d8405b81e3207235ba2aac3c506fe155231bc11d026e100c1fe83f7080202dc6ad45558932197c32d85df037a0f1605b80b31b0504de05a81371b5e0c946b342d1816635f209bc0b514f204dc25c82ac858b18ec2ec42ad836a37bc1978d6c836b0c941918d72826f02d408e82c900920a7c53c849b098e047c32e84c5026e06d470e8ec30eba15bc0808165032e15b20dac4990cbe196c1bb85d90c8a388209bc2c90092197414d875108ea11dc2b981c90ada383c0c2906705a1047605a8499008a197c32d8d37026e04741bb85d90c8a354208ec05314f2047c10f82291a9a11dc318811d0aae0d741bc8d33038606d474c8193055a353c256859b0ef10ab632d865d0bc212e41d28d4b03b6307c5ed8c21078a303208ec053056a0a6c08e413794f2047c6a282c50dbe04766a784b901ff352c1978d30816b29e424d849904e6047c330840307fa08941fb865d0452034408e8d371a7e032c2d384bb03ba353c6a5862b039e076c09b8d45055a02d40e48c6b1a920abc3ae856f0ab603fa05ac19320ce02d469942ad9a9e131c08f865d1a9a194423b859b18ce229463684d7031a1d7c5b685550ead04de10f8229026e0b84699855706ee35340e181b51d32064c5e4411d855a04746ef81c90b26379a08ec2ad023a1264139866108060ff41fb80d10b4e18dc340819703911a066da802f1bf2011c16e87508c6f087c114813705c2155c1bb81c31d32057c16842ad823e0474022863700ae0ab453c83fd0932034413983f70cc2100c2d3847509361a0422486e5816e36c2340c0b71bfd18de23a811f023a29e424d80451b5a011c2248de50c6e1d742b7871303961a0405b8dda8d0319741d28be30c3918de53c849b08ea11246f284b91bc2429c15782b505ba18c42ab8ddb06ee378a224c62b204e36a208eca7904f615cc0e4838d1b5a377c02384750aea378425c8de505360ad416e8557023a0de40598d7e871b29e424c82730cc2100c1fe83f701a2169c25d838d1c3215d4017438d94f212ec13d838d1c1a36dc23a804705360b7408e8137016636221c6c575016e37e409b82d18166361a156c3a305c20ab20b4c65d22c9014601584752131013e1848fea808b04e4022804f187e011402780510d0205a40e4862b093e013c08f8da90ade1d7415781cc82d318ac027811f0ae605a422382b505b60b546e28557015a0e320b4c75d0ade36a43404051808a013c08f816900a2074e6db858f1b79014602880470ea20b6c0568d9682d301440e4816908ea07360568d9c82d318ac24f84d70eba15bc0b48da903a636da0b4c681008e0a6a028c62b093e15cc0e481cd1b6a36446db847503a6136c3ae8fe900a205a20e9c2c902d305a46d641cd8ae60724315849f008e12b42b7875d015a367c6ce9035059205a46ca41c98cc2196c0e641698cc21974857411d9bb6371c6fd84bb14f1013e09c811f1a8e34dc69a862b023a013c0ed8d4b097634fc0e98169058a3512027c11f039215bc3ae86e50e7e013c0e7862b09461d4426b82b5089211e423b85f91a7635341c7855706ee35120edc6610cb615cc2ba8d49039b057c8c8411d823e07242b7875d0946198432f865d01a229e469d84790eb2135c69f857304ea11c42498d490aea)))) (q (q (q (ReplayFast.packedGroup 6 0x138c34e4053805a00041ae803702ae37c40268d410093014c0714001806e00b40ab8167053e013432d80011be2350402480311ab20ac46f582ed15162a542d780ae856300dc0ab8df1009a198432f865b01a212341688ded06120b1415842d1891a0146330865b00a214f2162caa30ffe2a6423885af09ca2a82158c65b15162a541b185af1bd22a4c3248df4809f00cc02740518b2237d2000c02d02ce0004181830500a20a8e24686610cb6357c29e858506463582028c305006e055c026803515160a046b18d5d1a5e18c402480ae806b0a7c176400182ce00dc54c8167006e1ffc32d8aa3009a2a2414f86610cbe034400085af15420bb42468138800300b401b81670cb62a8c208804d02ae198432a8d2b006a381c25080011c1e124c29e8d630ae61e72000c479094215ec26c875f0eba3e247f48ec900020c8418f82a3069a3f9c8354035806e1ffc330865f044a08a4068848d08e212dc25981dd1b7238740e78a68805b00b46c082b102ce013401b83f708020e1c8b4849700a200d46c242b1860a354a028c6470cba2a245508aa507a62a6c26e85e71b1900d6330865b0942354c3ce85730af614f46c3402d82ce360401a802d1b06197c32d80510bb219146c740519b020a7c02680370cc2197c10f865b045203446c581c3056203c4009847105da0c8c2588d88806b00dc10f83f70cb608a42008493092e460c6c38d8b070e0c0c54c8aa30b6a296a016c29f009a00dc10f865b045203441db9169005a125c24691831b160ba4158402d876e0a7c330865f07fa100401683ab1b1a0e2c3168803151a2adc92e8470805b0b141db9169053e198432f83fd08020b441d6802d1afa014406e8d850e2a1d8401a40518cc2197c259847100a2200431c83631b150b464018a8d08e212cc17442c5876e0e246c086610cbe19741918d89097211c430c85670ff60ace27682ee85632a5454585b514b10abe6d985e1044a08a40ee8127039e29c214dc6610cba05f48b141e3825636f20edc1271b51076634e8d5082731394238404d856a04e43c3804d03b20b0c15e8dc483b3350415b8d3a809b0ad409c8787009a34fc6e082cf1bb104e615a81390aae059e20183f7062904e602681d918e204e401b82b502ce13f43248e3c83b3076409c804d0df2076c69f8dd905b2376a0ecc139056a00dc0ec816709f9076e0ed8d41057e35120edc2c3058e37a20b3c03708060fdc0b38fb50629076609c804d006e0fdc20081d9007e3ad463841d9843e08a42e881c282cf100c1fb8535063104e609c804d1a8e37741618dea827301347fa8d4105923762026c1670272010c15a804d1b9207263c3816b806e100c1fb80950631013609c82b505b60b7402681c902d604ac0ec8f971b5507660688499023a36ba0e4c0730c560ff413a80d107ee198420184990b4e37ca039c6250cbe19746e3862b00e6373a0b5cdc514f212ec6f78a79093600dc0e482af02d507263c38301006e3ed40a9875f0eca072428185750a45072601b816b812a37b2026c13904ea0ad4330840307fa0fdc0688473099a132c08e85a71b5e371401b8225045200fc2ab804d0ba20ddc0ee8dff039e29ca0b3c13900860ad401b8d471a763ed401f87870aae059c266847508ee13242658d491a9a14d42e88ac282cf04e469d8a790976352c1fe827501a20fdc33084030932169c6a782b50aae0d743c38301006e00fc0d68fb502a6010c6a3816b089e11446a082d70af235141bb8d4d0c4e16e43ba87670a46059a0b5c0d1027234ec24c811d1a6e29e425d8d4b07fa09d41fb86610806169c6a780431a8e350406582b50aae0d7453c849b006e00fc0d682d71a8a0ddc6a686270b3616e43b986ab0a06059e04a8d48827304e416682d51a8104e602181391a8d010e068848d008504e61678dea826f197c32e84bf02cd04d60188ec8823b198432f82752471040e3b285ad0a4100de09a803682030e9408040539f02014a080c65f0cba13040ec8622816b197c32e80b481c7128476140b589821862039c4bf07421862029c47905aa0e72026c4771be101167c086e2806f08941148045006e013409c8db3016a040c0ee81011bba01cc029840307ee057c07180ff86321e1a071c2e101fd01ce13a81031c12073c33084030cbe0fdc32e80d11b92014c0c980e302be06142388e030636357425d830916c63814626854f188d014e029807320ce19441d191808203047c01b81391b66013405a81031c1236a437381e3008e0a7c08e8dc90062040208ec139006e013405a8103053e197453c84c5023a04dc0c2856c826f196c32e80b31b0a419c351864c823b064c2c7864d20ce014a081c0b7152237da028c65f0cba186430d838903960142080cddd023e017c15a8a39058e02cc2ab816b1bed03fe05b8df6816b00dc09c86211c15014e0598d8480a31e2406e404d806e04e46a340438cc2197c13a84b4806f011405a80371a6e34ec021804d1a61010e0218d3f0946047c32f865d00a21d742b784ad0e26353c0e58bc280a3010c69f805708f2128c08f80351a8a0e8c0288d4f0c560a6c26b82b503b60ac46a540518cbe197425f8e710c320ad431284da808711e4251811f00a60aec14d8d4f008600d43c58ec31a8a076c6a68d51074a3b146a5404388f20aec029829b1a9e128c32e875d0ade) (ReplayFast.packedGroup 6 0x8a425884bd0972380c9148db503ba00bc0999208805b00b40008a790062010c2588d3f0646352a018c00102d603240e4802d00620134178865b0cba0f640ec4031800205ac0648037039200b401f849904e6198420183fd07ee034408e85a705c234dc6a28d2f1a8e3ec4183863502522a82016c001006e3ed40ca802d000229e40e480310aee011417884bb006901162588044806300b400080370392011c53c849904e6034402980430962139401840538cc2100c1fe83f705e204742d382af1c11011e02381c90001011e1fe800104e6034424c83f70cc2100c263802d05e2169c2bd8511006e00fc32d865d063203247d8869d22a6014a016c00114f200dc32d865d005a0b9c1708047097a01340b580c924521a7402c805303c6382a02cc57b1c15014e54f83071ac9013e0b580c8809b000401b81951f69011e000802d05c20b9c288865b0cba05ac064922900621a842cb40358af615dc70240318cba196c34e8e1b0646379a016c5110002100c1fb80fe8003013401b80d1006a013c0008043005a00c42618f8700b204740e584970eb63e5c7c982f307120e8402380531b9a0ca46b44053826a1c2c7c4877b0ebe014c70b83291ae9014e02983291c32127c38b40539ae635dc313837480630004021803501a200c402382750cc2197c32e84bb08e21e6c2c78e0a808f35c41948e04806300b40278035009a15ec0188dab094604ac02390a70eba15bc38981e7039600040218167009a00dc32e8a89154a0bcc1db813700e6373c55085f307ae2a6a018c04f02660134027802d006a15ec09a8f890ebe429c1818167006e2a7c3c5849d03a500b601a802d01c6372c1828d5e805b059c018802d1b9500c6000804302ce00c40168e028063013c0188001008600d402982f302ce00dc32e81b10e163e242b7875f015e2a940718479015e0004027804d016a36d425180470dc61c4c0e585e9026e00ba05ac0af0002013c02680d1023a125c707908b005e04040e640af8266013a029c0010086013c0b3804d006e2a240168e0302563e5c6da400182ce0004029802d1bbd014e0008dc100a6377401a804f05da059c0268037060604cc5444053809e00046e08031006a059c02680370cc2197c068848d00a6377c23f83031fd61c3c3b380b502a6032c6f084b1015e11c42b988e30f1e379c32482ea819715dc1d940b58002370401a80531bbe0c0c0278031009a11fc7f5870b0ade123401b86610cbe03447ed801308e212cc25b8de503b636b2027c001009e010c69f40af8cc2197c25884711212162c6f340538002010c0b380af0b22379a027c001009e34fa028c3291ad5013e0b3804f005a3522027c04f04ea00d402680370cc2197c0688d471a9634ec25d8471092e35343188d2f0af611d43c08f890ebe13542518d3700b21d6a027c035065234c2022c0b71bf500d60b38035005a37b201acdc5000237640218deb08f2013401a8df10c6202d40008dd9008637ac01a8df10c62371423c804d0cc2197425d805100a615cc2b4817d1ab236bc022804e80a700046ec80431bd6014401a8df10c62371423c804d00a6111a05acdef06ea014e3af8f8900a500d60008dd9008637ac13a8dc50cc2100c32f83fd07ee034424b811d0b4e11c424d84bb1bde15d46f98daf08f204a42248d408003000405a80351bd601460998d40806b02d40b3848d00a2123405a803502ce0a7c02686610cbe03446f681391bde129c281816908e212cc25b8df31b5e2b146ac80cb08fe09b432e8309009e1c2c7f486ab01ba41042cd85e50bda37a46f8864719dd05a605a8ded027237bc281803508fe059c02680370cba004c7ed81531ab20c2402789130e1e15347134139816a04e42c58df482731984258865d0acd02d6330865d036a02d4258858d0acd02d601a80b506060c140b3802d1abd02d605a83251ae102d609c8167053e013405a81b502720a6c0b380af000215ec6da812b1a9104e60da858f064a35e2071c167005902d61768cb6815f198432d91c8805b198432d802c806b37141928d68800300040b386610cb600d46e5802d892600b201ac0011b8a059c0268037006a079c5444035806a0004026803701a212340578dc50cc2197c3fd84710962038a057c48d0002371401b86610cbe034409c80af016a15dc6e684b102d211c2057c0d1006e00042468dc502ce02bc0f3c3071aa904e66e28dd50b16038e1918dcc816b02d44068139158502d627684e3102211c2057c6250cc2197c32d865d0ffe11c40578dd480a7013c6ac40498bb219146fa4001800201e410f90ce805b057c2a2400182ce013401b83f70cba1004016815700020d741c08053009200cc1828a890ffe2a9414183d907a61c2c7c48aa115362a742b7875f0bce038c0f380b509420d043ce41e78cc2197c32d80d1091a11c425984e30a7a00ba071c04d0546038c05ac65d1c1202d430e81e71b6501260298037005a055c20083f700020e040b38048854712842bd878a809300dc0ab8d6305460d740268d2f00923572151c2a301c7123402680370cc2197c32d865d01a20c0c54487ff154a0f641e9847115422a6c25984e30bce1a747104053806e00b40ab840107ee00041c08167009a03440298deb091a0b446f680e306123562071c6610cbe196c32e8a890ffe0f642388df5015f)) (q (ReplayFast.packedGroup 6 0x111e1e180911d610ea621082d30752111c480923f0d9e0df47af84492272413c43988fd00f610248354449871a44fc487444788420fc420583390882102c01280130e8e1d247ad8f5f227e0eb489c904f02d10eb691f893c87531f243e9840b06720f0c21e87491ebe0ea489f87ea87530f0c89c904f0f760eb43e7438781e2009400d83870d2e0b4421b80a10752100610287e48753091c837841f20d214cc89480bf00b23ee475383a9012220a21d4c04304ea09cc119854708160bac471438785a60e1c1d4890a87c31e5c1e2c6fd01290ea610280f0870f0e341c34309856a0c221c3c0f107520f1419c842501e211043a38f5b070e1fac748818f10c90e1e212833908821d247af827304f208d485b913f0e1216ac31e87cf0f7602141c343c5867225a43f283b3846a18f21d4c4190672109407884410e921d4c7af86b5040a19744b4892307761d0c419888d058a229c3748fab10b90e960c687fe86ef0ce422042bf810a0afa078c0f10f890a86359874d087903c60f382a111b607f407883770cba0edc186c1fd084a10ec3a38f5b05a622d43a0881b24ea3a4444c86e9108d0a860fe80f10d2e19ac0f383b707660fc421b90a107b907f6206840b11b6076c45a40f190d60ddc15088d301e2010c45880b503fa1fe2078c377074a0a841d4886b08b2004c1db83b307e210dc1f080b50ff203c401480db061a206a1d9c42506ee3d94423838b1d210a8608e82a1060a22f445c886b004a006c00980a1010e01ec0488e8e874b0ea41bb83a4823b09d41398043023a22c21d6c07b20790a8613a802500360f641ea88b1014222f415080911d3d0e9646d886b084a09d478783a508763c7c3a48f5f0e121d0c46988b907aa0f6445e82a111610ea6435842506ee1a6434b88d311b616c420682390cce1e5c37e843b074b0edc0f343a38ec61d221d0c12300510e762989068871b1034205890e87171b3421e4379883a3dc21bbc2d306c90dd61e8927486cb0ce445a43638d9a499a190c5331f6d0c6e2988fb6861b091473c41db8836076a059c8c50166451a184c3e3008502ce0cb80b2860b09d4012801b04f21a6471c84370c06027c1da42ef827e01b437942d384ee09cc20e8314816702cc1698951046a2312169c8c505a2196c059820f128e119c2308459004a006c009846b004208c4119888121f20b5c873890312361f641778955061224bc18287a30daa3a448a282d2861302cc1048947012e432445086d50dd21e8c8a4885285df10dc177892e86070cec18640b3918a0c240598365110246244aa8f55128d05a604380be816723140fb89510612251c13b8273110202cc8268907083a0c6c8738511220a246a059c88112a223143cc86b5058a228405990ad123502ce44087990d6a23144a882c5114206843c9872b0f1a3d5c4a380b30606006c16c90090cba11bc00d8021086e486a059c951082208fc059846708b243c40e1853d02d216ac74b906b0d461914064892e860b10dc181d1a312a9038e13a8025003609e41eb80e31e210bbe21980bb069a42f491f42bf84e609e420c922c816701e4190891b00f6220411f90f101660c0c40482ef083e0644483846708b209cc15f85451c4639341828e5c85df01e419082ef12350c8603c831f064201e413c827308320e1c18f836307c21744440836583ee23121b1c079063e0f5405588ed00f209e41398419070e0c7c059845904ea09dc23590e70bb6196c8188e311c5e0adc719432187b20c2218fc27304f2474a184c94b040a2312183c247017d0c0e08f914711890bbe03d8881047e02fa16ec41b21410b660d0826122d90b5e13b82730a763e12169c8530dd22282168c65b083e3dc2165cefd061239ca162c23521f50afe4a8851f105d0af619c87408573109c90942b184b63b9a157c25121890a8e04485e107610a6e3a48f5f0e850a0e070810702a108a6130914c844b02247a5421f9f8210ea0f3c04303c701cc45841db84ee09cc83141d980da3a320e9ce1110c9073646681f5111107260e489090a3e20c20e4c5150a2e20820dac61f06d506c604780930fa505ae77f82c705ba0b4c7784167886e101209bc5c902cd010e021813682d3119c230845908d6250c483851512a1059e139827923b104e6493827d121d032621b80c8826f09d413981371c92394c15b8e58826f09d4139813705860b3c777413784ea09cc77b82bd1e1104d621482552475047627682e881c709d413c924e8087010c13a827301c5040616a915a81ff0b6c72240e381c6391415f8e4681c70b2c15c8e5080870b4c02140dd879e110a065c7490885032613a8279214502d613a827309e102be38e830a812b109421f407384e609d4175405987a20f0c49b405387920f44491404d87a20132027c33906822422026c339121501261e488e6808f09dc1398314808b0f0c474404384ea09cc16c82c71dd900de22a845d0a8100d639480be806308ec28b840d0cd100b63ea806d109d000601680011bd202dc6a04001805a00040188df0800300b400084990cbe196c1bb80488063000401b803f043e08a42d581c306f2013a016c031005a000424c8273006e198420183fd07ee03440e480951bbe3524021811d0b4e0b84701838d0d0100c6016800114f200dc14f81c902d60254064803106463832018cd49044a) (ReplayFast.packedGroup 6 0x3cc2165c043084a09e447c84b7070e110436d87c68583192435041e384b601ce2ad8ee680a33dc4023805080270b2c009846708b211ac059802100a601cc35385d903c6233446988db05a616bc29e92771169078e01082c105a6078a160c40912be1f7c4ac90b708521aba0f1c46708b214f4010840903c61f943f587c90b5e49da0f1c24f24ea11cc75888ab012238e449e40738166004c010830905a210dc1ee81e3002602cc01082d1058210dc2108309070e02cc009802105a210dc1ee80728597004c45c80b30f9e0084127805309ea3ac42398091124e245c21b82d080930c9478d40138166004c45c88e108120f24213843f0e8e3d5c26d84928027148c32d80b3004a004c2468247083e13d4024892b0fe20f2483a9275087e22b43a986b5039220f40368869017e1ba4043404984a2148c16880b3091a01243a387531eb63d5c35a8e110872130c28184dd05960b5c8c391a310610b2e123841f059602cc25b8187230e0e4c40f44dd883e119c22c82d307ae1a9426e81870a81012686883b700e60122291c0b30a46159a2b4c96f125642dc4b94567a43a238446690db0f89148e059921d091a148c4b2895f123e094411a854587923f5a291c48d243a148c2a287f10f9e09442aac3c90a9a3b9a2a2c24f046a1ddc7eb83c905a623f2291d21d12e6436c3f544c3891a216442683c909863dfa290c3c90a8d140e12882751ff217841d880891e963b543ef413789ea04dc169838c89eb0b4c90644f192563844426404d888210fc026804e826f0f6409b44dd9f1619bc12091e68583013c16b82c089b723342a688e089b3136446981f71119136610281ff10d5135e2688f3889873d5c434854d0985135612e90c907864202266c4271f45132e12d86c48993023c09a4049876e010c02444c584ba4322253c7e5012224da23bc40d2491048e8a1812302623b9223ac81f11c60eec47a42cb88c2116484d84f4858309dc139831508ee0c5a156c6af0cd103fe16080fe80a30ab402382751bc201446ec41fd88220d3403d901e808f011c059411d876e010c1598048808f11d416582d30a92011c1c684c0808f011c25381fd098a0edc1e8811d11a5131623a82cb084e152421d87471eae124a253c04708ea0b2c16980a50a92129c9069224894f109c128867f0f461bf422183b707a204dc25344c3a0a2493433f44c1a44a48dc3e2447585a611d425bc339067a238a23ac2cb084e0b4c02380a50a9209d4139804d096a414412e87a31dce1b54205840908ea031447e8439064a0f4c174858b1e2512d619c87c8809b0edc159804c89670f5c1594169883e17240b444ad885209d413982e907ae0e2c4a042cb808e163c02380a505a6244c19c8047014a0b4c48982730b120b2a253c90b11a625bc20592248943095c7e1447f9efa4142023c2d30166013c02341c9849e461a023c47f008e128413b827322ea41a40e48f2688ff11fc8b24047894211dc2338459008e150223bc46708b211dc2a041c98392257c41c8519121d128e214843c8943119c23081870ad5127e9358442893b097477342bb84ea09cc77e8f0f05763c8a24cd0711e05124e77390510925125e1209022892709443e2447588ea196c1c6448d884e10a43f8447f8166008434382d10d4d0b2e1658f2688f30d049334477883614fa224c4190b75073611a904c8363226c16288f4819308d47eb402180360094064809f0932008405284770d2a06c445181eb111106c61a0801b004a027c0d88ea481930084052846708c2009400d82610c0a0324733868d014215ac8308379039a1fe440183ad101907360e681fb10d621ec1d6c48d247d0de63dd81f70f890a0e1d6828281930084052869501920de41d6c44912be0eb446d4449889208d411c886a88931094169804f08f21ddc22488b486f3109434a8021014a0a0e13b82730fbe1fac3dd849704723e443bb851122ea1f22064c6950042029432e843701920f541eb83b70c920de41c68425009e10fc3a48f5f072621bc47a874311cd008611f80a5004a006c23f869509261974233846108b2009400d80130042098430282d91f5e068405080c90c8a07047e882831c75124e04f849908ed11fe012801b0926098404f847f093309d413c84370c060ed20d8c1b1113a02443df4493804a006c73380a105b211fe052918908ef109423f849709263d7423b449786821f7a249c341119a228c162895e88ff109423c847f11b61fac1d6c93d075a123636690ca88ff103422087470ea63d6c35a84770f7e0b143e244779fc211dc127889888f31f7c466893312be10341c544779fc2432444e4475880e3dc21d9c40d076511ce206846f846a151a227c74310d50e4e13a82730726396c15d82c98592391a1d4c69521690e4e13a82731dda0404785438791d2239c3e3840907150c1647188e905ee0e4c7bd40f18e3a1d32052c2d3070e0c140528243048e0ea421287c90fa61fac3d8833907861d02052c2d3070e1a6432e8025003603c481f8f7105a202942038419075210943e487d30fd61efc3e782f70cae0d341e181b11b4a3dea1d4c429089d03c621082d3070e1a640788273075216ac837838d089e1f243e987eb06720f0c11a843d0e923d7c1658668889f0e340788449067203c41c583b312790e2e1e1838b247d1126127838d1202))) (q (q (ReplayFast.packedGroup 6 0x34404281c6898308c41198814897310947eb44b787920d9225ac8dd008a2112183c6ff230d05a620f8306804700440118168896719fc2bb8440895b093c12887ec894f10dc8df44938cb6091c7bc43fb8dfe0f943c843f58d4a3e2a10ec52507ea1a441f883fb1f16087428743f58432088c7c583f50a1d12361598fba88eb18441d2447186763a52235c5610d25119e0838fae88c30d047c8445f81c60de425882e888b3195c20886a88843053482343df98660f7c62890e703ee2f221efc9df1866317c1e483df18d2102423743df9866317c21283c906ca1d4c35a89df049e07dc5e484211866172c1ef8c470e6a461c57f444f8a3e1002224c3c3087d10e621183648857184430680e2884308146334401846a1d5413343fd848e107c86a4161a0d6058486443f78c3e0db21efcc5f0816109419c84410e8e3d6c1ef823315fe061c5b58e9113bd0f7e20583390c7a277a078c0f106150e9621b868a872b107c834906f070e478a1c9d2591d210e36048915c82c31cac368415b82b60584116438b8ce60fc43478f79055901be030806f207109e622e81a108be115413c4387848a47343388f8b0a56038a08ec4b91f16141408e43798a0a12ec0714365881210fa1b0c34d08460e5a0d1c4291d8e10f2009c01303450c7e00990e4861f004c905430d8026477a184c0131f890c1600991a685af004c7cd42d380261702168c01321c50b0600991aa857f004c76742bb802644c2159c01321c10ab600983de8547004c84e428380263b3213cc01321a509de009860884eb004c848427380264222134c013211d079e009852e83b7004c843407f802601fa0e9c013085506c600990008273004c7fd413780263f7208ec0131f91038e0098470804f004c01340bd886e180c34540b5881a109c15640b38822407a052cf571c210166123841f09be0c3c33b40298ed200a2029c05303fe07dc541405394ae0814530404da4220132007c00f2035013e19e8341196d013664683bd192d011e1278eb0808b38447ac8e90808742d43228734804b1a6c894402184a2109c029401b867a110c3a986b5230d004e02180b30042004c20c865d1ee210dc02c80a505a6013c22187491ebe1d1c7ad802500360284210846708b209d402287c5117a233445a8e9101764324048840b05ee211c1048215209a1aa446d81870a82206c83485190d0a00bc1c88ea0808b010c05980210802010c05980210026106432e8f71086e016405282d3009e110c3a38f5b1e9608142534043808a004c02180b307aa0edc1e9804d08861d1c7ab8f5b008e118422c80b50f8a22c47488fa9108e23340c684fb072502d60228013008602cc1ea83d3008e10041db804d08861d1c7ab8f5b1e9642a4828801304ea136405580ad010a0cbc715404d85a612da023c013008a010c1ea88e1040a25ba021c013063e021402188e103ee224a021c04701661094022804305a622d41b2840b0982136c2ad818f108d010e009831f010a02cc021827500a21d1c02681f710dd0136169804d081604dc43981f9121501467ad8f571e960a8c7fc404780260c7c0428378808b004c02287c50fa6009400d80a1087210641688f7100a20afc0fb87ba808b02ec02388bd0866093c02283b7016610e4168893d00a710340644047816602ec2178045076e10e416882d3071a10fc3a38f5b247e011a028c46104ea11ac35086191bce369c1ca8e20808b009400d80a10026116423580b30872106418f844905a23dc404285db05060b4c1c682b30caa02cc0218275008a376c1828d98808f23843e284c51179004e13b827300a20fc418a801300a20ff40598053017a038c212921d014a10fc3a986b50e923d7c3a38f5704ea09cc21c82d7016a13048b787eb03a641d4023832f0d423bb40c384b3027211d2071c0b3084a487421f87491ebe0b4c16040bd8166004c0298425014a09d4134827303b6483405e87a71172238445a83650cb20bdc22187471eb613043e285530ab202ec12e90a91d62023404580690df60cbc0714047808e09d4787832f1e5102f600980b303b610949068053087e1d1c7ab80a5017a244c708884b04020e9205ec0b3002602f4029c11d00a502f6059801303b6483419c842508821d1c7ab80a5017a13c4100818d100102f6059801303b6483402884250672110405a92250e8e3d5c7fc8659014a10e41c480bc81c70d3c8038eec817b1294212833908821d1c7ad82f704ea09a4139820503ee07bc05e80bb20ea3d2c046808b0df601a4197834f1e1e3bb42fc869b05021e0c3d486ac817b1eec89c87e4816b1d1c7ad8013016602943f88e91031e21a2028c051080e0fdc05984250026029413a827905a20b4c0f383b7087e1d1c3a487531eb63d5c7af86b505820b5c05a83e307b602f41da80891e961fc41848e11031a1eda05ec60b0c7e190415d81b0816b004c059805107ee0b4416981e7076e02942128407087e1d247af82c1017a02d407142c191721f1446d8365061a113a071c0b3084a0edc21f87491ebe1d1c7ab804705ae0c2407184931e5215a416084ac861308043d640e38166109413a8273017641d4197832d1d263c3c6eb8eed1ef61a841b080e30716245a16bc4b50672093c83a891305970ca477341e781660294203804704ea079c16582b30d42014c78f8f130646) (ReplayFast.packedGroup 6 0x4de00881e681c700440ed407f802201fa06bc01103a50356008874481a7004409b40d18022038a013c011004d008e1318261022d007e2ad82ee80330f447eb40118022065c00c8805084a1fdc0c787f5049a06543f982330f5601b48874019802219042ca80d08023008c00888c90926006442b825f00250066011801109261f6c464804512c20984009c1ef07bd004601180d5101623240088019003e035c23680d30c86004c0fa888481a7008c06a880b01a3034c068812e81af008c06a864110150356011818b10ae256c46487db005b442c7d54023805a1f0401680230cba118c22d80d301aa034406b818b030e098c3fb8819030615240bf8f79045e071c27b812e838f1a5446b8125118105fe01680d7031619043fb41258a2e049206bc02d08d2118c2b5852f108900b6016802302fe093c06b894d0a7a08d442782671eba071a06bc17f0852093c1a083b301ae3d6c37f826703de08bc31a88a881af093c06980d71d223f8491f80c310c222a449c808904c61aea0bfc7e70faa08d420684d7098100b6011846908c600b42b58263092500b6011817f005907661a0855100da0cd48fb417f81a603541318182805b008c016863f02fe10941a081d90f5e064410087aa83b308cc8c38fd90e0a102437e87cb24ce091c2c287e082ff008c0bf82470c6a07bc40b85b7108105fe011802d0742124c130817f0682076442085591092102c09a41d98aa20762016c46908c6035406b87d50a7a15ac427802d0aa216dc74684b5105514f60c582011009135e127863f0fce061c212834109d61eba260c50304cd11b6231845b09ee1a9c32a41c79d221f52092c341081a1db2011c02308da049412891a31eaa1e8c119823504621bf426b8f251e9e1444204856f104620d426085c9038d135e4a6857110f912b61198f54804711b4092854d095a1e843b788c1068215fc288856f1032145c46b8247083e008c2d344ad9f521f02236c8dd095a1fb423688671d2249547ad820b0b4911b60c58201102504962368125040a25aa092c54d024912d60bf8574824b4714236825123461e9435a81250d4a461c7e5882a824b11b48e2846308b6064427b84b5074214f41d0819101a603447758ed91e7604943fe833b1e5112d6231845b09ee034c068869f1dd63b6479d8125040a203a236d1c508c6116c46e88cf0a9a11b434f84b503221fdc27b9056896b235c234845b103214fc310446d848e196c7bc87c111ba153446791c508c6116c2368045096a211430d8895031617a43fb84f709ad126678184991e460b54730456f81aa034430e453d8a7a0354068856e8a7b11a422d853d0a82196c0bf862a8cab034c06881228c830344069812c8c7f093412787b28c73104c200412b84760eec28f8e2c8247048c8a18eb302563b4a31bc5170ed918d632e82611ef118ae1218f788c333d5c7ad84350c32030a313c23d1c75188e12884008c43145c79f461d8486058a30ccf2d205d182618285de8bcb29fc4bd813514c9177e20c807f1ec5176e20d86768bb33c1482e868a8b833b843368ee283af075c0ea822c8b77174432744178bfe06a40ef4357882e172434d925f0a5a1494339864b043613841ab80e28b63104c17b83ee8b5b172489b45a7848e48aa1fdc24f230e0fec9374593886e180c34a82630d1d037606e840b246a439c0fb8a5a81bb15e42048407049e03741238593147616b433991731556461c37f87051eae1bf42d345ad849e102406e85790b2628ec21485ad0a2214c43368aab230e1bfc7ad8fe1219229ac5538e391e4a2ac22d3c5790812468c2d345ad8af2102406e8247080e3e2c2c98a3b049e461c37f87051eb63d5c37e8e911496063c5558fa90b4f0d0455892670d2a2ab22c9c24721e214ec39a815702c606540c3813d15564954525458f8a761cd41bf831686c314c418b421184c20842166c3b906c1056e000815a809f0ce40274101859a04022b8c2410ae10e8612283a0843b1a5c10e446b84c611aa169c41b24b508ae111822a857f097c169422b84560afa142c3410885037606e90e700a503762bc82470b921cd406e86ff03ee072451a808521e103762bc85c90e6a091c2c2824f080e3d6c1428a45039243243828ab90dfa163c54b833d01b90a161f2824f1eb6030c0448f570af217249348407205e17842c9835507aa0e041d882850ca1164e1278f5b1eae15e49348fa921922ad22c8c4371f7e1084215458f86aa45c22c5c1a90b51161634a904e8af71a5c8944579881a102455790e7150a07dc5314335849a0f941f483350c5e1c9410590de8aef44243a345758cb6472a2b8c0d701a2412a25ac26104be12d21d0c0d501a20e822b7c24502c5159e33a86770c861a92011d233004515663d9808f10810e8629d816282ff086406a80d102c6061c0c8846908c605fc06980d10ab2159c3d987ab0fb61f542a883411dba0e8472f4569881a10022b3c5110492159c3fa8857109e3c94433826103da21022b3c2490432035c0688e9100da3d6c37f82671f56082c1188e37110a256c33681c08ab3211446487c10a5f2304036855106823a12295c40d088d148e20683c5858a0f1438245038e0a1bf47a744fb8e6e495a27ac4291fc113c6206913e89bb0f1c1b241c7847e071a26dc42907a21366206843e8987102493a41c781ae)) (q (ReplayFast.packedGroup 6 0xb8610287c285432524057c205118500d60548035015e0a8446c88c3081a195c065c27104de032c3e142a1854224ec18882e112b90c4621b894f04da09bc34c8f65017a218c2d285490fd2109403683371ece0312170c7e9049e253c1a0844306661d1c4318f8d050e152417042a1854224b43eb84370622251434c8f65017a21442a4819505de20b2188c7d70622022404784a7113e246416c84fa86230fec416802d030e2142150c4b5081a1f44150826103de1ef2150c4250c0610dc73386930d3215243ee834105410b86136826f084a0cc2057c0a9006a02bc4b841cf84e209bc065c0bb08523dea057c953096a1fba01ac03501961a540578911127e1fbc12381cf125245ec141c1f71121073e4a9842904d609c420483650e920df41b5807921e1032e01a8247083e125c82780cb12a624444488929081242d441d823711be254c2a387ee819741bc2d58247209e00d413582710196073c496891511fe1f442048369216a1cbc2998826839f41bc8348247209e107c24b865b039e10dc14e831102d20d6c7d640cb848e413c45b82830c66091c82788b720de16ac135827106d21c9c7c680cb017a152446184250ae1032e83785ab04e209ac123904f116e0da41be8749125a0d040654283806a0a0c498839d11fd0a0e123904f20de41a40e7829d0af6232a065c4a30fa102be34a88de806b18d4123826b04de00d434a895312c6102c1a380cb12523f4c28880af0615032e205826b04e209bc057830b0a22169c2d583690c3e110a057c71b019500d631a8301048e107c834906f209e14442d58035099e02bc0e787d1125a10a417040af8602133c135827104de254c494896306d20d1c057872c839f16f4247862508a209ac002844d04da180c73380bd04c60c3c1418c3d1de63b6c77885f50f0a1b840e781290e2518d6180826b04e209bc7db85ad226e074c34d8511099e16ac31a83690e5a1c741858339125a177c4a94635922a24a42efc55f017915c6136826f06820cc225ac4290969156638f844289f712cc43f44cf899e24642078904899f102420588fa896b02ec13782710cae1034354874909b112ce20885de854309b413782a10661124e138826f01763dea218c3410861124620684fb0e110b86135827104de374c6e88f7a815302a417080910f9a1f0c873847983ee1ee2216c37b06fe0c5c3368f0085c302a4170842d0f860b84136827108460e5c358874b087e1034054842d08f21f343f482470b0a156223cc2e1084609b413883970d621d2c21f840d081602a439c86b508f224a447d89252176094449081f710ea172c39a9187104911e6170842304da09c41cb86b10e9610fc20680a9085a1fa4170842304da09c41cb86b10e96110c054842d06821f742d68558885b09b41388423072e1ac43a587390dae02ec2b880c3042a133c205840d116e12d446c88b3048e16142bd88d108f2232a170c7d70ae2230a14ec169007a1ca414e84910b4d02a605484930fad02a6259842d04d6102431a82e1015234e2170c4b30c6a1024216835d07120b841ed80a91a850b862598635081210b413682e1015310fc135827104da1d1c3a4873106fa0e5c054836a85c334f41708d428c6b1024216865904e209bc7bd44b3892618d43f487ef082209c413687d70846177c21c87b90e8e1d24398837d072e12cc04480930fc60b643de46358fae108c2048247083e09ac13883650e920df48c9836a892709c413780bb0ae210bc04884930e721ac436b80c3042a1cec319c409118518b62d5836e8c570df41b744b384d609c425942df886609b413782df0e323d6c7c68fe10662225c2a4854d227a237a310d0510c3b0ca4854453f85f20342267c27104da14fa16fc26b04da133c19f82de8c13175c39a44d791de3d5447b438f87de0e3c8174431886209b413784d683a308d413782710cb202ec37b87970cce09443d1867d0d521b3c228844b219207dc93881d1208616e22efc26b04e21d0c2da8ff28b4b093412787b48b2b10d437d4591847e3d122b8c42f09263f3491f433380da0cca2b7c26b04da0a2c8c682f91dde0a940694559840a07dc873888a8a7f0fb43998396862716ac334851106250cce136826f08660ccc062453d8a22169a299c6b5039114be21a826d04de14ba26bc4d7234514be19d8fa909af153439143ef817609c413783ef0dae030a260c91d010a221a25ad19d0186093c46f41d1849e1144226879f0d9e40bc0e880c2896716bc2088368892709c41368091072d0dbe1b783e706e5123612085cb225d11b673281271dc911a6299869720d10fb613782710d510bce27682f281670f243a180b30f2e0fb437e84b688c707ac0f78bdc88bf091c20f853122e60d8479e831920fe0ffc83b82e10769116e11a86dd081a18b43198707246110ae38286fd0dfe3d5c1288427081a12cc2b443a19f06169a1cac5150c7100460088608870f00442ef435780220d5a1bcc0110b210cd6008848c861f00441bc430d802210aa184c01108bd0476008811c860b00441c342d780220e5213cc01104f10b46008830e8583004491342bf80220c3215dc01106110ace0088304855b004416b427780220afa13ac01105a109ce00882c084d3004415d422f80220aca0f3c0110559076e008827683a7004413a41c7802209ca0bfc01104d1) (ReplayFast.packedGroup 6 0xd41e583bd11d624b487880a9092e0ab42728607054a0ba47ba83b08153001c34a80af12a500d600387d70176017c48c826b04e209b413784cf053a032c496842f006a254c34a906f20d202a42de85c71eb61bec6df830f202a437444f4035800e017c00180cb125a1f5c21784cf0cb200d2065c007120a1f5c065869b0d2a251429789528197017c2678007120a1f5c48c906901523e3406589531cce073c05e82630bbe15244288433128a01b423840cb817609c413786590b2902a683785ab04d609c4393837100f205a202fc00700be1f5a04cc243017d017e0038099129e09c405d84330cae017c48285b10dae3f8444f90ad0665017e003805f21e208fc199405f800e017a04cc00702d2017e0428332800f02a40038003019602a4001809900be02a4001811d079e0f241e188e5122a06d4218891c836b09ac136831b0d36074c14e82a51de904761e488b680bf02a4001805f079224a202fc003000e02a4065805f023a0f241e18914823b04740da82a50132073e1238695017a0ab40e9850505ad06d608e83b7039e026434a80bd1cce14140da41cf886e1a5c292852d20de0c341d284bb061e3e742d182e2836b098c25d856a823b41a434a809880bf091c1db81b500be1a5483781cf053a047414a41cf84d609b477a41b5836a073c002c00502d1073e135826d01321a5477a41b5886e0edc0da829d01321a548e7906f20d202f42e38505061106d612383b701321a5408ec2ad09ca0bc2078c6830239032e1e489248153001c00180a9036a032c12385850b5a17247e989630a220f3c1e188f7127e4634488842501e106d60548007000606d406540f184d609bc205834701e2435a0dac3c3079e0edc0e785ad050645ec0da84310f85073e2e485ad039d0a0e49884311175073e20c90e70cf2073c39a81d1103a22bc436823709ad074614590c30629073e0da852f086222ca0dac88703ee232a065c0cb078624ea065d17b111e07dc46c40a980060f44873888b03ee234204cc3c907a22482003c007000602a41e483d107861f8c3e687d122f60262055cfd5058902a62068657017610a41f686cf015202c47a540a98852195c20680bb07da1c84367842911be0f441e18fe111a222ec44b84371c7244f434c85490ae2232a02fc05f126a0f1c48a405f87820ee4490403584e209bc05d86c30069001e00183c3000d00d612e838e800f001c213840d0cae09c413787d10176097437d86a90e8e1e7c36780350881001e00183b707920f44213840d0cae09c4137800708821d1c3a486fb1ebe083405d86670b56017c20c8355070a021404cc7b903ee1f0a02fc40d04de09c432b842708821d1c37d80bb0f99001e0038427081a195c138826f0f8602ec12e86a90f3e1b3c01ac61d0cfd001e213840d03a21f8c3e6917b08f1000e05480350156000c0038659081a073c3e1840d04e209ac213843f0e920df41b485ab0ea61ad432c81b500f212cc0e782c50f7216443de40078cb210340e787c3081a09c41378659084e3dec106843f0e923d7c33387530d6a084c8628451089a112c0fb86dd058a41242dc4003806a02ac32c80a9000624ec12387d1000e23fc0e7840921e2245445d808503ee21e200dd2611f51001e32c840b039d000e01a80ab084e196400188d900362434205800680370944213865900be249400d808503ee223a00dc41d23ae423441b801b11e5017e204800789261fa2001c0350156109c054816900f2032c0018007036a0264218805e8133091c135842d22e64634218833d11dd001e003835d21ce110c3a38f5b1eae48c42f081f70f72468c8ce84c10112117a003c44300f21d241be80070e8e3d5c8d1805f923a0c6c1028920800f09ac138840906d5001601e84df1e6a169a001c079084e1964135827104de000c002840b08761d1c3a486fb0e360c2c28885a70e52370a001c079084e000c002c1b511f6439c0fb88708007102c1a184270cb2124c2288007000a000c226843f055e1d2c10281ef04021b2c2fc87850d7e12ac02f80990171032e01a80ab0cb20a0c06588b2850705a401a80ab084e0a0c465854d06820e72141c079048e45cc0da88b706fe0d82065c40b019506d61358271081206d41b240ab806a02a405582a1015f02bc4a2831110fe172c46181ef0402227c40381a1033e1f5c4168435224e072442891af0dfd02be057894922720cca055c92d129e02ac4a7894505420a0c199c87f062307dc4614283a2f6246420888c304a208049378807032220b2055c8c30fae02ac37f916e81573d6c748818f10a100d601a82a1006a0c44199828312ce25b4468833712421f8c1278429081209ac1388eb106ca1d241be80ab06d50cde3f180d312ae10dc468842903de229430a913d0a920cdc044902b07a623c41a4839d8ab215c219bc4291e961b4c359857085070cdc2048283040a22da170c2611c810a0e19b840b0506081445940d38d2e41a4837852501a60b7e2af847485070ccc1aa8337080e00d4188839d048e196c14184370af61014170820511960d0416f88af07a615ba141c8df21ce0a0a19bc03506220cdc1cec20511b10cde199820511be1f0c214843f0e8e3e3493a8337112e232c34b8e38866f10a421b9275112e44f42a48570866702a401a8935040a22ea15ec42505790c4615084b50fc6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1aba385c40b084a0ddc3a986b50d8607bc4c94709840a289a383c205084a268411983428de70d7c37986070def0804102819113111bce10081ef032225e21b1c20503de27821afc36323fa0d7c5ba8b81135610a422084ab0e8e2b3c7ad8fe116be38e40ca842917022df4353877707de08245a580c301120b62373c42923fa11043a38f5b0dc61d247af8fe10dcb30dc1dd8af48dc73f84615435f86c647f421284410e8e3d6c748820da3fa10944f489f509562654106819513e1083632b82f708821d247af871b0a2a41341f78f171fda08344e086a921ce0d7c4f5436386c62dd44d58429081611043a38f5b1fc22d7c71c869716fa181c5bf83d1086e44f42a486e3159e146424f46e3935610a420584410e8e3d6c7f08b5f0c0e2dfc71c8697048a05a4241852d83fe2d2a1d2c69501790d8e1b183a51c721a5c3728425081611043a3874d1eb61dbc74886e0874b1b8c186c0a90d2e41a4296830d0b120e92371c6e30dcb27a458485b719051b8e212840b08821d1c3a68f5b0ede1b747f086e193e21afc4ca436388d21b8430386e313d232141b18e908dc710dc23486e1227a181c20586e28907098430a8437227a19740d08e3b010201f424181b1097a027423646e3884a11043a6876f0e8e3d6c2a481911d2227c44f98f7312f51b8621286e113d230ac641808f1d2201b42a881350da60fa47a046e1884a102c22087471eb61b747f0841f0dc227cc85081eb13811b86212840b08821d1c7ad8fe113e215443a6876f0b02134436fc19112f51b7674889d48cbf096432f46db881a08d41a146cd846643ea28fc51f0ad11b1616283de8d8709348c346bf8aa21aba35dc19516f91abe28c857e823b0f5408e925e843f087c708469d8d5a1a84141869c8d5b081467346ab8b9e2e02350c20519dd173e56785cf16e91a7e206840b0d3b081467645cf884a12aa1c1c2fd245d053e20c838107060acc0a7807e85fb457c2e780d0829f0bf40a740f3857605a201dc0f3007605a22ecc4371c721762158c54f05611a461e883c919a1059e32e81668d17102c2048cd08d070f441e48aac891710dc89e42eb85e20bac245878e815b02b47514681854e016a33fc2b30c9519d61e48cc08ce326344bb84cb130d19be086809d20051986206840b172918e615986388cbf01b42ba4655868e132a321c5771e9d190621b8f6485bf02a416f80e286cf027404d83668c7f0d541d58057205518e61ea86030d32192c27686008c6b094412589e48c672e5c1888b908c3b106c168437984ea0de2303c4370d2a40fa01ac437006918061ea8355086e180c2538699074a3db41d545e98792283a2e8c06d20e915d621491f4828b1a4c2ba84bd028a15aa231c5e908c6174461a45fd938227d438489f28bd3118c2f445fb813a026c01345f5936226ec85b89b88bd308140fb8bca8ba307fc5e043f387e63f7a231c1f308c516d611390b888db06840f2436786ce009a099c13308d916c629d87351f3e058a18ac5cb0e69045618a8115063116a62d7836c836f00040db44e980c641dc17e80ca8593396c08082c91dd9139627284e901a116960f781f7179d02ce03d80b286cf06c475f435b8622307a00ec01d06b60d9a2d1c3d1079234222cac1f7184915c620485708b230a7c1d845838812102c4ff4571881633522b7ca31064228aa2acc5b50b5e273a297c561050d149615382ea810f08bc8024017802e002c04344fb879233ea26bc3c919e90fc667b8cf31a1d0876122904e838f158410e8f6507e2401430085fb09ae071c8da44d783ce4992267c2330a89131e204840b19950e86263864307411306123869520de46dc15685bd09810c1634a8671060a4734260c2750c02499225ac695060912ce2a8900e895f172c860442b84a210aa229c44d08a512ae20684410e6e0eea251cb350bd22bea099c1331c85124e20891d088f308140fb8c0e88d709441278a1c87db166c2fc873f08d5040e12783ec8007000c08144538006114a23ac0030ead11ae001873c88a3000c355444d80061ab2225c20503de3162218ce911751037e20885b501bd10be17a8318885b09ec1b742f385160f64179442b849a2eb2092c23b02490fbe11c877687db092c4ed43138626199a1d1c40d0746136a1e6c4d10b050f2e8ca8026873b10cc2a8806d1d223d9c238438f884e0ce417b8e9100da156c71f438b84a23d4c7d1437184a208cc7a98e1085d3103417443698d5e1c221acc42b1f550d5e388873709b90d0e1268fd8866f0ce4199c55b24490c461a0854d24490c3e1a084ea8617039c0e0430984b20d0403684ae85d30eec39b837685c7093c90a8e90854306848934295886a097411882670dfe3d5c33f8f5b21520ca41d94283885645ba138c22305c909be05780d084db17448c6426b8c9a139c2c580d082eb0acc32684e702ea0342053c605207e0fe40da80a7202a157c2ae81c7236a03420dac1a9213d05ce32d90a1204a09042e583f307e214b4292838b03ce08842d4868b0abe071a08ec3570a5a1494065c6070bfa0342057c359220502a62ae821c80bf3d6c88940358c2a11aa003c55104b205ca001c0070006439c1994003800e000c01a8949079a246201ac00700be246401a894f0822195c3eb80031186093c21980b107dd00d6003805f1232000c1db841f048e) (ReplayFast.packedGroup 6 0x1a84022836c8b3f01b484b459b849e0d042228b9107a201b484b80cf21ce15be0fb8bf881a71094025834104fe05cc50289af140609340698a090a7b0dc40ca899681a711a44cb82330032034c2c1452d89da0f5c30186990ca51476119801888eb08d400c4073879201ca1bacca913e20dd41ef43ed93ea49d461b417382e6012c0d5842507da0ce45ba89e91d223d6c3a38045096e322463e80ab8d3202ac05e43eda3fa0ce45ba89e9190a096403683d1212d05ce0b9827f191227a40228b74853b074c14e907a86670904071867284ff0ce40254173809609fc34b8e39066605cc19c8c2b06bf07ac5e943338d2e38e419c8c8503e630aa16fc2df20dd09fe02581ab86820ce464140cf8816102466740ab8bbe157431c404b871202ac0d5827f066619841af842908821d1c3a48f5b1ebe3f840fb852d244a47ec252853d0c4a012c5ad883f169e474489f80cd8a26146c1f6404b80960ecc5ca404b8c4a19848fd9225094a1964127842908821d1c7ad80c3011607dc7f087491ebe02ec1c4804b046a474489f85130a36166c2fc877d019e11d406686c8809745ec312866123f64894127842908821d1c7ad80c3011647dc0258fe11eae1d241c4885f174215bc56d820f894a196438d80bb05ee01a42a986a90b3e17e4107877d1e2e147423a456f849e3b540ca8bb88a7b02ac0d5827f066619841af852d0a7a2e5422d8b928a7b10a429e856f0956116c56c456f840a2eea29ec195062214f22b4c51523a114f65db845b177114b63308429088207dc3a38f5b1fc21d247af8b9716e22d745df81a1095644fc56e85ab0402067c52a435f935e26f44dd84270956263c100819112ed0cce13f81ab01560d7c199852d0816488487381f7169d14b6127842908821d4c35a81f70a5a2d741888b570642461c565452d849e10a422087471eb6030c04591f700963f843a986b51eae1d24123841f2272172c87392330a2214b491291fb0c66129432c871b01763b5417b80691e2e154c42a8b9d0d52167c107452d96e206848c381c115ba03841008a54866709fc0d58333081648845c990e703f22d3a199c27f035607dc19983e5840a2d62199c27f03560ccc1b6c20517250cce873835f04fe0db40d5824f085211043a38f5b0186022c8fb804b0e920df438d91fb244a129432c80bb05ee1aa42cf820510b62e7c1e4833286db09fc0d580ab040a2ef21afc27f035602ac4d789bd081607dc4d3871522720c444db427f835602ac5c18ef9135609fc5c08b7509562b3c35d840b21b509fe0d589ab01562e0c12e8ef916ea102c22087471eb6030c045808d0e920df438d8ebb1f8612942ba884304fe0d7c08e8b77079244e489b8b4b0b5601ec1b6834f06650d7e0d58b7f0a5a06ac0558b75170626ac12e840b1d762dfc2f183d11df211043a4871b06fa1d1c7ad80c3011602347e184a50aea210c8738b770667102c0348553041e3c5c28885a702d216ac03c837284ff2e0c20590db16f906ae055827f03560ccc206840b06be47fc0228cf086bf0d7c022840b07ca160c08e85c9140642fc2d3435f881615c4504811d03b233aa199c1ab06660d7c0d580ab0a7a1c2c5188a090a3e06544d2453d8e1609345188a090ad228aa1afc1ab04fe02ac38583330cc628241af8573023a28541e484430ea61ad4361856f13490d7e515842506ee15441a1874d04621dbc4e9857f0b9614f2052c0a50e8d09fe05581ab04fe0d7c022840b0b062814873869f83f227121afc40b0d4109fe0d5833304fd0a060c8898684ff06ac055870b040a28ba0d5c0ab0356102c4f480451911083e140827f08a506ae0d580ab1df215dc22041ab81563be422087471eae38444fb40ab86be02ac214824f041e06ac33084410e8e3d6c0618089219a07dc34f83b30d5b2dbc16c8b5a8d3f07dc1028b6d05c22d620d5c20f01560d7c21b87170d3e180c35683e923da0d5425383d501120eac14f806d03551ab6127842908821d1c7ad80c3219a07dc04483b318960b645fe469f86be083c34f835f0e1602aa107c0ab041e1ab438c8b930c0e1a547338b630432023c2c2922102691c66102835e8d5b083c055835f0d5a1a5c2348e3903de0b8c57b46ad841e02ac1af86ad0c0e1a5473382190b0a07646238ccf011e102409a46ad86be02ac10781d90d59083e1af80ab0852102c22087471eb643340fb8717041e181c8c48b48841f1c5c1af80ab0852102c22087471eb6433421b8719227a18542a4824f0852102c22087471eb6030c0448f8d01760bdc198829f07620ed41db834b0df6083c2a34719840a2db238bc0ab08160d7c385c06d23ed1c1e102904515dd1bce1028b0081570d7c05589af0de647fc3858a068de70814502860703de275a055c35f08161bcc38389bb046a1c5c4db87150d3238e42128377015626a238bc4250eed1c1e3838715840a26e2383d18903ee269a379c40b06be1bcc38387150d3238e47a687530d6a06543618993058a268a38ac707032a1c3c28f8713840a28b2387c2051341147e126851e8e0f0934383870f1452147c4cf470f849a102c2b48f4f13461d4c35a86c28e0f102c3838a290e173d347ea8faa8e0f09342b482010322262a2b4c5150ad11bce205835f0de61c2c34b87070bbe074a385c4370e16181c89e85490e1208144d086c321fa)) (q (ReplayFast.packedGroup 6 0x3f047d442cb84ba0b2c84b446d932e3f8457b4465830e2c4a1d0cfc715e909f62138251003109a612382630c2a122c71d814b030211b4075c09d01e5027e12f8ffc8117027c075808b00961c2c134827d0b260ce40c3842504350d8e8c38990857b0804070898a84fb102c0f783df06222792134c09f01d6022c1b1421b83de264c25589e2841b264c15e89e2813f022c106821a803b129c31f801d013d083613480eb0116275402587471eae063c4f8834704fa164c106427d93e23f1c4fb4269811603ac0f9c9d503e627ca075c0eb0779086e38586ba81d7022c205804b0e921d4c7af86b501d609a42b4820104fa182c14f81870c0e086c8c382510316263210dc975052a086a14fc18b131509f607587530d6a0804045804b030e1c3c8c38251040a09f451789890c2a0a52134c0eb0e923d7c045804b053e182c134841f030e063c0fb89cd0b9606841cfc295234109a63058269077607dc4e88201052a262a14fc0eb0116012c0c7870884fb08140fb89ce84d3061c0c7899e843707dc4c840eb8e923d7c045804b01d6086c13489f5030e181c4ca89f70a32102c9364269877641344ca823904d2270210dc04b011603ac1a3874d0ede27cc0c389950a320f34108c18b12f5083e83485a70d4a170c2e98275091503ae0c789f0811710a40dd808b0e1610a4205804b0e8e1d243a98f5b1ebe1ad47f083df01d6083c2b481c9030e2c0c2c98634841f03ac385808b08521d1c7ad8fe107be0d1c7ab804b011a1b9c2c98fa9187103ae04584290e8e3d6c7f087530d6a03ac0e4808d0de503ae025808b08521d1c7ad8fe1011a2bd461a870b07be1d343b783470a320f340c58a64811b061c025408b885206ec045824f00961d1c3a98f5b0d6a3d2c0fb8089030e023430590611fc6461c1008a34811b012c04587471eb6061c7a5808904be1c2c046865b048e03ac0d09059045a0b9435286150916060423640eb80961c2c3a3808b011a018c1278f5b030e3d2c04487530d6a07dc20585950c2a461c12f8706811b10a412781870ea61ad43a48f5f08161a9c71c86bf049e45bc10291871685022e21481bb0e9a1dbc3a4871b009608440c3870b0436181c3058247083e102c1c481ab053e022c6568b17192a146478b827d02d231ec1eb818b011a172c24b83a10ca102365f08b17150e03ac931408b8e921d1c7ab8f5b0c4a072c214840b233a42a4828902f011a022c86d88c7191e083c588429f8e921c6c1aa83d50b923f4c1c0851104f63c5a10dc4290376012c3a38247083e196c12f8429081606ac0c3821b03424164116814b05fe0b9435284370c2a122c2a48181053e0e7c23642e5883e41a401b83328437012c3a6876f0e8e018c0c381ab0436122c2a482e50d5e2c4c0ff8ae085cb32a40ff8bda843732b46588b170a320f3405fc18b150d018e7ab8f5b04be19e40c3919d20a240bc35280890a921784834906f1d72123c08681770a823f8c283846500c601fc05f42118e1610a402582e5043606ec3a3853d0e921c6c3058429081606ac1088cab1966324c21b82870a920a7c1eb8c7904fa3c5c28c81871629084621484ab030e1c3458b823f1c76419410882868a7b182c214840b07aa45ec0d581870e1a32cc21b853d050d086e385821a8e1b12ac58883ef15c10b96385842900961a9c71c821b195a32cc1a384eb030e2c5a10dc04b030e10a420581ab21b632ac2558b10817f106405f821b05c91c2e0c7804a8b2b093c0fb84290b2a147457946bf8d7e006408e8233168d1afe69483bb16891aee4f8842521ad190634b86408ceb27d43a089948cc33f1c4bc4639933e0af45144635a1b62c12319c3c907a23012092c5510249180612990548bff0d0450144c38792130a2fcc55b067a3f0a2f1c3d107922caa2efca31077626922dac3c907a22e7a2cdc3c9142914f62a4829f9f1a3d6c05d82f706620a7c1d583b10696022437d8215018514b61e789ac88fb1c341d54475897a445a233ca350776298a222d21f131d10e61e783c9170d10561e78674877b10940dd437786761afa19bc40b066d074620a81d08377102c1bb406f805601ba0dbc1bb036d0db611e85b4861f0ee421c41fd884a0c3a0eac3bd03f901de0ea8076861b093c31a41c78d2a071a16bc6990bbd06d62ff81b4814f1a5c053429584be119a13cc25f04f1000e23e800280a3109c028427f878640f20e9c1d305ad05ce1e4925081a708140f78c48809f0934128824f1379012e13f804b01a6013c19e8425170a05cc4fc8e91008a3d6c65e87470c0212dc65a417382e609fc069804b067a2e141268425009e32e408e8cbb13f20c340228cbc823b103423a40d381a609fc0b9804b06820db41eb811d088a13b429e8b950a5a2e5c0f7802116c60f243058b8d1f620a545a7453d82e6012c1a084451d2201147ad86ff0d8614b40ca8b22888b2e440168ce8823b012c0b9827f01a60db41a089af140614f408e436d884a0db412784451726198423a8b94888b093c2128e911eb61bfc3a381f7096e1114902823521ce2ff2222d1ed19a611d4668436d940a26bc8ff8a07049a11d214ec2050889047613f852d1411034e13f804b01a60f5c1b684ed023a0a721b6c4250682280c5c88e91008a3d6c67587470d2a399c25b82190b0a333a069c04b04fe05cc069859b061a) (ReplayFast.packedGroup 6 0x435c3a38f5b1fc2266a133c427066e109c2058267089607bc89c82e918b5099e57d82c5166e44e4251924b055d061606680a5003a0af40c2870506b61bf435290ad0831061606680a504a2007422081a1047e09440c2826704be416420582af04e6178420f82e5052a0e3e35285cb23410af6213840b057a1c043828f5f0dfa434425b83d1071e0eec21d913921ce0fc221dd20f215a346215ec251057a10ec220c3c907a2461c1c7c38f166910ee20582732272063c5698ba9046609f2139c40b21a21d247af82af0bc209441398295230e080451e427384e62b4a15ec40b0d86266c15e83c924960e3e8568b24857b151c11a8205166e44e459a4267a30e2b4a0c2c40b0d8619545994083819a0294128840b003a0af41c782670786075c15790d11dce179c2f987471eae020c1ef8201099a26a40c28978810744cc0c4808284cf109c205819521ce10643a38f5b1eae10ec266818704cd10ee26b8c5724ea285a1c7c2bd0cb60334052840b003a0e3c1e181d7055e43442f387471eae0654374840b040210ec1a384cd0ce212bc4dc443b944e12bc4c3438f832a061c87384190e8e08041c74419884e102c20c438f871e0644526438f9eae13340c88ab4857b0334052801d032a0af4205838f07860abc86885f30ea61ad40c8916f040229d21c7c4270816439c1c787050dfa106686890d709ad0e3e213838703de316a1c3c2350eee1b1215ec0cd034202940ca86a3047a102c00e83870786075c86887490ea60df435a90e722de0af40e081bf032216ac03c906b04022aba1c3c35b22de102c1888d1486b7109c20586ff0e0a3d5c37e923121a2435c2f083b71d9616ec26b40cd814a007406681f706b6102c1e190d10ea61ad40eb8251070e0d8c20581d7139a0d1c2658187134d0e1e20583c303ae065415c823313210d6e0fb840b06b60c44606435b88f20d6c1e485ad18010d6e20590d10ea61ad41908ae90d86063c5a943378e0a063637e81ba819b0294205801d019a0f0c15785e70bda17c40fb818d0d460d6c20590d103ee1d247af82af0bc215a411a80b50cce307444185130a3616ac10084510c9e193452f877309e630a42dc418d814a102c00e80cd078643443a986b503ee1d247af81950402119c19b8af10d8606345ad4337881643443a48f5f0776063419b8aca819b0ce41288427081647ec2209225094a1d243a98f5f0d6a07dc43b8c11046a04741628669019a199a1c2cae10e822f7a1c0cca917ba470465741dd89222e020dac5f30b31029600e80a503ba421464f83c3081632b41a3843b0e961b2c3a6876f036a27dc22382090eee061c6598b17083e091c28c919301220f0c05c8f61017d0a668ac8746852327b42648c2e83bb029400e842708160a441a38299078610ec3a387491eae3e340ee42998816436c4f6429193e2075c64c427387762eaa133cb671fc226ca109c3bb1665077632c82f70a9a19ec76a83310722084c35440a5831e0074842840b036a07741e181d7087e02944d5420f9382462c4f541dd93da0e3c5bc41d784ba111a046c4fb011906d64fb8b830116327a0a7c65303be077427784e1222d05365c1808b13ed023662e92751439022e12c84468107156c4dc40638c82164c2458f8f041d012e2128544803b0534031808b009602340a785930a5e0a1c2b1808306be00748f681ef15ee06d4625401d8c0610dc32e841907aa0072041c52f0b26026c04181d7049e08ae0fb89c483af47b40fb8ae517fa49bc5fc40838c060a1c21b835508320f54139838507560e0404182990ca1053e046804b029a018c045870b029e170c025808b00c60534046870b029e109c0eb82330ba6265c8bd846d096e2c6a0ebc4270116018c025808d0e1605340a780e903ae1a741e484091fad075e8bd8278836b49bc1ef414f81d2026c2e9814f036a075c504857119aa10a42a241d783ee2b942568bf8836b091c20f865b04be0d541ea85c91fa606d401b90930a8208ac2828183021a075c2748386829f03a40a78cf1164633ac206926e829f109c35185430136174c30580e909fe099c37f87051eb63d5c37e8f4b20a212dc04485491d72043408781770bfe3d6c7a5808906aa0f540289077029e3e5c2878291053219fa2ffd1ed1e9e333a27fc997140e280c2ff84fe8b8707bc62640038006494a13cc1f70b8503a6128824f1411026e305825f047e09e40d0915f1fc619bc82c80d1013609dc8c180e9004e07040a581b68d431534892469d83de310201ace39006a1a9a2e9c23304622b920a6c06301160534069435f8496093c4eb414d80c6022c025835f029a1a8413482050b2307dc5fd414d80960d7c3858187048e196c031808b0cf21a948379069091e15040a6809f0b2208142568ce68b232c840fc8ae486bf1c2c04580630d4e38e434e4063811627a4025808b00c610a42c88c2b0dc63d6c3a384b718fa45ec1af45918c16063c2e985931912320c21481ab1f52153486d87a1224a0fa491186b301120cc41ea85908ba7063c2e940638116023464289e908521c2c031846d0356499a031c08b190a0234584870b190614f464383d1009606ac221874700c6322413481ff17a51abe8fe92751855174e0c385948b8707bc5e24595990e2c240fe8c8288db1d1c3a98f5b0d6a1b8c0e4846c8a7b136c39b80308a0f))) (q (q (ReplayFast.packedGroup 6 0x268436189b90402062c4c44085803a003c034840b08460f0c21f87471eb648fc37b406980d208142058b35143208cc19c863c80d310940dd87471eb6081450c8187086100be121802e80a7109419b400d8abe0342005c00d001603ca017c0e10342099c0df80851425003e205801d0106003c017918900a6107c0668069010e07cc041918908160dd400e91eb084610fc3a38f5b014214641a3874d0ede024486e843b186a0f340c585e48143265486e8af4810f00742058083005e003c8c4841f00a601a48f58423087e1d343b787470e6203340d090e70142021c4f989f113d60d1c28c834d079a25ec37089ab052a407480540878816108c21f874721ce02841208e3b0342098420f91890176111c10a80a520b2052c17280870a320d1c2058423087e1d343b7865d05fe0bdc7bd834b069a10146488685079a0a5453d40878846102c0438c8e814b102c2238215084610fc3a380bb010e0fba050c4230816265405d8447042a2c2c043c34d05ee1bea034d1eb084610fc3a3873101521a5c199866b08aa157c19a818f0855014e00e8083001e00bc8c491eb019a102c4f68b0d010e326c2148c99087e0d1c28c874d0ede0f3453e80a50521003e01780cd01061974205801d047e014c21183c3087e1d247af806904c2068407382d90c0a08a400780552012028407781c3052a16ac15e815d0cca0eec88f85151621039e00e80530786102c211843f0e923d7c0738543042226540ad8209088d084635383c3077632ac28c8f2f21ce0f720adcb150eee2c42034c40b00d1039e205842307860ce433a808b031e1aaa029cb0d193a0eec3cb86fd077900be2058083019a039c21183c3087e1d241be815b005e083c0d58052841f091c00e8695209e41bc83485ab0b8e150428290150146083c1e1844701220924753863b0d1901ae0fd821080a701ac2058423078610fc3a6876f00a62f745708bdb0a320f340eec18b14ad014e0fd818b00a501ae205838e805f056c07380cd005d01a61f686e5077649d44ca402f8a86102c21183c3087e1d247af871b0e8e3e347ad80830cf206ac17b83850cea1c3405d84471d3a49d43738b1511aa32ac10a806b00d214647bd8f1720f20d441a98033089a1e0c0ee86250c0a00bc2fb83910a960cc20eec1ff0701056e07380830816077421183c3087e1d1c7ad8377014e071c0ad81eb06b50dde0c7838e83bb039c066840b08460f0c04183390cea1b9c04581dd223e15842e782bc83bb102c0c781dc81cf0334041801d13da2c340738c9d010e00740668b0d19322f5c21490d703f629f43a6876f06ee0a460c58b78810f107c1238697015241bc7c5848f13da10a4205833903760a443a380871eb60ba67488b7881cf10a417440cd819a106400e90e72422020c05180e70896061c205843b24ea07c436f442b88760fbc0499275212a17ac4f940e7a1ce102c23480e7030e0af4211843b07de10fc0499275069a1d1c3a48731212a17ac4f986991b4a10aa225c40b05220d1c64c444188162d9c4ed83390cbd1066066801d01ce061c205841888772d7c04589d488330d6c21183c3087e1d1c7ad81eb02b71b745af40e788160ce414840cd8106197406686e9019a102c00e841908460f0c21f874906fa068411e808304c2102c87383ef01ce05a403c906b0b56169c0ad81c081cf102c87383ef03220f0c04182610cba08f40d0822d028e0af40ca80e708760b6411481bf222e044c15d443b869a108c00e83dd0d4e380421540e78322098432e823d034208b40a3912301ce08bc8228faf222e044c25e82bb222a1a4a215c2f708b110662058b7921ce27b4908808c87df27ac0458b76857b2e0404589f4819b061c041801d081603341c7860504860af434a841f0b0a12d40b49015002e12f48ee42bd88160d6c0ca82bc871f0d6c0ff8b7f011627ca1adc9c101162d2a15ec40b08460f0c21f87491ebe0af40458b8107de2df215ec9f1238227d20eec423078610fc3a48f5f0bfa022c5a581dd16fd03365bc89ed085215dc0dd40a58816023603691f08107020c052801d019a02320c2c23304622bca046c40b0b4a0c34046844703de2792046d0e70119033604180a5081600740668185057a0d6c21183c3087e1d1c3a48f5b1ebe48fc0d0825f047e41642ef841f040a28bc13b818f2466467c8d0435b88162ce4920823308d60d6c00c87051a361bf485684b719f50d6e2359186857b033420582bd08460f0c21f87470ea63d6c35a923f04e50af62058b39175a10ac92082330a3e00647ec8d1d1a360d1c89c8d16830b007405280830816061421183c3087e1d1c7ad923f03ee274a139c9a50d8626f20c2c1f71825033620580cd08460f0c21f87471eb648fc0c24267834203840df9185033d06160c88201131903360c882011571020e052840b030a0f0c86887530d6a094404180cd230e102c1e182af0be6075c4c940cd814a061420583c321a21d4c35a8251230e03340d080a50106061411f840b078643443a48f5f055e179c2f081d704e6099c15e841f131e097c14a9059071e0b9215ec201057a0a54520856914850af656b856915b5099e20590d10ea61ad41334273881643443a986b50e8e3d5c266899f04cf099c89c89a084cf45bc4d14185810603340528427003a0614133833704a2461c2138b3315f6) (ReplayFast.packedGroup 6 0x46246218cd907a2280493a90e7098d033e04b800f003a033c1e180e906be07bc625852b13ad039e0ad80970106003c00e824702ba161407383c304f227a4615922324e9057604b8462829f053c1f3927482b7025c00e800f01ce0f0c13c80e88127024c04889d681d31abc4f440e7988607ac5fa40a7881a474204bc0970106003c00e80a72312439c07389e9040a2812073c69102ba039c0488429017610fc22390730e8e0854127873118fa0d34166832b1ef5039e91182050d15033622a818c814f025c041865d001e007406680a7140227a450391ff1406021c3a487531ebe1ad40188fab132e1ba44d740a7819a025c041800f003a039c85682d923da022407480a7088e093c2ca40e998fe332c1e4804681cf0334007801d02ba0f0c0538595247e0a7484040cd812e020c007801d005e109406689e9140a281c11a835721ce27fa066c00f012e020c212801d005e057487391ed088e08241278c87190a0d5c63e40a7812e020c32e800f0dd2056c7ad8747010e439c8f64097801e06d40668409001e020c0538247012e44bc2e48c7d03ee2fca04bc01d001e029c07480e70786025c221829d0355056e91f92012191033600781b5003a003c04180a701d2039c043874906fa1d1c7ad841f247e033404b8305041d025e00e800f01ce1d1c7ad923f17a607fc04b40e9810602a634b80a920d241bc24785890669029e00781bb003a003c05380e7010e1d1c3a487531eb63d7c35a80e902b600c40ba89e9132e3eac0c389ae82eb021c3a48f5f0e8e3d6c007923f019a061c0ba40a78106003c00e80e7014e06ee20691fd03ee2ff2053c0870e8e3d6c05386050d32401406681b5938a07dc4f440a781d2025c0538491247e2f4a053c0a7138906362af833482eb320c0188b0882b7280c91f8c82805f1a6401740e9940e48fc64340cda47e022c5ba4097990a48fc50240838106003c00e8cdd1912282407481f7088e2ffc87385708107020c066800f003a025c06740e18786109c12b85f301c20f9c86240978786109c007815b031a0f9c20481f702ea03844eb809721ce31020bac9c5012e2f12067cc7f03de310a066c08302ea0f0c007818d04a2033487380cf036a160c1578ee70bc2153c4d78201052a25fa0dac09103ae4494100854f01ba0a8491040cf9406033c0eb40cd801e15bc00781f7019a27120c6c9e9019a320a0bac00f0106007466b8c7f14020944007801d03ee2fd487384c719960f2424e8eb1055e153c04485e11fc62e3a0aecc7f040a33620adc1d7010e0a644eb410386823a2a066c0910d41020e00780cd0106040c2b8414f84aa17ac7e74103a1ce2ffc0fb8c88819b03340418409080e003c081869b092e16b45f981f72445040e041801d001e040c0ad814f21ce057434f8a0482bb3adc2c8415b8d163adc2c1414f93d23adc6424103898e439c073cbf503ee31fa066c00f010610348f683e7019a281a070c6b9012606d2066c01d001e336c1e1809104ba3f3c2f385f319da312c8568bfd03ee321a041c01d001e020c66e80870e8e3d6c0818c888107038400780cd010644e407383c303ae0abc2f38a0481cf03840419139019a003c00e8cd904fa08cc0ca8b1c81070334007801d01ce16b419085d30106053a073c0e707860abc2f38590829f003c00e8ccb07920ae2073cbf519b208c413e40e1801e007407080e719ba021c3a38f5b020748fc50440e781c2003c00e80e70206003c00e814f0786075c0108a06829f336c500823503de310c85685211995040e00e800f0206075c115410383ee2fd2073c0e707860abc2f3802119d9039e66d845b19b103860078c89019b003c00e8c7f03ae27a2053ca0709222812042c3d106d1020e1e18423242501a680a822908ea0b62029c09301222752017c1a104c2181488f8689200a15742af817507b6053a007c053003a020c0078069005e021420580a70786021c3a387491eb60df47af923f019a107c12391890d2a16147c5906f006e16ac0e98505202a038412589bf23162762070c1f706c5033606680e704020a7a066c40b0cc615a431c40a7810a102c1de87470e923d6c7af80e102b6033434a906f0b7a171c13a90150206461c053415b966e072450d40e18ad2084a053c99b219a2bea042c0530816021421183c3010e1d1c3a48f5b1ebe48fc07080a701ce0ce42b0911f0435029e8c480a703ee26fc366899081cf268c361844481c31a6433182c509e208342d58605223e40fc2ae855f07f209aa042c085019a071c2b08b37223e08cc87d8c5a819b07dc050918915d21b0c5a940a1966e1b0c5d54085884a0b1404285610672447c2558afa810b0b142128085088100be1218069001e020c205801d032a014c0178169083e462434a821d00f241a418286730a2216ac0508423078610fc3a387490e9a3d6c1be876f247e41ac19c8a0f136215442bf40a1877a1d1c0fb8f5b16a63a444e4402f8142102c21183c3087e1d1c7ad923f0e923d7c1be820103ee00bc1c380a583de278a017c02f0ad20a02050c40b084a06ec3a48f5f0142061c5d385691755028621281bb0e8e3d6c7d58e911435021e2118448805f262c01789d0810b1a642058605207e40541fc855d0abe09ac2d5913f031a1e5a034c00f081600740348423078610fc3a387531eb61ad491f8085040a)) (q (ReplayFast.packedGroup 6 0x10c03a801f02be106c04c4075803e0644122815f0a76061c39a815702c604f40df907f05e24034097403f803e057c85a8695003e057c20d8099003e057c29d8191007e09140c390b50d2e1cd40ab807502c604f40df80e98a7609140b18149044642d434b818708363cf4074812f20ba05120dfc985149e495455d403f803e057c29d803f0e6a106c0c88187013205be130824502ae058c0a481bf035e41140858437247900fe00f815f02de05a485a8697048a14ec0c38735062e3cf401f84950b1e058c2ee82230b421b64349415f82de057c8a0416f8322007a0afc1c7003e05bc0d085cb0b4e09140af81c0838f007c0c8913a8387107c16886130226042a0b7c01f030e007c0ca816f16f63204650839d13dd05be00f81f717ee06545aa8c15073a272a084c191062e495401f90ea818f031c30c8109006f3afc013401f806e05bc89c801e81a7011465340a9848244aa00fc037003e065c537409781a62f6200fc037031e025c5878b7b006e02a4653801f13dd025e04b8201035707dc52e416fa276025e0cb8037812e00dc65041618b9205061ec81d0812f025c01b8b0e812f050401b89ef194e06ac04b8037028227bc0d08241006e329c20f816104be41640b78c9701361a941998617021e3eba0b7ceb702de328a0b0c03702c106ae1078c30812f00dc04b89ee82c316dc5bd4097806e2f642db809716f5050601b8b0f02c205048c48c60835316dc4f74161828200dc24689ef0b6e2dec0c5913a828300dc587803717b200dc4f781410b6e2dec26091ba828300dc5ec814103d630c20a0c03717b207fc01b866319461dfc104409783f6062c53f4037812e050404b8a1f012e06ac69181a9006e337c20d816102de0a8489d4161812e05820d5c097006e337c0d484c1040506a604b8a1f012e2cec5d7824d060e025c8848bae834f144479e418d848248cc1fa40f18482098c2ea80f081eb172c0d081db073d03c62e280f104ea3ebc210810f01c503c620d80f1084208ba069c18d182d030e2948537045d025e04b899d01862d041078afd01ea07e2061c097040a2cf48c481c6812f025c06981d323ca461c37f8f5b0466030c2198fe11eaa3192061d1e5230e1bfc7ad8433018602242db81a7232a07dc0d481a1202603ca0d4c2331eaa306a0d3c2331eaa2ed2069c097006e12b46724097812e069a057c263086e034c0578692834f08446304097812e06ac8c481f71395025e0e18097098246240fb81ce812f093c12381c321e2196c0f981c90dfe3d6c10580970342069a04bc6150916098404b41a7891606a40d382750a6e0b4c7d68316812f025c116818103c9082e10285b71761073e2db8b54838700dc106820519c102be2b285630c3a038c29b80af06f1034e123841f0c1a184407883790842031629b861c806f034c50f80d302820314069824f006e348c123841f167605842e59233034205bc28881c1175e03640aac13f0d8642940aa416183ee305201bc24706021a548c4858520d241bc60a8cfd006e073c2d5840f00f6058468640d381a6070c5a0820b15fa2674107c08f0d41082e06981c3168203144ce80f5883e03d456a816f038f07dc575416f8342172c15091a081eb10d412890530a9e0e2c3d0912504161bc4044809102de03d459841c3848e0314180869523121614837850115d6267459385ab017a01ec127840f02c22cc2069c20f01a6146482f81ef18c9034e0e1820f23ca091c28c80c5230e1c0437580d30342172c04d81c101b2055409f81c681a7083c0e9820f23ca461c37f8f5b018a070c30585190866030c04480d320c2084c0fd905f1835084e82f8ac081a707dc06941c7a0be2ed20e1c20f23ca091c28c8233018a196c8c386ff0e023d6c37581c30342172c8be81c104be03640aa813f176a26d42628ba48387083c8f291870dfe3d5c7ad823303a643240e181c71815083e062820f018a08468c48770841f1a541808208841b1a54104c5012029074e2568a24818b03140d5c205144105060f78c5e818b31840fb830103a61a940628b3b1a4630541b8824103422ebc12f8208818b07e418081d3035610cc35281f7049e14648c386ff0e063d6c3b780c50cb6091c834906f091e1504284809f0316305c0a08a5c8387070c5d240d396aa2bac60d823301a5082682c82e483a7074c101c2051a3d074e0fb824f0356080c0e9826915d5074e24585490a32461c381876f03a5080e0f981f9840a2cf20f9c24f230e1bfc7ad90c9040a343a0d5c2050355074e19d857e838f344421a867d233a41442f080890a9207ec8c78ab28077091c20f90370075070e68880d31a19069634b82de828708d41c5414189a20f34194857c81f719b488040f9834a0342063c22704e101c62a8833b05ee14542098657017610cc12c84710c5e1c84392820b0282050c38d8f5f0d521b5c37a83031e2e45e40638171006612042ce807101f203ec22941bf83420914309822f01c60c2a0ddc261238d06d60fc8abc835f09847d7904508ea1a4a0d5c39d176103a68aa80e909ed06361018a5c82eb0d342d4415d835e1e320adc54f08fd053e34c903e819f104c06740e9848a14e4244867681a710d41c540cf849a113a04bc4332269024e04180e7019e025c007801d01d2462404980d303de0f0c4f4814f1909034e0698c2a81d3) (ReplayFast.packedGroup 6 0x1ad40d54003812e02e421480bb0ae60c04312884317022e0c0608b770cae09740eb81cb079212dc8628ee7212e1d242528f5f065a154c0ca8f7b159e47a41a78477000602d20b8c09321ce032488d8097005e06540608171079205120b8c171081a07bc5b74171849e1a64223927516ce180c73382d7017a157417e81d081832e045af840d04aa49d422383cf07920302064c093135603244de8171078614b41e489b304da26c20b8c9ab012e00844dd40c9805e07bc4d4402f8d3238e401740c196f22dcc1368b76809f024c01b80c921ce013c05c80c102e20f240df8b7682e310a487380b9087e1d1c7ab8171032208241008a551f522942104c429087e1d1c7ab8b7d1f522e0a0b8c429087e1d4c35a87491ebe0824237817084132e040d5c1c915b503064d589b713760a0c4de404f847e43c403e90e7083a446c18a84972466013c0d58409079203020d5cb77173a2e8c2568ad0818310a418a9275087e1d1c3a986b50182068407d80c71706072456e40c784ba031a027c9ab137a26c44c7804f0227109c20484ce8193024c88d823f006e0b7487890e700fa02e408980c903520f245bb81ab090605160f78b64819310a493a843f0e8e1d247ad8f5f028a032416c8e3b0452022402a8f4b036205c65be8031159d0326214927516be093c0644145970208943564113847e43c403e90e705ba446c4d589b7137626c41e4852313520b6471d822900aa06c40fe898e818303045af40b9881a10245d04037812602e401b823f21e2439c03c85b5022608142398bba822726ec4dc89b10bea103411a85af0f260d5c3959020806f00dc05c8195048215ec02791730a62106c878907f063206e483382fb05f2071c079861d04ca065c2718113025e25dc9238a531466037428e40b9806e26ac1048b7f07a205145c084db0e920df45c08b7f047e43c4873807916ee02e42d78535085a0c5a0a2c9ab08520824120853122e6466c2d58b7706ca43c41b0874900f209ec3154037806e051410282010322294a0a2c0370322084201bc03721ce1a9c2da80b90e2a10a4127820b028a2ef40108bba828b051408e823302e22e82105c24f0852082c5cf811d1741082e127842908120d9493a84470ea61ad40608e3901422ea45d3853d15a502e64d58429041500de04980370172057a108cb7f040e292205cc53b03221cd4304824121e201f47cf81b902de03a452481ef148d00de20d80b9031a14a412086a50ce6038c0ab90f104221c54214807d223600dc25b8212806f1d1c3a98f5b1eae1ad47a5923f09ea022406080370bc2185c8178bac806f41140f08223022600da108c9ab16fa2ddc5c1820d8812436a0b3c4090a8d02e687380b902d608341098409049e10a425b84470ea6084435a8166842708145cf42118e8e1d4c7ad86b509ea3d2c060808905c108361a089b682d70d045be40b9848243c42da84430e8e1d4c7ad86b501721c541278f4b0112432427a80c105c2059e0e48ad28183072456640b98e8e1cc47ad80790b6a09044d58b7f16ee10947f08b5f1c7643bc05c8b79012209fc31483988173090471d84090e961b2c3a4837d0e8e3d6c03c841b0602059c24582e106960e9c286808907360dac814856b018202e413d86310962081c0b5806f1ce9082e5bf8b77170247a41ab4209801e2dd2101c6970cd507e6269858083eb0d042a8849e835f18140d741f386560b320f2c341191d040e0818c98827b0f0409e41d38a223c920e8c64d22d648ba0e7c34d2295071e2019176838b3d7c0ae41738ab605ca0abc24102ad06fe5ce8311174506d6204831083572e745d081fd15a106a61e183c9173105c6204801882c7140c7d5415f883614ec0c64147828e3afa0aec3d90625055e2eb866b22e61a920a2cadb08b62b7209ec5e7218904a6212811c821308cc1c540978d36106c24b40758c26183c09b8074807f096475440078f1a1bbc00340298bde11543b54023807e00a40c88a7f030e2dec4f780971942008c2888128804700a4011803f030e2dec4f780971942090c08441298aa201b474886d30de21dbc0b881290af900a601f80290316051453f4029812e00a209cc2db00dd036e1ec828b02723f9201fc03f03ee036a09cc2f9062e07140e84117a3aa0d9c25340db803e06aa03ac3171f660a4c29f40439e7a053a011c0970046007c03a8c1917ee2f6460d84130086188a03ac03f0046007c04b86a3028a04f40c8816321ee385470981f7161e32045bd8ca7194a01d411b83bb027e096c0ae4097832e055a03acb0f038e3202011c15f0045010e60c85151829008e011803f8316055a011c0230053007c0d581f7161e2dec0d48ca08047065c01f80230b1a065c88f8a6e8047065c0ca802308f600a401fc03f1d02025a014c6990c9a181453740238046065c0c7801f007e3a040d54023831e065c0ca80750d32165c2ae855f0a9206d40df8e25025e010c8068117222e008c06d8605082e193409c849503ea00a41768c72838f2dec652813f025506fe5758b5505de272a0daca3f130a0bbc52741ab98322d545ec802d1395058e0c881970a8501d603a815f8322055e09e814583f608045ec413d835629fa03ac01f0a86065c2c491bd223e4502021c99d00da2b5201fca7f036a297200fc01f048a057c29d841b216a065401f86a50ace)))) (q (q (q (ReplayFast.packedGroup 6 0xaa427182f0815304fc81d401d801600748bd80a9012e025400180eb02ae00b407b415782ae0f242e84157881a102407bc0451a1503ae8af86990c060b5c05e855d01a2139c87940a98016007404a8003015245ec0758097242e0f2404640a9812e45ec90b825902060edc2cf401d8006002c04a80a9003a065487380f70ba20b8c2f140f7881a10241028d068153025400180a9035609640ab80eb0812167c1e38045196103ae0228c9481530254005800321ce06940d440958016000c04a80a913da025c50d8fab0dfe1bbc7ab824d081a10042888235084a38447ec8a1d067a1a644fd81970d1213b44c189db0b2e065407b854923c2266a054c003001602548bd800b0006025400180a9032a03ac1db810302c61b0c37f8f571c22166a0b1c3c91331040e8af86990c060b5c05e855d05fa0344273864a81d706540548097034603ac212843f0e8e1d4c7ab86b51c2209ca075d15f012e1a6416b80bd032a04dc2ae8197062e03442ec8fb509ce0a348f787050dfa048c2218ebd12f902a64f58425096e1d1c7ab86ef1c2227dc34c80b9017a06544ea8549132a065c300897a812b02544f690e71432282c5088409084a10fc3a387491eae3d7c70890b7143a286c120857a812b439c054801d032a47e40d1824d012a26842128a2d04763f5a04ac1a3049a02540948a12812b02543a487531ebe1ad485b86c3134502a600e80a913e9032e0f189f6815327cc87389eb0b5e08fc1e8840d21e2109403c84dd06ae1d2411d837d132a0dcc29a827b062d00761209173034a106c2988361032a43c426f8f3d063206e41ff82fb05f2071c079861d04ca0a9c30b80eb0769002e0058003003a032c64c8a17012602a468a8235081a439c26b8546815302ec12682410b96106c18a82dd0bb619cc5998d17027e08cc36186590dfe1c0436486eb033602a2065c093003a002c00180cb03b2040a0a4c4090561040e0a484290482172c16e85db193e144408140cb8196286c206816313d9032e4f6831505ba266c92081091439007600e80030016032c0f981f5040645ec10484730ba210246814209805a0f246814203a2f608fc8af80030b960b742ed85370a520344101820908121742104c0451a09080e1db8415054a139417841f583e609348bd8a0f081207d451482350bd212e20fac31505ba267c1b88a2a83e727c412c917b191e039e20483c90b3d032e0058003019600740ec80e683e310bc22c41d1879211ca0dfc2330a41039e07381bf084a070c1a084cb068608d451841c3a1ce068a0dfc0e7037e068c0e1823d21e2120c1a081a3049a10947ec82350149070e28191ee834710342048a1281cf09042e582dd0bb614440d190e701cd068e1268f2481cf28541e481f481970074001800b01ce032c87381a2819709042e585db0a6e457c29480cb22f605141db8c6f09ca19420dfc4370c0609b40d8c35507aa18fc1d58fa11f61068e90b864282b7145c11d815a81cf08fc8bd801d13d643c41e48409056227dc8c480e7090603260c889d503e225ea038c06d00e1002e0058002818f10941a086da8017032421482590346031c049800b036207640df41b1993205261848c9c801705a403e800b21ce08fc0af853b0e6a16c40c8836d037a05240d881c301d229f40f78a6c818f439c11f801d21e2031c0d581d9085208fc0228e911eb61bfc3a381250b46120c1ef83d1058a349a0d4c2590351031e11f801d21e201f488d90e704b2196c0af853b0e6a16c421b8483018e06441b685d50b8a06f411181b1063e46a407482ab01ba1a0c903805a8347068c06441bf9a2a047468941ab84b2439c0d4d21723e6167a0d1c0c721ce096421481d9221205c637f8747230e178c1b28b28818f439c21491f3028a15dc0634145a2121d1c14240c9819227b41028a188193032487391f902e205147d5871282e3439c8fc89f313ea045c00e90e713d616bc11f90f100f2110c3a4837d1ebe0dbc7f6827b2359051638286fd088610941a0812586ca136468140e793e2265409289f4819308fc00e90f10192057c29d873506da064424181bd01d225ec10289888193007411f90f100f2439c8fc80e7022e032438286fd028a0d045074145884a0d9208bc34113e1039e8fc84430e921d4c1be86b5019227c44f581f50a220c5c2d3827b0c59032612691870e1d031e64784dd195103061018156809f436c5c14037869a02441e48409085202ec1a0843d03461d1c3a482151eb61cc435481f31d39000e00189a71696093c0738037009e0c6c5ad840d088e2d4c06083b7079e0f245a68b510516463488885cd20fa16fc29380d08183000c07389a706362d6c127840d088e2d4c0f78b49017200845ae40b9886e053a027c0370006039c4d38b4b049e013c5a9923f088e3d6c20684090dfe2d6c5a881c90b921cd4565404f80062d5c01b8b4b01ce013c5ae80b905062d6a05cc003095a0c4456584090e6a17245a8404f8006039c4d3824f009e2d6c206823524de07bc5658b49022e14845a8404f8006269c12385850c0e2d442618b48806f000c1f28b4a800700dc0278093012e08fc88d80c921ce05c4001824f01720edc1e481a908722e8c0a28ba10c1613b432885ab09e243c43c6807d0c320144063900c8173065406484290126025c87380b9087e05c4001846f0ea6) (ReplayFast.packedGroup 6 0x404c1148faf01121a8c2f081db007204cc80c80e5159100be0179275186e016c629401da1ce00540098005035a002c04d8065081a00741ef84f524ea3d6c1e486ff058a323a00ec1ad00160014009801521ce026c032840d003a07f457a8235068218f200ec40d003901960328cab03de31a2032c02f003a30dc62981bf160500be204921703de314a00ec08f068204d200ac23f002600140d6800b21ce025c0d18079002a27c42f48a0f003a109450b812503de1d241ef837d04be068483585ab013e052c15d810d20263ebc04485e1005d00760d6800b013607bc4ef4015812e01e400990e7034608fc00281ad001601940378425002a1d241be8f5f006200744cd899503de41ac10089930b5625d412f81a1052a41640e080e503b501be0d6800b013607f44ca8163078a264a032c09700fa004c87381a3000a27d44d18a1304660f2403284251fae09441258a3113c60b64363822880cb06b4005809b014901461ea8fb08027024c20d8005018a06b400582410b96176c29480f505ba439c009805080b7093c2148409096e111c3a9853315f5004e02d801303de019462a84ad15f101962148409096e1d4c35a81c90c69016e02d83df0986323a02dc05b185a083461c405b8852023c27a8f5b0e8e12dc64a80c922490146873805103de0c344c989e502262762028c9d513e227dc4f582570812155200ac4b7010e282a002c09321ce00140d6800b232a0c0400a823f223643c415d810d031601441f18cc309fa3c7c731805b05b63caa028c2b500a20f7467b805b9cee3a1c73180c300dd01462fd8680802b001400a83dd19ee028c8a74015835a002c8ca823f21e20aec88d80050602005413191db086e158c2b2868f0c1a062c0be80c30d0601441f184fd1cee3a1c78f8e6302723caa028c437054e0b0408d82ea802b06b40059195047e43c415d8015076e47e466185e30b4647cc21482a704ba01442568170802b06b4005818b0029011e1448064802b06b40058005060200541f184fd1cee3a1c78f8e631e5603c476f8138802b00140d6800b232a08fc87882bb22360a9c023817b02ee05f403b811121d206dc30d83b1024603a416084210029011e34080c3011204b4923840906ca1d1c7ab80a11d62011c12a8a64800b439c0d6800b03161a9c00281ad001603043524005835a002c0c580af01461a940d6800b0d4e05a48ca80f30482106c062911b21fe04c4210800501f6044407c400588424654079826300b600140c180e3220d04c6131827502f243a2002c41b0aca12fc1548fbf000a4692057c1ad00161a9405786a6818b115422b80c4825b29ac5568ab10d6e260208dc11b22ad048e8b0811b85ce121c18b40ef821a0f2a03bc05500ee3e6407740a1931a19844c34015a48e02842bc84b70e8e1d247ab8f5f002a49d41ef8fa914ed00564c5801512e903ee07d80ef05a2044415d409f8342027c000c001038103de0d6818f001503c67c3817d1e260cbc79840e982463e1c091817d01d238a472b832f1cd503a60748f151d120cbc79d40e982623a0c760832f1db1032e114817d037503262a68c94818704cc7ed812c8183106c0d080f1234102865578aab03fa28ea017c4230e8e1d243988f5f1ede284c00eca0f0062266200ac03104760072005c015001600bc0014097847e43c2017c097005e028404582010af2439c0c980c28143439c04b802f0786024c0d180870e921d4c1be86b50402028429a819323ae260403c81cf062d028604b91ef005f00bc04590e7242d00be04989f5081a021c3a4837d005e028487a89ea814314d420683c3069a475c03c914b062d00be4ca90e7081a021c3a48f5f047619a428883c30126108c4f5835713e6032c20e834d071200bc34c80a300a636940f840978126025c12091730bae0e2407b40158016000c00a80a10182439c064808b081a10241008191155d03260d180870e921d4c1be86b5040208f47d581ef1426262c13389e281830f0c049838921ce475c90b80790116021c4fa89eb01c21d241be817513e6032416c923d0451028600a800b01260c54304853b0e6a475c0af8191037206f40b780e9014100560058003002a0302084cc79069232aa060c0c121ce030e12c90c91eb61d1c37f808b061e103490b86c3165903060e180870e921d4c7af86b523de27c44ca803113e9005687380030182096400a800b011643242048f5b0daa1bfc3d180c3230e2ca48a48b2e8187323c8a48c948183107c06080150b96063428882410016000c87383c3018606840e080d901c205544cc89a508120ac44cf40e193e227ac0a489f68187000c21180e103de030a070c9d501c227da061c3df132604244f240c180160e2400a86a50cd60f7467b808303320c0408f8e871cc639dc037914f056a0a5c08d40158016462420f82410712439c0cc811f012643c405081a104c238ec0e383190a52030c0a89045002a4022050c09307120f7467b80a301420c047378ea31cfa38d419e806e814342cc1028052801f0c040074095884e0cf410f401d944e0d5c507400b8126002c0018095003a03040ab802d012e3a447ad86ff032a02820abc097193a103412c90e7009a167a060c01d012a002c00180c104b2439c1f8859f081a102467c40c1818203de1209173083614c41ee831920fe0bec17c80f30c3a)) (q (ReplayFast.packedGroup 6 0x2f40ca8549004100960128037005e02cc0649217012606b44fa8b1502620d040c580ed150900de0129217006e02cc4f58123030e2dda01bc025242e27d40c38130804b00d400a8093035a1a541238607074a164c15683a9097a12c403a4015806a00940868037006a00540c780cc806f00dc021804d193207f4586404d881a044404387491ebe013407b8031031607ec54040f7831607ec51b404d881a021c3a48f5f0e8e3d6c026805b0062038a026c99501162b3a021c037004a010c64c89ed0612061c5bc40438472103404387490e9a3d7c3b78669030e010c4d589f10a22024c1a08551062e0a2c4f381f90dbd010e0c3808b03f606445244037806a00940868093035a27d464e83c3001a32ac0a283411702062c542818701da2c52012c035009a009490b8111087e1d247af80370e8627ac645808b001a2ddc0c3802e806f27d46498c9d006e003407b402581261a5412380250982010c09d89ec819300bc0598caa806b07dc0ff80350126032412390f101f627cc654813d162616dc0a58b7e819307dc0ff8035012603ec8f989f3195203240a5c1fb03162a0a09ec58f012504ee64c814516f104e625b81e5088504be7f282fb027500d60978139016608e409e81f7086e1034049865d192227cc7d282fb02962dfc01a8c3509ea49d436783b7079e3d7c1898c7682971034061813b18ed04f6097813903ee103464d89f301162dfc0068187195207f4589412f825e04e209dcf9507a60a2c292807e825f10341e883e120b503d600281fd15dd037e07a899080eb00ec09d812f149201d44bd402181be04f41778020827b07ac57a40df83d62752066c00f193a31fc0ca8b0d0cae2de44f680bb04b20ba43678f5f042e0674617814f019a3cf4645851101bd029e1a089cc80a716dc5704043821a091c8788079216a002c83785ab0712014c05380750085029e12390f1021a005c80490690a5241bc24781e70b7a405415181e080eb01d40f58ae10b6e2f6a03ac3df0b6e2bd2029c9eb022e09fa021c003004307ac5af400d802a0014029840d001a029c4e0400d8126107400a83c30846014c206843f0e923d7c3a38f5b004200140f78235247e44fc8e889bf0b5614441308043062e3cf418c89c705260ffc17c80750b16003434940a78116063c0014053804204d400a800513a22f7c91f8f5b0dfe063c0ca80030d862bc2010c01500a600140108be1002a103400281d7138100861e18423081a10fc3a38f5b000a48fc01089d280a70054002809300a627045f08bdf1d6e0c6c5ee4053802a00141e180930846014c18d89d1184e024491f81d7224a1b447ad83e70d621d1c1cb8323218d014e00a800500a60814612405381260054002825100a610240518eb71846025460240a393a2271c04ac53106c2169c1bf816880a700140eb813d139d00561e1809308460e240d68015081a08e404a843f0e923d7c33486670a220c5c79e80a70d3206540a78e99014607dc02981b31d35029e00a840d092207dc4f9808b031e2dfa04ac015081a02540c781f7029902561c483c3002a07542068423087e08e43a48f5f012612440eb81f713d627cc0ae818f012900560498015026a052c0c7819503ee2e044fa8b1504b2022c05d8e9107d6485c36780cd014d052e00a8135027307dc0ff8cae802b063c00a8093063604e400a8093063607dc5c0804513e9052621184b7081216cc30f918a802b005409b813983ee32ca09bc1f713ea3adc6574015812614c41b085a702d209ec2d5837f002a04dc0fb8c94826f07dc4f58eb71921033634c911f029e1814066855d1e7a0acc7b58136826b03ec0494133868232b2092c341024904c65c08643195504b619e83411715049619e8c74812b279c4d589f7012a27b2062c0c51865048e3218c8e815f02bc5ed411b9706190c656411387d2044a00ac3b90029009e1eb8026822710cc1c940a984a602a2066c45d0199002e0d6800a8223108c21489ec81ef03dc647410d848e161207bc0f7195503ee123857a81f3091c8348529057d03a61278233230e18f407486fe81ef0a6c18740f5939a07f44e840a7842e067461b4043814e199c28880430ab100be649802f161503ce5c180c318f503c612d85f881d33d6c7ab862081c73a445be40c9828a2dfa062d0db1871030e12c806d067a15d2060c643000502be86d8be0814b2c2c0768a7a814327344c884ad13a502561df8094813f32740188c9880ef3c9464c406f96220e8458b4001800245f2032c23b0c6d016e08b84eb13e100e60fe8c74805f07f46474027a2be180c143911d04e900760648c8e802b1024187834d0d79001600281ad030e002a009cee7218a46e4758400581ee024c04b807d21ce005488d823f002600140d6800b003a00bc206805b00ca0f7c12f81a120b209dc04f81c10296009c086901304523ebc04486a30bc2076c01c8133203203945634065802a439c04b801d005e103402d807d223608fc0098005035a002c032825f0342416413b809f0382052c013810d202608a47d780890d4617840ed8039026640640728a4507f62a1a032c40d0852019404384b7189d01963a387491eb63d7c0188afb247e2bd202dc1ef009a49d2017c01d012e01f48738015223608fc0098005241e00bc0d6800b04be068482c8277013e07040a58027021a) (ReplayFast.packedGroup 6 0x2d428b84648017000c0c7801d0026002c010802f195630dc10789f4805f00440418021000a091c017812f08c63f4c288803313aa27c412b8f2480670494010825d00660f3c7928c748067008422181eb0e8e41b41ef402f83d630ba00ec013004200744ea89f113d6045c2a68409094100760f58011185a102406240138016008400880830006004c00e8187005e32ac4fa80db18f204241e7801a805f465412383fd05a605a42e48fd300fe144429481db1ed6034401789ed04ba01da017c3d50bf60aac7ff401d801e004404180030d4a005c00a8cab13ea32bc64e812f0212141c9334015a32a072c0b280f920de41a40b4849b021e16ac1bf837b00fe010400a40178022020c1e883cf23d604bc63b40159e0239dc2e08e8700c200cc02381048027000c0358003000a0044041818700260f24647818b06820292009c0030022061c010842700260074922813880270044041802104ba001400184090026041c00b8b1115020b2c00a4017a1b60082005c021000607ac005818713aa3adc0eb8c35081200bc616400b801600840018017030e01ac017c0110106135401780db021100be2e481410249005e005835d004207ac1e18389000a003c008808300060594352813720de41a485a80f9048e00ec2d5849b021e4654878807f1f720dfc0208e771da217047808033090a07a2005c0210022002c4f58091003a4492005c389004200140088083000610240a4800b03ae27cc2d589f50b4e091c29b852921e207ec0ed801712f640248304021804200960c780028043008400881328043001400880830006061c05f8b17002b047c076400d812a00da005c07b0041000e00a800b000607dc4d5400b801a009400a800b012600bc4e08035081a0d6422d89cd139e0bcc07889c2806b002c00a802f138200341ae8025084e024c05189d1139a0e2c1198991040a470c4e7402f812600340128015005e08e400c81f7081a27cc70880f10f3e07144f3402f801a009400a81f7012627d404a8e11022e1e8c37e844307860f3c4f6812f13cd0036012801500160034206825b006a02cc017403580e6271a006c02504b60054005800d02e6271a006c093002200bc1e481f7001a038401b89f4805f07dc4f5400d801a07dc4f6400d802200341e181f701c1009600a800b0022274c0fb89f6802b024c0128035002a00f40018043025e07dc1aa8003074608e4206842916fe2dcc1ea83cf016a10fc288802f0e8d010e0128035002a103412e8447009500f600180b3008500560128035002a000c0fb8093007a012c0978b8116e6025409683cf00362df201ec003001a07dc0b584d4802b000c01e8014808707dc5bb401584ba010c0058093009600545d0803721b62e7200ac4290086012c001800b0126004425b81f70e8e00540278f5b006e038a025c00303ee2de2021c003088e00f60fb840916ed00d60128011000607dc5c14025808a0092017cf3d21b100960128035005e0034206800b0126004401e81f7182604bc0618bf0807b024c0088c9f025e03ca01ac045006900de2988361048e0c6c0b49173002e00f4841831d01ae035422f40358016024c0088025001a00bc01a809503ee309a01accb3193e14c41b0816902fe01647d9402f84b2002c008802f03ee039c604402f84b200440738c94804b002c0088025002232b42a8811b0682044a012c1f703b2308200cc40d084e021200ac003170202cc5bb4011800a00440c780190022003400a8003004a093401789d11392103411a8035139e02ac02589c6806b0054001802f00322744012824d025100be01280190022003400a802f005a30440f780b9179900be2148025049a00440068093002a00bc206811d03de303c5e5841d086e122c71c86150b0e01b40618317063241d45f6828f07fe0bec1db85fb075d00be0128019002a0814611402580320044006801513822f7c5eb840d011a0f441e48bdd01562f5200cc1350023001400a8025139a00540128093084a00bc01a8c1f046a103412784470032303460e80110a8a300a012c035004a00540c380df002a00d40128187005e0eb41a08205006e0ecc00a901701263044008863d0812301a01bc0f5184500d60498025002a00d401784c1040a307201ac025012613040178015006a08144e74035804a024c0c384c1005e0054127803515de08cc0e481ef068218f437f8703179610247ad876f180a43240318c0e806b0814017c01517b600940178bdf03fa061c570402f804a024c00a84c117ba081c0ee4025802a000c012800b005e273401a80c713a100d600a8003004a002c0178093049a00d44e783a91322029c11984251fb2043420489c6806b0814012402f8016024c00a8003004a00bc01b8035183e10340458c0d002207446014035806a009201bc01500060094005802f085209340ec8c1f023a3072017c00b004a0054001802f006a0b8c5764035802a0764001402f804a024c20d800b002a000c1d481d9183a0f4404c806d20ea10242c78c02804b005400180250126002c5ed89c1005e2f7c20680c0805f0ea40294025802a000c0058bdb13822f741e88144802b07dc00a402188120c3c1a683b907ed005601a8093002a0084008c603086e19741aa8fa507aa0eac17c82fb0c7e004403f84bb240643c2010c015006a009429786990172))) (q (q (ReplayFast.packedGroup 6 0x6410082a1007100ce11a823b00c500c600f80b503de004a00ec07f003a00c437f401d819a00743624031803a0f7c02f8088803b008c044807f049e018401890ad0066007404a923f071a3d6c10085e10dfe00ec0c8829500b61b0c01b401d803e012400e809b008a00da024c23f0342098471d8e390c2a122c08586a703be12f4024850d00aa046417e80f103810186312807680af439c01140498302042a021c2010025006600c81f70105003603180098012152400f8195001a1a9c02481870056010c2a881ef00fd010e2a883de805700ac01a400d8086008c0c8818700ee01a406f4009803e06540c880090d4e003406f80498086008c0ca8191030e189c0dd81591e7a031a015c1ef018900360c88023003e065400486a7030e010c34381af01bd00260218023047a06540c38009005601240d082610c4e448c0ac80fd001901260c880de8057061c0ca8191018d0026011823d003e06540c8818702a63ca473d8e8d1cd6031c030802b0602051c878806705761b041928f1b201a015c7758ead024e0024026804b005a011a021c01f032a06440c380e30ada1a8c06e8e8d1cd6010c0938eeb201a0122021c04b00a6011c01d8043064e050a063c01f00e20804026805300760e7401e4087803e00bc06380cc80e3012c03f8087002600d4038808c81e703cc164810101fd004611a801081e70b2407982cf056e3952079ce4b05863bc206dc0db006a0964046407180e20212063c0c7073a034a06ec6a301c615b479440cd803e0332064c57301c2150c19f8f2681473c741638e5c8117007c039407780ee081406e808b00fe02340c88063031616dc01a408b832e037203bc0dd032e00c403d81f700ee037400f80c903220164045824f24de104487380a281e3039413740ed9d22034a074c0c303da00f2073ce910069000e001910c81c7000c8d940238006008a00fc003003d038600190f681bf000c8a040dd800644ea06dc00321d9035e0018ad481ab000c4da40d380062eca066c0031a4103260018d24818f000c67140c580062da2061c003188903060018c3a817f000c61840b58006318a059c003197d02be0018ccc8157000c50640a780063232052c0031735028e0018cfe8143000c680409f8006331204cc003192d02560018d0c8127000c4fe409180062772046c00313dd022e0018a208113000c50f4087800622fa042c0031901020e0018c7280ff000c650407b8006328a03bc003182d01d60018afc80e7000c59f406f80062672035c003163d018e0018b0e80b7000c59d405980062cf2029c003149d013e0018a3e809b000c4c2404b800629fa023c003157d010e0018ac08083000c554403d80062a7201dc003157500e60018a8e806f000c5d7403580062dea019c00319f900c60018d1e805f000c51140258006331a010c003194d00760018d228037000c664401980062fa200bc003171100560018b188027000c6524011868a1d3a007c0031daa2d02006cf3d0d1d002e0018b7b01a627ba002c41124dd000e001801101060014005800d0032003c1e183d1079e004c00d801d081a00840c4801701d20052010c011010600140058019001e0f0c1e78003001a0f44009801b003a1034128802f002a49bc606812f17d50076608812f17dd006e0c38095002a006c09784ad17d5006e5f38161181d0056574812f15c5004e609812f17e1003e012800d0026003c0058005002a007420684ad183d00560178013001e0034005800515da0a0c5784013800a0044005800d001e309c11a840d0a8e274a007c019001a00440418003001600140c380950142004c00c8003000a002c006800f003a062c10080dc801f00440418187001e00540f78ade802b02540c38aed04a2091c00880150d4a074c7e940138032000c0088083012a061c006800b000a003c57989d3039207bc37f8bcf1eb600547a5923f0d4a02240098c128033003400580050022000c00c83c91812271c00d803121b6300c0c480e915cd006e005800500320f240088083181218cc006831b0042006a018c409081a301a00cc003031e000c0c3800d0016001400c801b003a1024010c4ad1805007600682330571006e0018187001a002c0028ae7036a2bb200cc01113a606140b38c08801b002c00280110106007400d800b000a00345ef840d00222f842138003003210fa00ec00b000a00345ef801117c2109c0018bd5096e00663a48f5f030e2b84018818f17b5003600580050022020c006840917aa006400dc3c3079e2f5c0978bd0803300140058011010600342048bd5012a2f6c4e0800317c200642e4814117a20d2400d40198022020c04a800f0d4a0054231400d800a002c008808313822f840eb8bd7001a02ba00bc01101060f441e789cf05e6270a005c1f70015004e1ea812f0c163ffc8158f971d7242c479e400b8006063c00582390042006405986630022020c009801d079e005c01780db00722c1a017c1870005005e00580b3047200842138c8f002e118200ec021001602cc00c82390026103433184270022020c001843f016a1d1c3a48f5b1eae3d7c33385ab002e0504092801d005e061c03784eb07be13d44f8402f80221a8c0c39197013e2c3200ec00b081a008421381d70006016c0c38994802f002c0598003191e145c0c38b0a8027000c6548c91002e) (ReplayFast.packedGroup 5 0x3b4007c01f0031002e00586d7001e0074015818f0029002e0158009001e0074019818f004e104432b87990e2219a403d8511083a023418c80e7001602ec17a84330d9e003401286a88057003c00e8197031e00ac100802d009900ae02982010069003e01384110046002488d8097006601f40158037001e018c01a8517031610cc334804b0f1a081c7ad8f5700f63f847d480bf004203bc114400f8822093c00781a7080100ae019802b0cd2145c031802d00dd003e208824f240a081493786ff00b2035c7ab81ef001e032c03a4037811a03540c58201009900ae3cc86b50f1a3d6c0b28fab0029009e00f80270316015c05080a5014e00b40554029800649ba013c02321ce029c1008040804b0d3404c401b8dde01b405440198316009200ac0e7011900360068022802300740e680e1092602ba006c011003603ac006801f0092000c04b80188023006c075801d001a007c8af84370c06009c1438009002a06c42a48275225a0044012c043008d00460088025012e01aa012c011004a025c057402588220cfc032401b81d6007400f84370c06004c00d8027050e002400a81b10a92018c019833f014e145c208876c803700d4006801f011a02ec12c823f012e02140388191002f007c009865700c600cc1dd813f0f1a04ac88c86c8801b005c1eb8103003a009c00f8049003602fc046808f006a023406d806d007e1b4c37884b30019006e00f802b03de02d4016809080330074043839503de030a00bc017050e05f400b82290316037a00bc0250d32006421b86030cba45ec20e80370052457c08a82f9002e0aac068838301ca006a00bcfbd0c9219149178557002d00a600c808122f6009434c801f086e180c3498fef1fe20c5c0048028806f107432e82bb05f6045200cc0250d32180c00c80511cfe005400e833f003e00242a180e11df63c8416a8e5c8033009434c801d002a0cfc00f8649009200dc2548018806f007c06f81910a8603840518f0c804b009473382190442419405e915f0c0600dc32684df0932005201bc015003e191c25886f9243230f4068850b0aba007427c819f22ea0322012c0bd002a007c30181030ca6193c00e84b109be0bf402e8505095200241f98f490191006e00481988033006405b80ac803339640588e32802f0bb407980158106007c0128093049e005404f90c904023d6c01c86ff0316005a00ac0370032006c00a80b900ed005600a80b306aa006400d80370c2a10dc2458e39003e1a9c25383d5013a11f200ac0370032006c049824f003e00942088077017200749378009002900de0f780c0802f3eac00b4019812607bc0608045002e)) (q (ReplayFast.packedGroup 4 0x1c171802e8003009c2088005000e002c1ae801f0012003400e80e100221e5437680770052008c0018005000e08cc0d0825f047e0002006c18f032e002c00380050402014c067803c800f001400580270012022c0358411000e00740cb8201009d001e045851500de093c20040058012018c00f80130012002c00f800501c2009c208823b0cd21e5437685430046000c0d08007006a062c12f823f0032000682c82770001001e04680090016007c00280e1000e009a002c00b003e00240cb818f00260214031804b006a0eec09f878d02561bbc0468259027e048401240038006023400181ef0121000e0048023004e002c00a80030036003400f800503de02d2002c01d04b20012006c01f01c2007409f82590176004c04286570822056c11d8669025600843c6879301b21b24395819b047e01dc00b81c1001a01e42d5906b0131006e00a80030016065c018802b010a02fc02583bb00361e32015c031019e03a2012c06d02d9000e0018197031e014c01a81ed0189000e00a8027003e007406f818b01a600d400180048033012c00e835d00f61a9c2d784d11e86466479b40158012018c03a8015003a065c0f6804e802b00240458063049e002c1ca806a800f0074208823b000e19a2005c009003e002c0398013046600bc90286ff1eb6) (ReplayFast.packedGroup 0 0x1001e001400f800101a6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28863 : (runProg 6 (evenMask 217) (s28863,get4 s28863 0) p28863).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4453 := (m.poolC true [25, 55] [16] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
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
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [63] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6289 := (m.poolC false [10, 63] [12] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6649 := (m.poolC false [43, 63] [12] 0 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 63] [12] 0 0 (by decide))
  have Z6687 := (m.poolC false [53, 63] [60] 0 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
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
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h12 h14 h28 h39 h64 h72 h76 h78 h80 h88 h103
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u71 := (R u88 (R u80 (R u72 Z387 72) 80) 88)
  have u70 := (R u88 (R u80 (R u72 Z393 72) 80) 88)
  have u68 := (R u88 (R u80 (R u72 Z396 72) 80) 88)
  have u104 := (R u88 (R u80 (R u72 Z399 72) 80) 88)
  have u16 := (R u80 Z777 80)
  have u79 := (R u80 (R u78 (R u72 Z805 72) 78) 80)
  have u96 := (R u80 (R u78 (R u72 Z817 72) 78) 80)
  have u112 := (R u80 (R u78 (R u72 Z818 72) 78) 80)
  have u24 := (R u88 Z1201 88)
  have u92 := (R u28 Z1413 28)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s28863 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4288,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u28 (R u12 Z1430 12) 28),(R Z5279 u79 79),(R u28 (R u12 Z1430 12) 28),(R u28 (R u12 Z1430 12) 28)⟩,⟨(R u109 Z2323 109),Z5632,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3030,(R Z6649 u64 64),Z3030,Z3030⟩⟩,⟨⟨(R u78 Z502 78),(R Z4452 u112 112),(R u78 Z502 78),(R u78 Z502 78)⟩,⟨Z1730,(R Z5369 u96 96),Z1730,Z1730⟩,⟨(R u49 Z2530 49),(R (R Z5720 u96 96) u112 112),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3237,(R Z7089 u71 71),Z3237,Z3237⟩⟩,⟨⟨Z959,Z4600,Z959,Z959⟩,⟨Z1924,Z5451,Z1924,Z1924⟩,⟨Z2681,(R Z5845 u112 112),Z2681,Z2681⟩,⟨Z3615,(R Z7753 u64 64),Z3615,Z3615⟩⟩,⟨⟨Z1187,(R Z5201 u79 79),Z1187,Z1187⟩,⟨Z2183,(R Z5540 u96 96),Z2183,Z2183⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z6204 u104 104),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩,Z3855⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4336,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u93 Z1489 93),(R (R Z5304 u79 79) u112 112),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2382,Z5649,Z2382,Z2382⟩,⟨Z3050,(R Z6712 u64 64),Z3050,Z3050⟩⟩,⟨⟨(R (R Z560 u76 76) u79 79),(R Z4496 u112 112),(R (R Z560 u76 76) u79 79),(R (R Z560 u76 76) u79 79)⟩,⟨(R u39 Z1770 39),Z5387,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2578 49),(R (R Z5743 u96 96) u112 112),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨(R (R Z3313 u96 96) u112 112),Z7365,(R (R Z3313 u96 96) u112 112),(R (R Z3313 u96 96) u112 112)⟩⟩,⟨⟨(R u28 Z991 28),Z4663,(R u28 Z991 28),(R u28 Z991 28)⟩,⟨(R u39 Z1982 39),Z5478,(R u39 Z1982 39),(R u39 Z1982 39)⟩,⟨Z2755,(R Z5864 u112 112),Z2755,Z2755⟩,⟨Z3682,(R Z7803 u104 104),Z3682,Z3682⟩⟩,⟨⟨(R u93 Z1281 93),(R Z5219 u79 79),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2223,Z5570,Z2223,Z2223⟩,⟨(R u113 Z2921 113),Z6284,(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3884⟩⟩,⟨⟨⟨Z88,Z4374,Z88,Z88⟩,⟨(R u93 Z1533 93),Z5323,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z5673,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3086,(R Z6812 u68 68),Z3086,Z3086⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4534 u96 96) u112 112),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1824,(R Z5411 u112 112),Z1824,Z1824⟩,⟨(R u113 Z2616 113),Z5770,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3372,(R Z7538 u64 64),Z3372,Z3372⟩⟩,⟨⟨(R u29 Z1056 29),Z4692,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u39 Z2038 39),(R Z5502 u112 112),(R u39 Z2038 39),(R u39 Z2038 39)⟩,⟨Z2783,(R (R Z6000 u68 68) u104 104),Z2783,Z2783⟩,⟨Z3739,Z7846,Z3739,Z3739⟩⟩,⟨⟨(R Z1355 u92 92),(R (R Z5236 u79 79) u96 96),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2248,(R Z5587 u96 96),Z2248,Z2248⟩,⟨Z2976,Z6536,Z2976,Z2976⟩,(R (R Z4210 u79 79) u96 96)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4414,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1592 93),Z5349,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2513 113),(R Z5699 u112 112),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R (R Z6862 u64 64) u68 68) u104 104),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z920,(R Z4552 u96 96),Z920,Z920⟩,⟨Z1846,(R Z5432 u96 96),Z1846,Z1846⟩,⟨Z2659,(R Z5808 u112 112),Z2659,Z2659⟩,⟨Z3500,Z7615,Z3500,Z3500⟩⟩,⟨⟨Z1139,Z4718,Z1139,Z1139⟩,⟨Z2145,Z5522,Z2145,Z2145⟩,⟨Z2822,(R Z6088 u70 70),Z2822,Z2822⟩,Z3799⟩,⟨⟨(R Z1410 u92 92),(R Z5255 u79 79),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R (R Z2293 u76 76) u112 112),(R Z5607 u96 96),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨Z2999,Z6588,Z2999,Z2999⟩,(R Z4242 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4296 u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u29 Z1468 29),(R Z5284 u79 79),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2330 45),Z5637,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3034,Z6668,Z3034,Z3034⟩⟩,⟨⟨Z512,Z4456,Z512,Z512⟩,⟨Z1737,Z5373,Z1737,Z1737⟩,⟨(R u113 Z2550 113),(R Z5724 u96 96),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3246,(R (R Z7162 u64 64) u71 71),Z3246,Z3246⟩⟩,⟨⟨Z970,Z4608,Z970,Z970⟩,⟨Z1943,(R Z5455 u96 96),Z1943,Z1943⟩,⟨(R u113 Z2714 113),Z5851,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3620,(R Z7769 u104 104),Z3620,Z3620⟩⟩,⟨⟨(R u88 Z1231 88),(R Z5205 u79 79),(R u88 Z1231 88),(R u88 Z1231 88)⟩,⟨Z2189,(R Z5546 u112 112),Z2189,Z2189⟩,⟨(R u88 Z2870 88),Z6220,(R u88 Z2870 88),(R u88 Z2870 88)⟩,Z3866⟩⟩,⟨⟨⟨Z35,Z4348,Z35,Z35⟩,⟨(R u93 Z1495 93),(R Z5308 u79 79),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2386 45),(R Z5653 u96 96),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u28 Z3056 28),(R (R (R Z6747 u64 64) u68 68) u71 71),(R u28 Z3056 28),(R u28 Z3056 28)⟩⟩,⟨⟨(R u12 Z567 12),Z4506,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1801,(R Z5398 u112 112),Z1801,Z1801⟩,⟨(R u49 Z2588 49),(R Z5747 u96 96),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3317,Z7390,Z3317,Z3317⟩⟩,⟨⟨(R u28 Z998 28),Z4671,(R u28 Z998 28),(R u28 Z998 28)⟩,⟨(R u39 Z1987 39),Z5490,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨Z2768,Z5872,Z2768,Z2768⟩,⟨Z3708,(R (R Z7814 u64 64) u104 104),Z3708,Z3708⟩⟩,⟨⟨(R u93 Z1293 93),(R Z5223 u79 79),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2235,Z5574,Z2235,Z2235⟩,⟨Z2942,(R Z6372 u104 104),Z2942,Z2942⟩,Z3962⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4386,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1553,(R Z5329 u96 96),Z1553,Z1553⟩,⟨(R u49 Z2492 49),Z5677,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3095,(R Z6841 u68 68),Z3095,Z3095⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4538 u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1828,Z5417,Z1828,Z1828⟩,⟨Z2640,(R Z5782 u112 112),Z2640,Z2640⟩,⟨Z3430,(R Z7542 u104 104),Z3430,Z3430⟩⟩,⟨⟨(R u93 Z1077 93),(R Z4699 u112 112),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2047,Z5509,Z2047,Z2047⟩,⟨Z2787,(R Z6012 u68 68),Z2787,Z2787⟩,Z3759⟩,⟨⟨(R Z1359 u92 92),(R Z5241 u79 79),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u12 Z2255 12),Z5594,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z2984,Z6548,Z2984,Z2984⟩,(R Z4220 u79 79)⟩⟩,⟨⟨⟨(R u39 Z315 39),Z4420,(R u39 Z315 39),(R u39 Z315 39)⟩,⟨Z1659,Z5354,Z1659,Z1659⟩,⟨(R u113 Z2517 113),Z5703,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R Z3182 u64 64),(R (R Z6877 u64 64) u68 68),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z929,Z4568,Z929,Z929⟩,⟨(R Z1865 u104 104),Z5437,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2668,Z5812,Z2668,Z2668⟩,⟨Z3506,(R Z7626 u64 64),Z3506,Z3506⟩⟩,⟨⟨Z1166,Z4724,Z1166,Z1166⟩,⟨Z2157,(R Z5527 u112 112),Z2157,Z2157⟩,⟨Z2835,(R Z6132 u71 71),Z2835,Z2835⟩,Z3823⟩,⟨⟨(R u28 Z1415 28),(R (R Z5259 u79 79) u96 96),(R u28 Z1415 28),(R u28 Z1415 28)⟩,⟨(R u45 Z2299 45),(R Z5612 u112 112),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3006,(R Z6604 u104 104),Z3006,Z3006⟩,(R Z4247 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4304,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u29 Z1474 29),(R Z5295 u79 79),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2335 45),Z5641,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3042,Z6684,Z3042,Z3042⟩⟩,⟨⟨(R u12 Z519 12),Z4467,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨Z1753,Z5378,Z1753,Z1753⟩,⟨(R u113 Z2554 113),(R Z5735 u96 96),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3261,(R Z7207 u104 104),Z3261,Z3261⟩⟩,⟨⟨Z981,Z4619,Z981,Z981⟩,⟨Z1967,(R Z5460 u96 96),Z1967,Z1967⟩,⟨Z2734,(R Z5856 u112 112),Z2734,Z2734⟩,⟨Z3639,Z7776,Z3639,Z3639⟩⟩,⟨⟨(R u88 (R u72 Z1239 72) 88),(R Z5209 u79 79),(R u88 (R u72 Z1239 72) 88),(R u88 (R u72 Z1239 72) 88)⟩,⟨Z2203,Z5555,Z2203,Z2203⟩,⟨Z2877,Z6244,Z2877,Z2877⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4356,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u29 Z1501 29),(R Z5312 u79 79),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R (R Z5658 u96 96) u112 112),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨(R u28 Z3067 28),(R Z6770 u68 68),(R u28 Z3067 28),(R u28 Z3067 28)⟩⟩,⟨⟨(R u28 (R u12 Z575 12) 28),(R Z4516 u96 96),(R u28 (R u12 Z575 12) 28),(R u28 (R u12 Z575 12) 28)⟩,⟨Z1815,Z5402,Z1815,Z1815⟩,⟨(R u113 Z2602 113),(R Z5751 u96 96),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3333,Z7495,Z3333,Z3333⟩⟩,⟨⟨Z1005,Z4679,Z1005,Z1005⟩,⟨(R u39 Z1998 39),(R Z5494 u112 112),(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨Z2774,(R (R Z5960 u68 68) u71 71),Z2774,Z2774⟩,⟨Z3716,(R Z7829 u64 64),Z3716,Z3716⟩⟩,⟨⟨(R u28 Z1321 28),(R Z5228 u79 79),(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨Z2239,(R Z5578 u112 112),Z2239,Z2239⟩,⟨Z2959,Z6424,Z2959,Z2959⟩,(R Z4196 u79 79)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4403 u112 112),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u29 Z1557 29),Z5336,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2502 49),Z5689,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨(R Z3102 u92 92),(R (R Z6848 u68 68) u104 104),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4543 u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1832,Z5424,Z1832,Z1832⟩,⟨Z2646,Z5799,Z2646,Z2646⟩,⟨Z3463,(R Z7551 u64 64),Z3463,Z3463⟩⟩,⟨⟨Z1091,(R Z4704 u112 112),Z1091,Z1091⟩,⟨(R u45 Z2095 45),Z5514,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u39 Z2797 39),(R (R Z6028 u64 64) u68 68),(R u39 Z2797 39),(R u39 Z2797 39)⟩,Z3763⟩,⟨⟨(R u28 Z1370 28),(R Z5245 u79 79),(R u28 Z1370 28),(R u28 Z1370 28)⟩,⟨(R u12 Z2261 12),(R Z5598 u96 96),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z2988,(R Z6565 u64 64),Z2988,Z2988⟩,(R Z4231 u79 79)⟩⟩,⟨⟨⟨(R u1 Z421 1),Z4435,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5359,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2521 113),(R Z5711 u96 96),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3206,(R (R Z6951 u70 70) u104 104),Z3206,Z3206⟩⟩,⟨⟨Z933,Z4579,Z933,Z933⟩,⟨(R (R Z1869 u68 68) u104 104),Z5441,(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,⟨Z2673,Z5816,Z2673,Z2673⟩,⟨Z3540,Z7735,Z3540,Z3540⟩⟩,⟨⟨(R Z1171 u24 24),Z4731,(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z2161,Z5531,Z2161,Z2161⟩,⟨(R Z2839 u103 103),(R Z6148 u71 71),(R Z2839 u103 103),(R Z2839 u103 103)⟩,Z3830⟩,⟨⟨(R u28 (R u12 Z1421 12) 28),(R (R Z5264 u79 79) u96 96),(R u28 (R u12 Z1421 12) 28),(R u28 (R u12 Z1421 12) 28)⟩,⟨(R u109 Z2313 109),Z5616,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3016,(R Z6620 u104 104),Z3016,Z3016⟩,(R Z4252 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4326 u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u93 Z1484 93),(R Z5300 u79 79),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z5645 u112 112),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3046,Z6696,Z3046,Z3046⟩⟩,⟨⟨Z538,(R Z4472 u96 96),Z538,Z538⟩,⟨Z1761,Z5383,Z1761,Z1761⟩,⟨(R u113 Z2558 113),(R Z5739 u96 96),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3295,(R Z7312 u104 104),Z3295,Z3295⟩⟩,⟨⟨Z985,(R Z4655 u112 112),Z985,Z985⟩,⟨(R (R Z1974 u70 70) u104 104),(R Z5468 u112 112),(R (R Z1974 u70 70) u104 104),(R (R Z1974 u70 70) u104 104)⟩,⟨Z2750,Z5860,Z2750,Z2750⟩,⟨Z3652,(R Z7790 u64 64),Z3652,Z3652⟩⟩,⟨⟨(R (R u88 Z1249 88) u96 96),(R Z5215 u79 79),(R (R u88 Z1249 88) u96 96),(R (R u88 Z1249 88) u96 96)⟩,⟨Z2212,Z5566,Z2212,Z2212⟩,⟨Z2893,Z6268,Z2893,Z2893⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4364,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u29 Z1507 29),Z5317,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R (R Z2433 u79 79) u103 103) u112 112),(R Z5662 u96 96),(R (R (R Z2433 u79 79) u103 103) u112 112),(R (R (R Z2433 u79 79) u103 103) u112 112)⟩,⟨Z3080,(R (R Z6798 u68 68) u104 104),Z3080,Z3080⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R Z4528 u96 96),(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨Z1820,Z5407,Z1820,Z1820⟩,⟨(R u113 Z2612 113),Z5758,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3352,Z7525,Z3352,Z3352⟩⟩,⟨⟨(R u88 Z1028 88),Z4686,(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R u39 Z2032 39),Z5498,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨Z2778,(R Z5989 u68 68),Z2778,Z2778⟩,⟨Z3724,Z7838,Z3724,Z3724⟩⟩,⟨⟨Z1343,(R Z5232 u79 79),Z1343,Z1343⟩,⟨Z2243,Z5582,Z2243,Z2243⟩,⟨Z2970,Z6440,Z2970,Z2970⟩,(R Z4203 u79 79)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4408,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u29 Z1567 29),Z5342,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2509 113),Z5695,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z6856 u68 68) u104 104),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z883,(R Z4547 u96 96),Z883,Z883⟩,⟨Z1836,Z5428,Z1836,Z1836⟩,⟨Z2651,Z5804,Z2651,Z2651⟩,⟨Z3489,(R Z7563 u64 64),Z3489,Z3489⟩⟩,⟨⟨(R u88 Z1125 88),Z4712,(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨(R u109 Z2121 109),Z5518,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u39 Z2804 39),(R (R Z6072 u70 70) u104 104),(R u39 Z2804 39),(R u39 Z2804 39)⟩,Z3771⟩,⟨⟨Z1406,(R Z5251 u79 79),Z1406,Z1406⟩,⟨Z2282,(R (R Z5603 u96 96) u112 112),Z2282,Z2282⟩,⟨Z2993,(R Z6572 u104 104),Z2993,Z2993⟩,(R (R Z4236 u79 79) u112 112)⟩⟩,⟨⟨⟨Z459,Z4447,Z459,Z459⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5363 u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2525 49),(R Z5715 u96 96),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3211,(R Z7029 u70 70),Z3211,Z3211⟩⟩,⟨⟨Z942,Z4588,Z942,Z942⟩,⟨(R u109 Z1905 109),Z5447,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2677,Z5841,Z2677,Z2677⟩,⟨Z3589,(R Z7742 u104 104),Z3589,Z3589⟩⟩,⟨⟨(R u88 Z1178 88),(R Z5196 u79 79),(R u88 Z1178 88),(R u88 Z1178 88)⟩,⟨Z2177,(R Z5536 u96 96),Z2177,Z2177⟩,⟨Z2846,(R (R Z6168 u64 64) u71 71),Z2846,Z2846⟩,Z3849⟩,⟨⟨(R u28 Z1426 28),(R Z5268 u79 79),(R u28 Z1426 28),(R u28 Z1426 28)⟩,⟨(R u109 Z2318 109),Z5621,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3023,Z6636,Z3023,Z3023⟩,(R Z4272 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4292,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u28 Z1431 28),(R Z5281 u79 79),(R u28 Z1431 28),(R u28 Z1431 28)⟩,⟨(R u109 Z2325 109),Z5634,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3031,Z6656,Z3031,Z3031⟩⟩,⟨⟨(R u78 Z503 78),Z4453,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1734,(R Z5370 u96 96),Z1734,Z1734⟩,⟨(R u49 Z2531 49),(R Z5721 u96 96),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3242,(R (R Z7094 u64 64) u71 71),Z3242,Z3242⟩⟩,⟨⟨Z960,(R Z4602 u112 112),Z960,Z960⟩,⟨Z1936,Z5452,Z1936,Z1936⟩,⟨(R u49 Z2682 49),Z5848,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3617,(R Z7758 u64 64),Z3617,Z3617⟩⟩,⟨⟨(R Z1200 u71 71),(R Z5202 u79 79),(R Z1200 u71 71),(R Z1200 u71 71)⟩,⟨Z2184,(R Z5541 u96 96),Z2184,Z2184⟩,⟨(R (R Z2866 u24 24) u64 64),Z6208,(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩,Z3856⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4342,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u93 Z1490 93),(R (R Z5305 u79 79) u112 112),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2383 45),Z5650,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3051,(R (R Z6726 u68 68) u70 70),Z3051,Z3051⟩⟩,⟨⟨(R (R Z561 u76 76) u79 79),Z4500,(R (R Z561 u76 76) u79 79),(R (R Z561 u76 76) u79 79)⟩,⟨Z1789,Z5388,Z1789,Z1789⟩,⟨(R u49 Z2579 49),(R (R Z5744 u96 96) u112 112),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨(R (R Z3314 u96 96) u112 112),(R Z7370 u104 104),(R (R Z3314 u96 96) u112 112),(R (R Z3314 u96 96) u112 112)⟩⟩,⟨⟨Z992,Z4664,Z992,Z992⟩,⟨(R u39 Z1983 39),Z5480,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨Z2757,(R Z5865 u112 112),Z2757,Z2757⟩,⟨Z3684,(R (R Z7807 u64 64) u104 104),Z3684,Z3684⟩⟩,⟨⟨(R u93 Z1286 93),(R Z5220 u79 79),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2224,Z5571,Z2224,Z2224⟩,⟨(R u113 Z2927 113),Z6288,(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4377 u96 96),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 (R u78 Z1534 78) 93),Z5325,(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨(R (R Z2460 u16 16) u64 64),Z5674,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3089,(R (R Z6817 u64 64) u68 68),Z3089,Z3089⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4535 u96 96) u112 112),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1825,Z5412,Z1825,Z1825⟩,⟨(R u113 Z2617 113),Z5771,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3373,(R Z7539 u104 104),Z3373,Z3373⟩⟩,⟨⟨(R u29 Z1057 29),(R Z4694 u112 112),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z2041,Z5506,Z2041,Z2041⟩,⟨Z2784,(R Z6001 u68 68),Z2784,Z2784⟩,⟨Z3741,(R Z7847 u64 64),Z3741,Z3741⟩⟩,⟨⟨(R Z1356 u92 92),(R Z5237 u79 79),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u12 Z2249 12),Z5588,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z2978,(R Z6537 u104 104),Z2978,Z2978⟩,(R (R Z4211 u79 79) u96 96)⟩⟩,⟨⟨⟨(R (R (R Z244 u70 70) u71 71) u77 77),Z4415,(R (R (R Z244 u70 70) u71 71) u77 77),(R (R (R Z244 u70 70) u71 71) u77 77)⟩,⟨(R u93 Z1594 93),Z5350,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2514 113),(R Z5700 u112 112),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3158,(R (R Z6868 u64 64) u68 68),Z3158,Z3158⟩⟩,⟨⟨Z922,Z4556,Z922,Z922⟩,⟨Z1847,Z5433,Z1847,Z1847⟩,⟨Z2660,(R Z5809 u112 112),Z2660,Z2660⟩,⟨Z3501,(R Z7617 u64 64),Z3501,Z3501⟩⟩,⟨⟨(R Z1146 u70 70),Z4719,(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z2150,Z5523,Z2150,Z2150⟩,⟨Z2828,(R Z6092 u70 70),Z2828,Z2828⟩,Z3800⟩,⟨⟨(R Z1411 u92 92),(R Z5256 u79 79),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R (R Z2294 u76 76) u112 112),Z5608,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z3000,Z6592,Z3000,Z3000⟩,(R Z4243 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4298,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u29 Z1470 29),(R Z5292 u79 79),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2331 45),(R Z5638 u112 112),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3035,(R Z6672 u64 64),Z3035,Z3035⟩⟩,⟨⟨(R u12 Z513 12),Z4459,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨Z1749,Z5375,Z1749,Z1749⟩,⟨(R u113 Z2551 113),(R Z5732 u96 96),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3258,(R Z7165 u71 71),Z3258,Z3258⟩⟩,⟨⟨Z971,Z4612,Z971,Z971⟩,⟨Z1945,(R Z5457 u96 96),Z1945,Z1945⟩,⟨(R u113 Z2719 113),Z5852,(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3632,(R Z7770 u104 104),Z3632,Z3632⟩⟩,⟨⟨(R u88 (R u72 Z1233 72) 88),(R Z5206 u79 79),(R u88 (R u72 Z1233 72) 88),(R u88 (R u72 Z1233 72) 88)⟩,⟨Z2197,Z5547,Z2197,Z2197⟩,⟨Z2871,Z6224,Z2871,Z2871⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4350 u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 Z1497 93),(R Z5309 u79 79),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R Z5654 u96 96),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨(R u28 Z3061 28),(R Z6755 u68 68),(R u28 Z3061 28),(R u28 Z3061 28)⟩⟩,⟨⟨(R u28 (R u12 Z568 12) 28),Z4508,(R u28 (R u12 Z568 12) 28),(R u28 (R u12 Z568 12) 28)⟩,⟨Z1811,Z5399,Z1811,Z1811⟩,⟨(R u49 Z2589 49),(R Z5748 u96 96),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3318,(R Z7391 u64 64),Z3318,Z3318⟩⟩,⟨⟨Z999,Z4672,Z999,Z999⟩,⟨(R u39 Z1990 39),Z5491,(R u39 Z1990 39),(R u39 Z1990 39)⟩,⟨Z2769,Z5942,Z2769,Z2769⟩,⟨Z3710,(R Z7822 u64 64),Z3710,Z3710⟩⟩,⟨⟨Z1304,(R (R Z5224 u79 79) u96 96),Z1304,Z1304⟩,⟨Z2236,Z5575,Z2236,Z2236⟩,⟨Z2946,Z6412,Z2946,Z2946⟩,(R Z4190 u79 79)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4388,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u29 Z1554 29),Z5333,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2493 49),Z5678,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3099,(R Z6842 u68 68),Z3099,Z3099⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4539 u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1829,Z5418,Z1829,Z1829⟩,⟨Z2642,Z5796,Z2642,Z2642⟩,⟨Z3434,(R Z7543 u104 104),Z3434,Z3434⟩⟩,⟨⟨(R u93 Z1082 93),(R Z4700 u112 112),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2083,(R Z5510 u96 96),Z2083,Z2083⟩,⟨(R u39 Z2793 39),(R Z6016 u68 68),(R u39 Z2793 39),(R u39 Z2793 39)⟩,Z3760⟩,⟨⟨Z1360,(R (R Z5242 u79 79) u112 112),Z1360,Z1360⟩,⟨(R u12 Z2257 12),Z5595,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z2985,Z6552,Z2985,Z2985⟩,(R Z4226 u79 79)⟩⟩,⟨⟨⟨(R u39 Z318 39),(R Z4428 u96 96),(R u39 Z318 39),(R u39 Z318 39)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5356,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2518 113),Z5704,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3183,(R (R Z6880 u64 64) u68 68),Z3183,Z3183⟩⟩,⟨⟨Z930,(R Z4571 u112 112),Z930,Z930⟩,⟨(R (R Z1866 u68 68) u104 104),(R Z5438 u112 112),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨Z2669,Z5813,Z2669,Z2669⟩,⟨Z3528,(R Z7629 u64 64),Z3528,Z3528⟩⟩,⟨⟨Z1167,Z4726,Z1167,Z1167⟩,⟨Z2158,Z5528,Z2158,Z2158⟩,⟨(R Z2836 u103 103),(R Z6136 u71 71),(R Z2836 u103 103),(R Z2836 u103 103)⟩,Z3826⟩,⟨⟨(R u28 (R u12 Z1416 12) 28),(R (R Z5261 u79 79) u96 96),(R u28 (R u12 Z1416 12) 28),(R u28 (R u12 Z1416 12) 28)⟩,⟨(R u45 Z2300 45),Z5613,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3009,(R Z6608 u104 104),Z3009,Z3009⟩,(R Z4248 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4310,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u29 Z1475 29),(R Z5296 u79 79),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2337 45),Z5642,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3043,(R Z6685 u64 64),Z3043,Z3043⟩⟩,⟨⟨(R u12 Z522 12),Z4468,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1755,Z5379,Z1755,Z1755⟩,⟨(R u113 Z2555 113),(R Z5736 u96 96),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3263,(R Z7257 u104 104),Z3263,Z3263⟩⟩,⟨⟨Z982,Z4620,Z982,Z982⟩,⟨(R Z1971 u104 104),(R Z5461 u96 96),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2742,Z5857,Z2742,Z2742⟩,⟨Z3642,(R Z7781 u64 64),Z3642,Z3642⟩⟩,⟨⟨(R u88 Z1240 88),(R Z5210 u79 79),(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨Z2204,Z5556,Z2204,Z2204⟩,⟨(R u88 Z2881 88),Z6256,(R u88 Z2881 88),(R u88 Z2881 88)⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4360,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u29 Z1502 29),Z5313,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 (R u39 Z2397 39) 45),(R Z5659 u96 96),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨(R u28 Z3068 28),(R (R Z6771 u68 68) u104 104),(R u28 Z3068 28),(R u28 Z3068 28)⟩⟩,⟨⟨(R u28 (R u12 Z579 12) 28),(R Z4519 u96 96),(R u28 (R u12 Z579 12) 28),(R u28 (R u12 Z579 12) 28)⟩,⟨(R Z1817 u103 103),(R Z5403 u112 112),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2603 113),(R Z5752 u96 96),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3335,(R Z7500 u64 64),Z3335,Z3335⟩⟩,⟨⟨(R u28 Z1009 28),Z4680,(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨(R u39 Z1999 39),Z5495,(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨Z2775,(R Z5964 u68 68),Z2775,Z2775⟩,⟨Z3718,(R Z7831 u64 64),Z3718,Z3718⟩⟩,⟨⟨(R u28 Z1322 28),(R Z5229 u79 79),(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨Z2240,(R Z5579 u112 112),Z2240,Z2240⟩,⟨Z2962,Z6428,Z2962,Z2962⟩,(R Z4198 u79 79)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4404 u112 112),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u29 Z1564 29),Z5337,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2505 49),Z5691,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3103 u92 92),(R Z6849 u68 68),(R Z3103 u92 92),(R Z3103 u92 92)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4544 u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1833,Z5425,Z1833,Z1833⟩,⟨Z2647,Z5800,Z2647,Z2647⟩,⟨Z3464,(R Z7556 u64 64),Z3464,Z3464⟩⟩,⟨⟨Z1095,(R Z4707 u112 112),Z1095,Z1095⟩,⟨(R u45 Z2096 45),Z5515,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u39 Z2801 39),(R Z6036 u70 70),(R u39 Z2801 39),(R u39 Z2801 39)⟩,Z3764⟩,⟨⟨Z1380,(R Z5246 u79 79),Z1380,Z1380⟩,⟨Z2270,(R Z5599 u96 96),Z2270,Z2270⟩,⟨Z2989,(R Z6567 u64 64),Z2989,Z2989⟩,(R Z4232 u79 79)⟩⟩,⟨⟨⟨(R u65 Z434 65),Z4436,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5360,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2522,(R (R Z5712 u96 96) u112 112),Z2522,Z2522⟩,⟨Z3207,(R (R (R Z7015 u64 64) u70 70) u104 104),Z3207,Z3207⟩⟩,⟨⟨Z934,Z4583,Z934,Z934⟩,⟨(R (R Z1870 u68 68) u104 104),Z5442,(R (R Z1870 u68 68) u104 104),(R (R Z1870 u68 68) u104 104)⟩,⟨Z2674,(R Z5838 u112 112),Z2674,Z2674⟩,⟨Z3542,Z7739,Z3542,Z3542⟩⟩,⟨⟨(R Z1172 u24 24),Z4732,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2162,(R Z5532 u96 96),Z2162,Z2162⟩,⟨Z2840,(R Z6156 u71 71),Z2840,Z2840⟩,Z3842⟩,⟨⟨(R u28 (R u12 Z1423 12) 28),(R (R Z5265 u79 79) u96 96),(R u28 (R u12 Z1423 12) 28),(R u28 (R u12 Z1423 12) 28)⟩,⟨(R u109 Z2314 109),Z5618,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3018,(R Z6624 u104 104),Z3018,Z3018⟩,Z4254⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4328 u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u93 Z1485 93),(R Z5301 u79 79),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2363 109),(R Z5646 u112 112),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3047,(R Z6700 u64 64),Z3047,Z3047⟩⟩,⟨⟨Z554,Z4476,Z554,Z554⟩,⟨Z1762,Z5384,Z1762,Z1762⟩,⟨Z2575,(R Z5740 u96 96),Z2575,Z2575⟩,⟨Z3301,(R Z7319 u64 64),Z3301,Z3301⟩⟩,⟨⟨Z986,(R Z4656 u112 112),Z986,Z986⟩,⟨(R Z1975 u70 70),Z5474,(R Z1975 u70 70),(R Z1975 u70 70)⟩,⟨Z2751,Z5861,Z2751,Z2751⟩,⟨Z3672,(R Z7793 u64 64),Z3672,Z3672⟩⟩,⟨⟨Z1254,(R Z5216 u79 79),Z1254,Z1254⟩,⟨Z2219,(R Z5567 u112 112),Z2219,Z2219⟩,⟨(R u49 Z2895 49),Z6272,(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4367,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u29 Z1509 29),Z5320,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R Z2456 u64 64),(R Z5667 u112 112),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3081,(R Z6800 u68 68),Z3081,Z3081⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4531 u96 96),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1821,(R Z5408 u112 112),Z1821,Z1821⟩,⟨(R u113 Z2613 113),Z5759,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3353,(R Z7530 u64 64),Z3353,Z3353⟩⟩,⟨⟨(R (R Z1039 u68 68) u92 92),Z4687,(R (R Z1039 u68 68) u92 92),(R (R Z1039 u68 68) u92 92)⟩,⟨(R u39 Z2033 39),(R Z5499 u112 112),(R u39 Z2033 39),(R u39 Z2033 39)⟩,⟨Z2780,(R Z5992 u68 68),Z2780,Z2780⟩,⟨Z3733,(R Z7839 u64 64),Z3733,Z3733⟩⟩,⟨⟨Z1350,(R Z5233 u79 79),Z1350,Z1350⟩,⟨Z2245,Z5584,Z2245,Z2245⟩,⟨Z2972,Z6444,Z2972,Z2972⟩,(R Z4204 u79 79)⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u71 71),Z4409,(R (R Z139 u68 68) u71 71),(R (R Z139 u68 68) u71 71)⟩,⟨(R u29 Z1568 29),Z5343,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2510 113),Z5696,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z6857 u68 68) u104 104),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z894,(R Z4548 u96 96),Z894,Z894⟩,⟨Z1837,Z5429,Z1837,Z1837⟩,⟨Z2652,Z5805,Z2652,Z2652⟩,⟨Z3493,Z7588,Z3493,Z3493⟩⟩,⟨⟨Z1128,Z4714,Z1128,Z1128⟩,⟨(R u109 Z2122 109),Z5519,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u39 Z2807 39),(R Z6076 u70 70),(R u39 Z2807 39),(R u39 Z2807 39)⟩,Z3773⟩,⟨⟨(R Z1407 u92 92),(R Z5252 u79 79),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R (R Z2290 u76 76) u112 112),(R Z5604 u96 96),(R (R Z2290 u76 76) u112 112),(R (R Z2290 u76 76) u112 112)⟩,⟨Z2994,Z6576,Z2994,Z2994⟩,(R Z4238 u79 79)⟩⟩,⟨⟨⟨(R u12 Z475 12),Z4448,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1712,(R Z5366 u96 96),Z1712,Z1712⟩,⟨(R u49 Z2526 49),(R Z5716 u96 96),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R Z3232 u64 64),(R (R Z7033 u64 64) u70 70),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z943,Z4595,Z943,Z943⟩,⟨(R u109 Z1906 109),Z5448,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2678,Z5842,Z2678,Z2678⟩,⟨Z3591,(R Z7743 u104 104),Z3591,Z3591⟩⟩,⟨⟨(R u88 Z1179 88),(R (R Z5197 u79 79) u96 96),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z2178,(R (R Z5537 u96 96) u112 112),Z2178,Z2178⟩,⟨Z2852,Z6172,Z2852,Z2852⟩,Z3850⟩,⟨⟨(R u28 (R u12 Z1427 12) 28),(R Z5271 u79 79),(R u28 (R u12 Z1427 12) 28),(R u28 (R u12 Z1427 12) 28)⟩,⟨(R u109 Z2319 109),Z5622,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3026,Z6640,Z3026,Z3026⟩,Z4276⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4294 u112 112),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u28 (R u12 Z1432 12) 28),(R Z5282 u79 79),(R u28 (R u12 Z1432 12) 28),(R u28 (R u12 Z1432 12) 28)⟩,⟨(R u109 (R Z2328 u77 77) 109),Z5635,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,⟨Z3032,Z6660,Z3032,Z3032⟩⟩,⟨⟨(R u78 Z504 78),Z4454,(R u78 Z504 78),(R u78 Z504 78)⟩,⟨Z1735,(R Z5371 u96 96),Z1735,Z1735⟩,⟨(R u49 Z2532 49),(R Z5722 u96 96),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3243,(R (R Z7148 u71 71) u104 104),Z3243,Z3243⟩⟩,⟨⟨Z962,(R Z4603 u112 112),Z962,Z962⟩,⟨Z1937,Z5453,Z1937,Z1937⟩,⟨(R u113 Z2708 113),Z5849,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3618,Z7761,Z3618,Z3618⟩⟩,⟨⟨(R u88 Z1228 88),(R (R Z5203 u79 79) u112 112),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2185,Z5542,Z2185,Z2185⟩,⟨Z2867,Z6212,Z2867,Z2867⟩,Z3857⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4343,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u93 Z1492 93),(R (R Z5306 u79 79) u112 112),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z5651,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3052,(R (R Z6734 u68 68) u71 71),Z3052,Z3052⟩⟩,⟨⟨(R Z562 u76 76),Z4503,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1799,Z5389,Z1799,Z1799⟩,⟨(R u49 Z2586 49),(R (R Z5745 u96 96) u112 112),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨(R (R Z3315 u96 96) u112 112),(R (R Z7376 u64 64) u104 104),(R (R Z3315 u96 96) u112 112),(R (R Z3315 u96 96) u112 112)⟩⟩,⟨⟨Z993,Z4667,Z993,Z993⟩,⟨(R u39 Z1984 39),Z5488,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨Z2762,(R Z5866 u112 112),Z2762,Z2762⟩,⟨Z3688,(R Z7810 u104 104),Z3688,Z3688⟩⟩,⟨⟨(R u93 Z1287 93),(R Z5221 u79 79),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2225,(R Z5572 u112 112),Z2225,Z2225⟩,⟨(R u113 Z2928 113),(R Z6289 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4378 u96 96),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1535 93),Z5326,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z5675 u112 112),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3090,(R Z6839 u68 68),Z3090,Z3090⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4536 u96 96) u112 112),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1826,Z5413,Z1826,Z1826⟩,⟨Z2626,(R Z5774 u112 112),Z2626,Z2626⟩,⟨Z3375,(R Z7540 u104 104),Z3375,Z3375⟩⟩,⟨⟨(R u93 Z1070 93),(R Z4695 u112 112),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2042,Z5507,Z2042,Z2042⟩,⟨Z2785,(R Z6004 u68 68),Z2785,Z2785⟩,⟨Z3756,(R Z7848 u64 64),Z3756,Z3756⟩⟩,⟨⟨(R Z1357 u92 92),(R Z5238 u79 79),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u12 Z2251 12),Z5589,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z2979,(R Z6540 u104 104),Z2979,Z2979⟩,(R (R Z4212 u79 79) u96 96)⟩⟩,⟨⟨⟨(R (R Z269 u8 8) u14 14),Z4416,(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨(R (R Z1604 u79 79) u96 96),(R Z5352 u96 96),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R u113 Z2515 113),(R Z5701 u112 112),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R Z3179 u64 64),(R (R Z6873 u64 64) u68 68),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z924,Z4563,Z924,Z924⟩,⟨Z1852,Z5434,Z1852,Z1852⟩,⟨Z2662,(R Z5810 u112 112),Z2662,Z2662⟩,⟨Z3503,(R Z7622 u64 64),Z3503,Z3503⟩⟩,⟨⟨Z1148,Z4720,Z1148,Z1148⟩,⟨Z2154,Z5525,Z2154,Z2154⟩,⟨Z2831,(R (R Z6100 u64 64) u70 70),Z2831,Z2831⟩,Z3811⟩,⟨⟨Z1412,(R Z5257 u79 79),Z1412,Z1412⟩,⟨(R u45 Z2297 45),Z5610,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3002,Z6596,Z3002,Z3002⟩,(R Z4244 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4300,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u29 Z1471 29),(R (R Z5293 u79 79) u112 112),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u45 Z2332 45),Z5639,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3037,Z6676,Z3037,Z3037⟩⟩,⟨⟨(R u12 Z517 12),Z4460,(R u12 Z517 12),(R u12 Z517 12)⟩,⟨Z1750,Z5376,Z1750,Z1750⟩,⟨(R u113 Z2552 113),(R (R Z5733 u96 96) u112 112),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3259,(R (R Z7169 u64 64) u71 71),Z3259,Z3259⟩⟩,⟨⟨Z979,Z4615,Z979,Z979⟩,⟨Z1948,(R Z5458 u96 96),Z1948,Z1948⟩,⟨(R u113 Z2720 113),(R Z5853 u112 112),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3633,(R Z7771 u104 104),Z3633,Z3633⟩⟩,⟨⟨(R u88 Z1234 88),(R Z5207 u79 79),(R u88 Z1234 88),(R u88 Z1234 88)⟩,⟨Z2198,Z5552,Z2198,Z2198⟩,⟨(R u88 Z2873 88),Z6228,(R u88 Z2873 88),(R u88 Z2873 88)⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4351 u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R Z5310 u79 79),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u45 Z2394 45),(R Z5656 u96 96),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u28 Z3062 28),(R Z6766 u68 68),(R u28 Z3062 28),(R u28 Z3062 28)⟩⟩,⟨⟨(R u28 (R u12 Z573 12) 28),Z4512,(R u28 (R u12 Z573 12) 28),(R u28 (R u12 Z573 12) 28)⟩,⟨(R Z1813 u103 103),Z5400,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2590 49),(R Z5749 u96 96),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3325,(R Z7394 u64 64),Z3325,Z3325⟩⟩,⟨⟨(R u28 Z1003 28),(R Z4675 u112 112),(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨(R u39 Z1993 39),Z5492,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨Z2771,(R Z5950 u64 64),Z2771,Z2771⟩,⟨Z3712,Z7825,Z3712,Z3712⟩⟩,⟨⟨Z1307,(R Z5225 u79 79),Z1307,Z1307⟩,⟨Z2237,Z5576,Z2237,Z2237⟩,⟨Z2952,Z6416,Z2952,Z2952⟩,(R Z4192 u79 79)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4396,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u29 Z1555 29),Z5334,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2497 49),Z5679,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R Z3100 u92 92),(R Z6843 u68 68),(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4540 u96 96),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1830,Z5419,Z1830,Z1830⟩,⟨Z2644,(R Z5797 u112 112),Z2644,Z2644⟩,⟨Z3460,(R Z7544 u104 104),Z3460,Z3460⟩⟩,⟨⟨(R u93 Z1083 93),(R Z4702 u112 112),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u45 Z2084 45),Z5511,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u39 Z2795 39),(R Z6020 u68 68),(R u39 Z2795 39),(R u39 Z2795 39)⟩,Z3761⟩,⟨⟨(R u28 Z1368 28),(R Z5243 u79 79),(R u28 Z1368 28),(R u28 Z1368 28)⟩,⟨(R u12 Z2258 12),Z5596,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z2986,Z6556,Z2986,Z2986⟩,(R Z4227 u79 79)⟩⟩,⟨⟨⟨(R u39 Z320 39),Z4431,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5357,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2519 113),Z5706,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3195,(R (R Z6882 u64 64) u68 68),Z3195,Z3195⟩⟩,⟨⟨Z931,(R Z4572 u112 112),Z931,Z931⟩,⟨(R (R Z1867 u68 68) u104 104),Z5439,(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨Z2671,Z5814,Z2671,Z2671⟩,⟨Z3531,(R Z7733 u104 104),Z3531,Z3531⟩⟩,⟨⟨(R Z1169 u24 24),Z4727,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2159,Z5529,Z2159,Z2159⟩,⟨(R Z2837 u103 103),(R (R Z6140 u71 71) u104 104),(R Z2837 u103 103),(R Z2837 u103 103)⟩,Z3827⟩,⟨⟨(R u28 Z1418 28),(R (R Z5262 u79 79) u96 96),(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R u45 Z2302 45),Z5614,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3011,(R Z6612 u104 104),Z3011,Z3011⟩,(R Z4250 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4318,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u29 Z1476 29),(R Z5297 u79 79),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2360 109),(R Z5643 u112 112),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3044,(R Z6687 u64 64),Z3044,Z3044⟩⟩,⟨⟨Z524,(R Z4470 u96 96),Z524,Z524⟩,⟨Z1759,Z5380,Z1759,Z1759⟩,⟨(R u113 Z2556 113),(R Z5737 u96 96),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3291,Z7285,Z3291,Z3291⟩⟩,⟨⟨Z983,Z4651,Z983,Z983⟩,⟨(R (R Z1972 u70 70) u104 104),(R Z5462 u96 96),(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨Z2748,Z5858,Z2748,Z2748⟩,⟨Z3649,(R Z7786 u64 64),Z3649,Z3649⟩⟩,⟨⟨(R u88 (R u72 Z1243 72) 88),(R (R Z5211 u79 79) u96 96),(R u88 (R u72 Z1243 72) 88),(R u88 (R u72 Z1243 72) 88)⟩,⟨Z2209,Z5557,Z2209,Z2209⟩,⟨(R u88 Z2884 88),Z6260,(R u88 Z2884 88),(R u88 Z2884 88)⟩,Z3877⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4362,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u29 Z1504 29),Z5314,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2398 45),(R Z5660 u96 96),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u28 Z3072 28),(R Z6772 u68 68),(R u28 Z3072 28),(R u28 Z3072 28)⟩⟩,⟨⟨(R u28 (R u12 Z581 12) 28),(R Z4520 u96 96),(R u28 (R u12 Z581 12) 28),(R u28 (R u12 Z581 12) 28)⟩,⟨Z1818,Z5404,Z1818,Z1818⟩,⟨(R u113 Z2604 113),Z5754,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3339,Z7522,Z3339,Z3339⟩⟩,⟨⟨(R u88 Z1016 88),Z4683,(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨(R u39 Z2001 39),Z5496,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨Z2776,(R Z5968 u68 68),Z2776,Z2776⟩,⟨Z3719,Z7835,Z3719,Z3719⟩⟩,⟨⟨(R u28 Z1323 28),(R (R Z5230 u79 79) u112 112),(R u28 Z1323 28),(R u28 Z1323 28)⟩,⟨Z2241,(R Z5580 u112 112),Z2241,Z2241⟩,⟨Z2965,Z6432,Z2965,Z2965⟩,(R Z4199 u79 79)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4405,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u29 Z1565 29),Z5339,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2506 113),Z5692,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3105,(R Z6850 u68 68),Z3105,Z3105⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4545 u96 96),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1834,(R Z5426 u112 112),Z1834,Z1834⟩,⟨Z2649,Z5801,Z2649,Z2649⟩,⟨Z3465,Z7559,Z3465,Z3465⟩⟩,⟨⟨(R Z1117 u24 24),(R Z4708 u112 112),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u109 Z2110 109),(R Z5516 u112 112),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2802,(R Z6064 u70 70),Z2802,Z2802⟩,Z3765⟩,⟨⟨Z1400,(R (R Z5247 u79 79) u96 96),Z1400,Z1400⟩,⟨Z2271,(R Z5601 u96 96),Z2271,Z2271⟩,⟨Z2990,(R Z6568 u64 64),Z2990,Z2990⟩,(R (R Z4234 u79 79) u112 112)⟩⟩,⟨⟨⟨(R u65 Z440 65),Z4443,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5361,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2523 49),(R Z5713 u96 96),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3208,(R Z7016 u70 70),Z3208,Z3208⟩⟩,⟨⟨Z936,Z4584,Z936,Z936⟩,⟨Z1871,(R Z5443 u96 96),Z1871,Z1871⟩,⟨Z2675,Z5839,Z2675,Z2675⟩,⟨Z3543,(R Z7740 u64 64),Z3543,Z3543⟩⟩,⟨⟨(R Z1173 u24 24),(R Z5193 u79 79),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2171,(R Z5533 u96 96),Z2171,Z2171⟩,⟨Z2841,(R Z6160 u71 71),Z2841,Z2841⟩,Z3845⟩,⟨⟨(R u28 Z1424 28),(R (R Z5266 u79 79) u96 96),(R u28 Z1424 28),(R u28 Z1424 28)⟩,⟨(R u109 Z2315 109),Z5619,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3020,(R (R Z6628 u64 64) u104 104),Z3020,Z3020⟩,Z4258⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4331,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1486 93),(R Z5302 u79 79),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z5647,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3048,Z6704,Z3048,Z3048⟩⟩,⟨⟨Z558,Z4492,Z558,Z558⟩,⟨Z1763,(R Z5385 u112 112),Z1763,Z1763⟩,⟨(R u49 Z2576 49),(R Z5741 u96 96),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨(R Z3311 u112 112),Z7323,(R Z3311 u112 112),(R Z3311 u112 112)⟩⟩,⟨⟨Z988,Z4659,Z988,Z988⟩,⟨(R (R Z1976 u70 70) u104 104),Z5475,(R (R Z1976 u70 70) u104 104),(R (R Z1976 u70 70) u104 104)⟩,⟨Z2753,Z5862,Z2753,Z2753⟩,⟨Z3675,(R Z7798 u104 104),Z3675,Z3675⟩⟩,⟨⟨(R u29 Z1255 29),(R (R Z5217 u79 79) u112 112),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2221,Z5568,Z2221,Z2221⟩,⟨(R u49 Z2901 49),Z6276,(R u49 Z2901 49),(R u49 Z2901 49)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4368,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1531 93),Z5321,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R Z2457 u16 16),Z5669,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3083,(R (R Z6805 u64 64) u68 68),Z3083,Z3083⟩⟩,⟨⟨(R u80 (R u78 Z710 78) 80),(R Z4532 u96 96),(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨Z1822,(R Z5409 u112 112),Z1822,Z1822⟩,⟨(R u113 Z2614 113),Z5760,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3357,(R Z7531 u104 104),Z3357,Z3357⟩⟩,⟨⟨Z1042,Z4688,Z1042,Z1042⟩,⟨(R u39 Z2035 39),(R Z5500 u112 112),(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨Z2781,(R Z5993 u68 68),Z2781,Z2781⟩,⟨Z3735,Z7844,Z3735,Z3735⟩⟩,⟨⟨Z1353,(R Z5234 u79 79),Z1353,Z1353⟩,⟨(R u12 Z2246 12),Z5585,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z2973,(R Z6448 u64 64),Z2973,Z2973⟩,(R Z4207 u79 79)⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4412,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u29 Z1569 29),(R Z5347 u112 112),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2511 113),Z5697,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z6858 u68 68) u104 104),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z906,(R Z4550 u96 96),Z906,Z906⟩,⟨Z1838,Z5430,Z1838,Z1838⟩,⟨Z2653,Z5806,Z2653,Z2653⟩,⟨Z3495,(R Z7608 u104 104),Z3495,Z3495⟩⟩,⟨⟨(R u88 Z1132 88),Z4715,(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z2136,Z5520,Z2136,Z2136⟩,⟨Z2815,(R Z6080 u70 70),Z2815,Z2815⟩,Z3793⟩,⟨⟨(R Z1408 u92 92),(R (R Z5253 u79 79) u112 112),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R (R Z2291 u76 76) u112 112),(R Z5605 u96 96),(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨Z2996,Z6580,Z2996,Z2996⟩,(R Z4239 u79 79)⟩⟩,⟨⟨⟨(R u78 Z491 78),(R Z4450 u112 112),(R u78 Z491 78),(R u78 Z491 78)⟩,⟨Z1723,(R Z5367 u96 96),Z1723,Z1723⟩,⟨(R u49 Z2527 49),(R Z5718 u96 96),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R Z3234 u64 64),(R Z7061 u71 71),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z957,Z4596,Z957,Z957⟩,⟨(R u109 Z1917 109),(R Z5449 u112 112),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2679,(R Z5843 u112 112),Z2679,Z2679⟩,⟨Z3613,(R (R Z7747 u64 64) u104 104),Z3613,Z3613⟩⟩,⟨⟨(R u88 Z1181 88),(R Z5198 u79 79),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z2180,(R Z5538 u96 96),Z2180,Z2180⟩,⟨(R (R Z2862 u24 24) u64 64),Z6184,(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩,Z3852⟩,⟨⟨(R u28 Z1428 28),(R (R Z5272 u79 79) u112 112),(R u28 Z1428 28),(R u28 Z1428 28)⟩,⟨(R u109 Z2320 109),Z5623,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3028,Z6644,Z3028,Z3028⟩,Z4278⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z4295 u112 112),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u28 (R u12 Z1433 12) 28),(R Z5283 u79 79),(R u28 (R u12 Z1433 12) 28),(R u28 (R u12 Z1433 12) 28)⟩,⟨Z2329,Z5636,Z2329,Z2329⟩,⟨Z3033,Z6664,Z3033,Z3033⟩⟩,⟨⟨(R Z509 u76 76),Z4455,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1736,(R Z5372 u96 96),Z1736,Z1736⟩,⟨(R u113 Z2549 113),(R Z5723 u96 96),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3245,(R (R Z7157 u64 64) u71 71),Z3245,Z3245⟩⟩,⟨⟨Z967,(R Z4604 u112 112),Z967,Z967⟩,⟨Z1940,(R Z5454 u96 96),Z1940,Z1940⟩,⟨(R u113 Z2713 113),Z5850,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3619,(R Z7762 u64 64),Z3619,Z3619⟩⟩,⟨⟨(R u88 (R u72 Z1230 72) 88),(R Z5204 u79 79),(R u88 (R u72 Z1230 72) 88),(R u88 (R u72 Z1230 72) 88)⟩,⟨Z2187,Z5544,Z2187,Z2187⟩,⟨Z2868,Z6216,Z2868,Z2868⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4347,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u93 Z1493 93),(R Z5307 u79 79),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2385 45),Z5652,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3054,(R (R Z6742 u68 68) u71 71),Z3054,Z3054⟩⟩,⟨⟨(R (R Z563 u76 76) u79 79),Z4504,(R (R Z563 u76 76) u79 79),(R (R Z563 u76 76) u79 79)⟩,⟨Z1800,Z5397,Z1800,Z1800⟩,⟨(R u49 Z2587 49),(R (R Z5746 u96 96) u112 112),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨(R (R Z3316 u96 96) u112 112),(R Z7382 u64 64),(R (R Z3316 u96 96) u112 112),(R (R Z3316 u96 96) u112 112)⟩⟩,⟨⟨(R u28 Z997 28),Z4668,(R u28 Z997 28),(R u28 Z997 28)⟩,⟨(R u39 Z1986 39),(R Z5489 u112 112),(R u39 Z1986 39),(R u39 Z1986 39)⟩,⟨Z2763,Z5869,Z2763,Z2763⟩,⟨Z3707,(R (R Z7811 u64 64) u104 104),Z3707,Z3707⟩⟩,⟨⟨(R u93 Z1292 93),(R Z5222 u79 79),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2230,Z5573,Z2230,Z2230⟩,⟨(R u113 Z2933 113),(R Z6292 u64 64),(R u113 Z2933 113),(R u113 Z2933 113)⟩,(R Z3930 u96 96)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4380 u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 (R u78 Z1536 78) 93),Z5328,(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u49 Z2490 49),Z5676,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3092,(R (R Z6840 u68 68) u104 104),Z3092,Z3092⟩⟩,⟨⟨Z750,(R Z4537 u96 96),Z750,Z750⟩,⟨Z1827,Z5414,Z1827,Z1827⟩,⟨Z2628,(R Z5781 u112 112),Z2628,Z2628⟩,⟨Z3382,(R Z7541 u104 104),Z3382,Z3382⟩⟩,⟨⟨(R u93 Z1076 93),(R Z4696 u112 112),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2044,Z5508,Z2044,Z2044⟩,⟨Z2786,(R Z6008 u68 68),Z2786,Z2786⟩,⟨Z3758,(R Z7850 u64 64),Z3758,Z3758⟩⟩,⟨⟨Z1358,(R Z5240 u79 79),Z1358,Z1358⟩,⟨Z2254,(R Z5593 u112 112),Z2254,Z2254⟩,⟨Z2983,Z6544,Z2983,Z2983⟩,(R Z4216 u79 79)⟩⟩,⟨⟨⟨(R Z270 u8 8),Z4418,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5353,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2516 113),Z5702,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R Z3181 u64 64),(R Z6876 u68 68),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z927,Z4564,Z927,Z927⟩,⟨Z1858,Z5436,Z1858,Z1858⟩,⟨Z2665,Z5811,Z2665,Z2665⟩,⟨Z3505,Z7625,Z3505,Z3505⟩⟩,⟨⟨Z1161,Z4723,Z1161,Z1161⟩,⟨Z2156,Z5526,Z2156,Z2156⟩,⟨(R Z2834 u103 103),(R Z6120 u71 71),(R Z2834 u103 103),(R Z2834 u103 103)⟩,Z3813⟩,⟨⟨(R u28 Z1414 28),(R (R Z5258 u79 79) u96 96),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u45 Z2298 45),Z5611,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3005,(R Z6600 u64 64),Z3005,Z3005⟩,(R Z4246 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4302,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u29 Z1472 29),(R Z5294 u79 79),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2334 45),Z5640,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3038,Z6680,Z3038,Z3038⟩⟩,⟨⟨(R u12 Z518 12),Z4463,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨Z1751,(R Z5377 u112 112),Z1751,Z1751⟩,⟨(R u113 Z2553 113),(R Z5734 u96 96),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3260,(R Z7180 u104 104),Z3260,Z3260⟩⟩,⟨⟨Z980,Z4616,Z980,Z980⟩,⟨Z1956,(R (R Z5459 u96 96) u112 112),Z1956,Z1956⟩,⟨Z2731,(R Z5854 u112 112),Z2731,Z2731⟩,⟨Z3635,(R (R Z7775 u64 64) u104 104),Z3635,Z3635⟩⟩,⟨⟨(R u88 (R u72 Z1237 72) 88),(R Z5208 u79 79),(R u88 (R u72 Z1237 72) 88),(R u88 (R u72 Z1237 72) 88)⟩,⟨Z2199,Z5553,Z2199,Z2199⟩,⟨(R u88 Z2875 88),(R Z6232 u64 64),(R u88 Z2875 88),(R u88 Z2875 88)⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4352 u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1500,(R Z5311 u79 79),Z1500,Z1500⟩,⟨(R u45 Z2395 45),(R Z5657 u96 96),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3066,(R Z6769 u68 68),Z3066,Z3066⟩⟩,⟨⟨(R u12 Z574 12),(R Z4515 u96 96),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨(R Z1814 u103 103),Z5401,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2591 49),(R Z5750 u96 96),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3331,(R Z7493 u104 104),Z3331,Z3331⟩⟩,⟨⟨(R u28 Z1004 28),(R Z4676 u112 112),(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨(R u39 Z1996 39),Z5493,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨Z2772,(R (R Z5956 u68 68) u70 70),Z2772,Z2772⟩,⟨Z3715,(R Z7826 u64 64),Z3715,Z3715⟩⟩,⟨⟨(R u28 Z1309 28),(R Z5226 u79 79),(R u28 Z1309 28),(R u28 Z1309 28)⟩,⟨Z2238,(R Z5577 u112 112),Z2238,Z2238⟩,⟨Z2958,(R Z6420 u104 104),Z2958,Z2958⟩,(R Z4194 u79 79)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4402 u112 112),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u29 Z1556 29),(R Z5335 u112 112),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2500 49),Z5687,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨(R Z3101 u92 92),(R (R Z6847 u64 64) u68 68),(R Z3101 u92 92),(R Z3101 u92 92)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4542 u96 96),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1831,(R Z5420 u96 96),Z1831,Z1831⟩,⟨Z2645,Z5798,Z2645,Z2645⟩,⟨Z3462,(R (R Z7545 u64 64) u104 104),Z3462,Z3462⟩⟩,⟨⟨(R u93 Z1088 93),(R Z4703 u112 112),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u45 Z2089 45),Z5512,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2796,(R Z6024 u68 68),Z2796,Z2796⟩,Z3762⟩,⟨⟨(R u28 Z1369 28),(R Z5244 u79 79),(R u28 Z1369 28),(R u28 Z1369 28)⟩,⟨(R u12 Z2260 12),Z5597,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z2987,Z6564,Z2987,Z2987⟩,(R Z4228 u79 79)⟩⟩,⟨⟨⟨(R Z321 u8 8),Z4432,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5358 u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2520 113),(R Z5710 u96 96),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3205,(R Z6925 u70 70),Z3205,Z3205⟩⟩,⟨⟨Z932,Z4575,Z932,Z932⟩,⟨(R Z1868 u68 68),Z5440,(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨Z2672,Z5815,Z2672,Z2672⟩,⟨Z3536,Z7734,Z3536,Z3536⟩⟩,⟨⟨(R Z1170 u24 24),Z4728,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2160,Z5530,Z2160,Z2160⟩,⟨(R Z2838 u103 103),(R Z6144 u71 71),(R Z2838 u103 103),(R Z2838 u103 103)⟩,Z3829⟩,⟨⟨(R u28 (R u12 Z1419 12) 28),(R (R (R Z5263 u79 79) u96 96) u112 112),(R u28 (R u12 Z1419 12) 28),(R u28 (R u12 Z1419 12) 28)⟩,⟨(R u45 Z2312 45),Z5615,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3015,(R Z6616 u104 104),Z3015,Z3015⟩,(R Z4251 u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4322,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u29 Z1483 29),(R Z5299 u79 79),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2361 109),(R Z5644 u112 112),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3045,Z6692,Z3045,Z3045⟩⟩,⟨⟨Z531,(R Z4471 u96 96),Z531,Z531⟩,⟨Z1760,Z5381,Z1760,Z1760⟩,⟨(R u113 Z2557 113),(R (R Z5738 u96 96) u112 112),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3292,(R Z7286 u64 64),Z3292,Z3292⟩⟩,⟨⟨Z984,Z4652,Z984,Z984⟩,⟨(R (R Z1973 u70 70) u104 104),(R Z5463 u96 96),(R (R Z1973 u70 70) u104 104),(R (R Z1973 u70 70) u104 104)⟩,⟨Z2749,Z5859,Z2749,Z2749⟩,⟨Z3651,Z7789,Z3651,Z3651⟩⟩,⟨⟨(R u88 (R u72 Z1246 72) 88),(R Z5213 u79 79),(R u88 (R u72 Z1246 72) 88),(R u88 (R u72 Z1246 72) 88)⟩,⟨Z2211,Z5558,Z2211,Z2211⟩,⟨(R Z2887 u104 104),(R Z6264 u104 104),(R Z2887 u104 104),(R Z2887 u104 104)⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4363,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u29 Z1505 29),(R Z5316 u96 96),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2420 109),(R Z5661 u96 96),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3079,(R Z6793 u68 68),Z3079,Z3079⟩⟩,⟨⟨(R u28 (R u12 Z585 12) 28),(R Z4527 u96 96),(R u28 (R u12 Z585 12) 28),(R u28 (R u12 Z585 12) 28)⟩,⟨Z1819,Z5405,Z1819,Z1819⟩,⟨(R u113 Z2605 113),Z5757,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3351,(R Z7523 u104 104),Z3351,Z3351⟩⟩,⟨⟨(R u88 Z1022 88),Z4684,(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨(R u39 Z2003 39),Z5497,(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨Z2777,(R Z5980 u68 68),Z2777,Z2777⟩,⟨Z3722,(R Z7836 u64 64),Z3722,Z3722⟩⟩,⟨⟨Z1341,(R Z5231 u79 79),Z1341,Z1341⟩,⟨Z2242,Z5581,Z2242,Z2242⟩,⟨Z2969,Z6436,Z2969,Z2969⟩,(R Z4200 u79 79)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4406,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u29 Z1566 29),(R Z5341 u96 96),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2507 113),Z5694,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R Z6855 u64 64) u68 68),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4546 u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1835,Z5427,Z1835,Z1835⟩,⟨Z2650,Z5803,Z2650,Z2650⟩,⟨Z3467,(R Z7560 u64 64),Z3467,Z3467⟩⟩,⟨⟨(R u88 Z1122 88),Z4711,(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R u109 Z2115 109),Z5517,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u39 Z2803 39),(R Z6068 u70 70),(R u39 Z2803 39),(R u39 Z2803 39)⟩,Z3767⟩,⟨⟨Z1403,(R Z5249 u79 79),Z1403,Z1403⟩,⟨Z2276,(R Z5602 u96 96),Z2276,Z2276⟩,⟨Z2991,(R Z6571 u104 104),Z2991,Z2991⟩,(R (R Z4235 u79 79) u112 112)⟩⟩,⟨⟨⟨(R u65 Z446 65),Z4445,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5362,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2524 49),(R Z5714 u96 96),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3209,(R (R Z7021 u64 64) u70 70),Z3209,Z3209⟩⟩,⟨⟨Z941,Z4587,Z941,Z941⟩,⟨(R u45 (R u39 Z1873 39) 45),Z5445,(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨Z2676,Z5840,Z2676,Z2676⟩,⟨Z3555,(R Z7741 u104 104),Z3555,Z3555⟩⟩,⟨⟨(R u88 Z1175 88),(R Z5194 u79 79),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z2176,(R Z5535 u96 96),Z2176,Z2176⟩,⟨Z2843,(R Z6164 u71 71),Z2843,Z2843⟩,Z3847⟩,⟨⟨(R u28 (R u12 Z1425 12) 28),(R (R Z5267 u79 79) u96 96),(R u28 (R u12 Z1425 12) 28),(R u28 (R u12 Z1425 12) 28)⟩,⟨(R u109 Z2316 109),(R Z5620 u112 112),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3021,Z6632,Z3021,Z3021⟩,(R Z4270 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4332,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u93 Z1488 93),(R (R Z5303 u79 79) u112 112),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 (R u78 Z2365 78) 109),Z5648,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨Z3049,(R Z6708 u64 64),Z3049,Z3049⟩⟩,⟨⟨(R (R Z559 u76 76) u79 79),(R Z4495 u112 112),(R (R Z559 u76 76) u79 79),(R (R Z559 u76 76) u79 79)⟩,⟨Z1765,Z5386,Z1765,Z1765⟩,⟨(R u49 Z2577 49),(R Z5742 u96 96),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨(R Z3312 u96 96),(R Z7362 u104 104),(R Z3312 u96 96),(R Z3312 u96 96)⟩⟩,⟨⟨Z989,Z4660,Z989,Z989⟩,⟨(R u39 Z1978 39),(R Z5476 u112 112),(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨Z2754,(R Z5863 u112 112),Z2754,Z2754⟩,⟨Z3680,(R (R Z7802 u64 64) u104 104),Z3680,Z3680⟩⟩,⟨⟨Z1278,(R Z5218 u79 79),Z1278,Z1278⟩,⟨Z2222,Z5569,Z2222,Z2222⟩,⟨(R u49 Z2907 49),Z6280,(R u49 Z2907 49),(R u49 Z2907 49)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4369,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 (R u78 Z1532 78) 93),(R Z5322 u112 112),(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R (R Z2458 u16 16) u64 64),Z5671,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3084,(R Z6809 u68 68),Z3084,Z3084⟩⟩,⟨⟨(R u78 (R (R Z722 u70 70) u77 77) 78),(R (R Z4533 u96 96) u112 112),(R u78 (R (R Z722 u70 70) u77 77) 78),(R u78 (R (R Z722 u70 70) u77 77) 78)⟩,⟨Z1823,(R Z5410 u112 112),Z1823,Z1823⟩,⟨(R u113 Z2615 113),(R Z5769 u112 112),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3359,Z7533,Z3359,Z3359⟩⟩,⟨⟨(R u29 Z1044 29),Z4691,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u39 Z2036 39),(R Z5501 u112 112),(R u39 Z2036 39),(R u39 Z2036 39)⟩,⟨Z2782,(R Z5996 u68 68),Z2782,Z2782⟩,⟨Z3737,(R Z7845 u64 64),Z3737,Z3737⟩⟩,⟨⟨(R Z1354 u92 92),(R Z5235 u79 79),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2247,Z5586,Z2247,Z2247⟩,⟨Z2975,Z6535,Z2975,Z2975⟩,(R Z4208 u79 79)⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4413,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u93 Z1590 93),Z5348,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2512 113),(R Z5698 u112 112),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z6859 u68 68) u104 104),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z907,(R Z4551 u96 96),Z907,Z907⟩,⟨Z1839,Z5431,Z1839,Z1839⟩,⟨Z2654,(R Z5807 u112 112),Z2654,Z2654⟩,⟨Z3498,Z7612,Z3498,Z3498⟩⟩,⟨⟨(R u88 Z1134 88),Z4716,(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z2144,(R Z5521 u96 96),Z2144,Z2144⟩,⟨Z2818,(R Z6084 u70 70),Z2818,Z2818⟩,Z3794⟩,⟨⟨(R Z1409 u92 92),(R Z5254 u79 79),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R Z2292 u76 76),(R Z5606 u96 96),(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z2997,Z6584,Z2997,Z2997⟩,(R Z4240 u79 79)⟩⟩,⟨⟨⟨(R u78 Z492 78),(R Z4451 u112 112),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1729,(R (R Z5368 u96 96) u112 112),Z1729,Z1729⟩,⟨(R u49 Z2528 49),(R Z5719 u96 96),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R Z3235 u64 64),(R (R Z7087 u71 71) u104 104),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z958,Z4599,Z958,Z958⟩,⟨(R Z1920 u103 103),Z5450,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2680,(R Z5844 u112 112),Z2680,Z2680⟩,⟨Z3614,Z7748,Z3614,Z3614⟩⟩,⟨⟨(R u88 Z1183 88),(R Z5199 u79 79),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z2182,(R Z5539 u96 96),Z2182,Z2182⟩,⟨(R (R Z2864 u24 24) u64 64),Z6200,(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩,Z3854⟩,⟨⟨(R u28 (R u12 Z1429 12) 28),(R Z5278 u79 79),(R u28 (R u12 Z1429 12) 28),(R u28 (R u12 Z1429 12) 28)⟩,⟨(R u109 Z2322 109),Z5624,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3029,Z6648,Z3029,Z3029⟩,Z4280⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28863 ok28863)
