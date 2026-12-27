import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def s31667 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3359007) (lf 1062958374113345606) (lf 90119)) (node (lf 1400875) (lf 918828892922937388) (lf 1400875) (lf 1400875)) (node (lf 42336097181701) (lf 9297969746852769595420) (lf 42336097181701) (lf 42336097181701)) (node (lf 7047258149) (lf 9298023804341949300790) (lf 7047258149) (lf 7047258149))) (node (node (lf 109960357789828) (lf 3539277) (lf 1098997065461956616) (lf 109960357789828)) (node (lf 8781505959783715651726) (lf 954868679756505152) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 12249124496039062568972) (lf 864777997390446622) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 110016824881924623630630956) (lf 9372081013107238862932) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 7748434236364146507923) (lf 3506559) (lf 8781442895090918227990) (lf 7748434236364146507923)) (node (lf 31339772796951) (lf 1144052856904466556) (lf 31339772796951) (lf 31339772796951)) (node (lf 9003002017000365523092) (lf 117661166649416) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 139104664576181) (lf 747682759824424974) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 85837127663780156267462668) (lf 1134992876326379548) (lf 1108016364713328750) (lf 85837127663780156267462668)) (node (lf 2056363) (lf 954863182198259728) (lf 2056363) (lf 2056363)) (node (lf 8389402717) (lf 9297969756748374245422) (lf 8389402717) (lf 8389402717)) (node (lf 1139548161054703804) (lf 1098968479434702884) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 7158066364012550996100) (lf 3326247) (lf 1130533264412213352) (lf 7158066364012550996100)) (node (lf 59926672416781) (lf 900815593925050414) (lf 59926672416781) (lf 59926672416781)) (node (lf 12027664485213765386246) (lf 7896125283639350624284) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15369543845) (lf 900825486107148352) (lf 15369543845) (lf 15369543845))) (node (node (lf 42334217707533) (lf 3318163) (lf 972874285930905612) (lf 42334217707533)) (node (lf 11216124826914795126800) (lf 109962102440008) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1958087) (lf 963857189192777758) (lf 1958087) (lf 1958087)) (node (lf 9298226494919463764140) (lf 738675560167014408) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 117110136348821) (lf 100066497314832) (lf 1108004266595762212) (lf 117110136348821)) (node (lf 101717107859607) (lf 864777994168942608) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804250415255) (lf 123159664394326) (lf 135804250415255) (lf 135804250415255)) (node (lf 13798732086116386390070) (lf 1130537656418992142) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 12819095695) (lf 918823944785068062) (lf 12819095695) (lf 12819095695)) (node (lf 12953559197) (lf 954875276826345488) (lf 12953559197) (lf 12953559197)) (node (lf 16980353181) (lf 900815590502498350) (lf 16980353181) (lf 16980353181)) (node (lf 8523751521) (lf 1130537658029604902) (lf 8523751521) (lf 8523751521)))) (node (node (node (lf 11074117765) (lf 3506487) (lf 5460866824533992112136) (lf 11074117765)) (node (lf 8707709976289488486564) (lf 900818892459933748) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1477237857281671176) (lf 116558836432926) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 15638257831) (lf 9298167925027583557696) (lf 15638257831) (lf 15638257831))) (node (node (lf 7527046286980775231620) (lf 3178861) (lf 1071975468100337678) (lf 7527046286980775231620)) (node (lf 8929043885775664726162) (lf 1144026468625399884) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5839167571) (lf 105564793733166) (lf 5839167571) (lf 5839167571)) (node (lf 62129856946281) (lf 1130534357481406472) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 118208171532435) (lf 10939662352) (lf 1071975470382039088) (lf 118208171532435)) (node (lf 3825655861) (lf 16912449552) (lf 3825655861) (lf 3825655861)) (node (lf 14564384969) (lf 7379508371979579588652) (lf 14564384969) (lf 14564384969)) (node (lf 140204310323383) (lf 138003206012948) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1351843) (lf 11678277678) (lf 1351843) (lf 1351843)) (node (lf 4228243487) (lf 711654510547943452) (lf 4228243487) (lf 4228243487)) (node (lf 1843297) (lf 9372080992216517935150) (lf 1843297) (lf 1843297)) (node (lf 3449251) (lf 1130537658700693552) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4765048839) (lf 3227973) (lf 972859992011096072) (lf 4765048839)) (node (lf 91277957943850287122137102) (lf 900819985864613942) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1663051) (lf 6715425577628246376478) (lf 1663051) (lf 1663051)) (node (lf 15638241481) (lf 1144024264971518024) (lf 15638241481) (lf 15638241481))) (node (node (lf 9346855575561) (lf 3162487) (lf 972885281584218132) (lf 9346855575561)) (node (lf 134702322573477) (lf 123156241973344) (lf 134702322573477) (lf 134702322573477)) (node (lf 119311307530437) (lf 109963377180726) (lf 119311307530437) (lf 119311307530437)) (node (lf 16577880243) (lf 891797947766325260) (lf 16577880243) (lf 16577880243))) (node (node (lf 153933104447496) (lf 810733699330375708) (lf 1071975471724216388) (lf 153933104447496)) (node (lf 417835) (lf 900815587817930768) (lf 417835) (lf 417835)) (node (lf 1810635) (lf 918828889500385324) (lf 1810635) (lf 1810635)) (node (lf 1108019664322756792) (lf 1044920335768289302) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 8412526040113556504708) (lf 15033983072) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12953575609) (lf 7527046286976412385308) (lf 12953575609) (lf 12953575609)) (node (lf 1990885) (lf 7896125296833490157620) (lf 1990885) (lf 1990885)) (node (lf 3440913) (lf 891820488761327684) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 1138821) (lf 3490079) (lf 1130537660177088582) (lf 1138821)) (node (lf 7181033515) (lf 963864884029186092) (lf 7181033515) (lf 7181033515)) (node (lf 97926681115943859833552900) (lf 7896026204447548293148) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852564549) (lf 918834387058524214) (lf 7852564549) (lf 7852564549))) (node (node (lf 13422895236) (lf 3539285) (lf 9076861008551869251592) (lf 13422895236)) (node (lf 35737416622125) (lf 105564055928896) (lf 35737416622125) (lf 35737416622125)) (node (lf 15906480331) (lf 7822320294045380313118) (lf 15906480331) (lf 15906480331)) (node (lf 110016824881924623227781164) (lf 1144031961552912470) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 46731190509587) (lf 85766403489808) (lf 1044953870872936470) (lf 46731190509587)) (node (lf 65424767508503) (lf 810733698323546128) (lf 65424767508503) (lf 65424767508503)) (node (lf 65427317907527) (lf 139651399532616) (lf 65427317907527) (lf 65427317907527)) (node (lf 16443547861) (lf 882790748645785614) (lf 16443547861) (lf 16443547861))) (node (node (lf 12684861581) (lf 13087522846) (lf 9076861061328427384936) (lf 12684861581)) (node (lf 4362575925) (lf 900825483422728208) (lf 4362575925) (lf 4362575925)) (node (lf 6241820701) (lf 8264961095818015064110) (lf 6241820701) (lf 6241820701)) (node (lf 2089087) (lf 882796796832153638) (lf 2089087) (lf 2089087)))) (node (node (node (lf 2483101701) (lf 3457327) (lf 1130537662458789992) (lf 2483101701)) (node (lf 90673421238059478307651596) (lf 954858789453594670) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 127008023060679) (lf 954848890426392604) (lf 127008023060679) (lf 127008023060679)) (node (lf 7986815079) (lf 918839884616663104) (lf 7986815079) (lf 7986815079))) (node (node (lf 81000834017446539126980612) (lf 3473761) (lf 1108004264985149452) (lf 81000834017446539126980612)) (node (lf 11879694508) (lf 1144024264971190339) (lf 11879694508) (lf 11879694508)) (node (lf 16040681671) (lf 9372080983420424912926) (lf 16040681671) (lf 16040681671)) (node (lf 69826572574767) (lf 882790748243132424) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 954862087049461892) (lf 105557613084688) (lf 972885282792177702) (lf 954862087049461892)) (node (lf 135801968418967) (lf 1144001175226662928) (lf 135801968418967) (lf 135801968418967)) (node (lf 135804653068487) (lf 15033303136) (lf 135804653068487) (lf 135804653068487)) (node (lf 17114783987) (lf 738675560972320788) (lf 17114783987) (lf 17114783987))) (node (node (lf 15101075615) (lf 963859941058854942) (lf 15101075615) (lf 15101075615)) (node (lf 16980091061) (lf 1144026463994478608) (lf 16980091061) (lf 16980091061)) (node (lf 6510338079) (lf 9298077843139431333934) (lf 6510338079) (lf 6510338079)) (node (lf 8389533761) (lf 1130511270421233712) (lf 8389533761) (lf 8389533761)))) (node (node (node (lf 13221798021) (lf 3391803) (lf 9076428662987640897544) (lf 13221798021)) (node (lf 8707709976289488437388) (lf 954862087988478004) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14564270279) (lf 138549069316126) (lf 14564270279) (lf 14564270279)) (node (lf 16577781959) (lf 9372081002112122585152) (lf 16577781959) (lf 16577781959))) (node (node (lf 25840603766799) (lf 3162479) (lf 6789077440436839301140) (lf 25840603766799)) (node (lf 31339638464533) (lf 116555749425219) (lf 31339638464533) (lf 31339638464533)) (node (lf 14295916691) (lf 11677859886) (lf 14295916691) (lf 14295916691)) (node (lf 62129856913457) (lf 698139315498287116) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 118209782210711) (lf 139648916504592) (lf 8781713125362212110384) (lf 118209782210711)) (node (lf 106115288719541) (lf 819749693805658128) (lf 106115288719541) (lf 106115288719541)) (node (lf 1008925627905638600) (lf 9297969755648862617644) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 16577896665) (lf 1130538756333289492) (lf 16577896665) (lf 16577896665))) (node (node (lf 1351717) (lf 12886237248) (lf 1351717) (lf 1351717)) (node (lf 12953575599) (lf 98966515908636) (lf 12953575599) (lf 12953575599)) (node (lf 1843421) (lf 7822284277342989189172) (lf 1843421) (lf 1843421)) (node (lf 3178761) (lf 891813891691561016) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13355786375) (lf 3211591) (lf 8707610875103090622472) (lf 13355786375)) (node (lf 105015240155303) (lf 963870386754863158) (lf 105015240155303) (lf 105015240155303)) (node (lf 1925323) (lf 810734801861902366) (lf 1925323) (lf 1925323)) (node (lf 16040960235) (lf 9298113888429124780108) (lf 16040960235) (lf 16040960235))) (node (node (lf 1225005488064806924) (lf 3309943) (lf 1062968269248233492) (lf 1225005488064806924)) (node (lf 134702591025317) (lf 1135030259721961539) (lf 134702591025317) (lf 134702591025317)) (node (lf 121510599237829) (lf 138550679928886) (lf 121510599237829) (lf 121510599237829)) (node (lf 68727329415253) (lf 1044920335097200652) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 237595) (lf 864776894858919964) (lf 1044953874094161990) (lf 237595)) (node (lf 1548467) (lf 1144009971319816208) (lf 1548467) (lf 1548467)) (node (lf 1827019) (lf 954857686519414828) (lf 1827019) (lf 1827019)) (node (lf 1040507) (lf 1130537656955863062) (lf 1040507) (lf 1040507))) (node (node (lf 10846928735012479320070) (lf 16912449603) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12953526449) (lf 9371720694350722990108) (lf 12953526449) (lf 12953526449)) (node (lf 1990887) (lf 954862084565925940) (lf 1990887) (lf 1990887)) (node (lf 3375385) (lf 1044942876092203076) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1138823) (lf 3227941) (lf 129756868862060) (lf 1138823)) (node (lf 15772016811) (lf 1135001675037114412) (lf 15772016811) (lf 15772016811)) (node (lf 125908377247941) (lf 7896071240443822080028) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443580645) (lf 9371909859828724056118) (lf 16443580645) (lf 16443580645))) (node (node (lf 11476787339) (lf 3473751) (lf 6124985642184786214924) (lf 11476787339)) (node (lf 62126769446959) (lf 1135012667535679552) (lf 62126769446959) (lf 62126769446959)) (node (lf 14832738445) (lf 9371846796239801221150) (lf 14832738445) (lf 14832738445)) (node (lf 139104127590605) (lf 9372081019704308629600) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 5704687637) (lf 1597456) (lf 8781695096670051434518) (lf 5704687637)) (node (lf 93696104730989123407855654) (lf 918820090991050768) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12618104422856248672278) (lf 13691125836) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 139104664461493) (lf 118757658837006) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1302559) (lf 878297595452440606) (lf 1302559) (lf 1302559)) (node (lf 4094074925) (lf 1135012667535654928) (lf 4094074925) (lf 4094074925)) (node (lf 15101305045) (lf 7527136368864564609070) (lf 15101305045) (lf 15101305045)) (node (lf 1148555360443678942) (lf 118758397141030) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 2483200005) (lf 3244337) (lf 1130537662727225452) (lf 2483200005)) (node (lf 130304007577771) (lf 95668451278894) (lf 130304007577771) (lf 130304007577771)) (node (lf 1646665) (lf 963856089681149980) (lf 1646665) (lf 1646665)) (node (lf 7449927751) (lf 954868681635692608) (lf 7449927751) (lf 7449927751))) (node (node (lf 95118293049477) (lf 3309923) (lf 6124994650483552600078) (lf 95118293049477)) (node (lf 1466419) (lf 963882476215304259) (lf 1466419) (lf 1466419)) (node (lf 16040648847) (lf 109962706092076) (lf 16040648847) (lf 16040648847)) (node (lf 17114718443) (lf 118756382826504) (lf 17114718443) (lf 17114718443))) (node (node (lf 2080563219) (lf 112163272884240) (lf 9076861025044543668262) (lf 2080563219)) (node (lf 7010591510958326464662) (lf 12214255632) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9076798002144061571222) (lf 17046683760) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 17114783959) (lf 1130500273425743892) (lf 17114783959) (lf 17114783959))) (node (node (lf 123158188507292) (lf 89620801781790) (lf 123158188507292) (lf 123158188507292)) (node (lf 1564735) (lf 1144030862041055248) (lf 1564735) (lf 1564735)) (node (lf 15101321431) (lf 9298113871936450363438) (lf 15101321431) (lf 15101321431)) (node (lf 3162371) (lf 138003206242352) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1543577607) (lf 3408193) (lf 8707502788712033533960) (lf 1543577607)) (node (lf 61026184060967) (lf 98966986162228) (lf 61026184060967) (lf 61026184060967)) (node (lf 14564270277) (lf 7895981169550786134046) (lf 14564270277) (lf 14564270277)) (node (lf 1908841) (lf 954873079682203720) (lf 1908841) (lf 1908841))) (node (node (lf 9961448981879765196806) (lf 3457393) (lf 6789140490831622602772) (lf 9961448981879765196806)) (node (lf 93089501971846011145191444) (lf 1144030864524427348) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1744981) (lf 109963242962996) (lf 1744981) (lf 1744981)) (node (lf 7584194609) (lf 747682759690207244) (lf 7584194609) (lf 7584194609))) (node (node (lf 963870386419851410) (lf 10940022812) (lf 1062968271664152632) (lf 963870386419851410)) (node (lf 105565532897460) (lf 954857684640038928) (lf 105565532897460) (lf 105565532897460)) (node (lf 778323) (lf 7896071249239915102252) (lf 778323) (lf 778323)) (node (lf 16577667257) (lf 1130500273559961622) (lf 16577667257) (lf 16577667257))) (node (node (lf 10773348927598900822020) (lf 13422362691) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12819292319) (lf 117658213859356) (lf 12819292319) (lf 12819292319)) (node (lf 942181) (lf 9371810779537410097204) (lf 942181) (lf 942181)) (node (lf 3326217) (lf 1044936279022436408) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11208417415) (lf 3375433) (lf 8560081958509419560968) (lf 11208417415)) (node (lf 96218744414351) (lf 1135007172595253302) (lf 96218744414351) (lf 96218744414351)) (node (lf 59928551710789) (lf 8264961087021922041886) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040943787) (lf 9371909871923351961676) (lf 16040943787) (lf 16040943787))) (node (node (lf 1543675923) (lf 3219847) (lf 8707908119275567382548) (lf 1543675923)) (node (lf 6936804533563976614036) (lf 1144037463741677664) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 134704738771093) (lf 116561118134336) (lf 134704738771093) (lf 134704738771093)) (node (lf 13724936101522781798452) (lf 1130534357749841932) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1302683) (lf 954852741669879836) (lf 1108004268877463622) (lf 1302683)) (node (lf 1564851) (lf 918833285130780688) (lf 1564851) (lf 1564851)) (node (lf 2056403) (lf 1135001672419770412) (lf 2056403) (lf 2056403)) (node (lf 2056427) (lf 828752501791981604) (lf 2056427) (lf 2056427))) (node (node (lf 100617059360903) (lf 17047249022) (lf 100617059360903) (lf 100617059360903)) (node (lf 614467) (lf 9297942725255005323292) (lf 614467) (lf 614467)) (node (lf 1925315) (lf 1008905280094470196) (lf 1925315) (lf 1925315)) (node (lf 3490073) (lf 1071964473856475204) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1204363) (lf 3162407) (lf 134154915053595) (lf 1204363)) (node (lf 24741897609229) (lf 878301994572759086) (lf 24741897609229) (lf 24741897609229)) (node (lf 8412634141899923931268) (lf 7527172387765978988572) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906676933) (lf 1135007169977909302) (lf 15906676933) (lf 15906676933))) (node (node (lf 42332338626571) (lf 3391835) (lf 8559955859918876213260) (lf 42332338626571)) (node (lf 62125695672337) (lf 918844286085726280) (lf 62125695672337) (lf 62125695672337)) (node (lf 1663175) (lf 9298077834343338311710) (lf 1663175) (lf 1663175)) (node (lf 1135037413930598604) (lf 698136016694919176) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 117108525670547) (lf 95668450738192) (lf 972886382169604132) (lf 117108525670547)) (node (lf 93696104730988573316399126) (lf 1144000075715018768) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 119311441748167) (lf 123159530176596) (lf 119311441748167) (lf 119311441748167)) (node (lf 69826975260759) (lf 1062934733740933134) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 10551960982613777399822) (lf 819741998096760862) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8389107757) (lf 963880277192015888) (lf 8389107757) (lf 8389107757)) (node (lf 16980353237) (lf 9298023799943902789678) (lf 16980353237) (lf 16980353237)) (node (lf 9408965512754617893054) (lf 1062940781927301158) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 10000343173) (lf 3506485) (lf 1130537662861443182) (lf 10000343173)) (node (lf 103915728511117) (lf 1144009973803499566) (lf 103915728511117) (lf 103915728511117)) (node (lf 57729259970569) (lf 9372080982320913285148) (lf 57729259970569) (lf 57729259970569)) (node (lf 6912794663) (lf 963875880890449984) (lf 6912794663) (lf 6912794663))) (node (node (lf 774704907278172292) (lf 3228009) (lf 6493992582353198022670) (lf 774704907278172292)) (node (lf 12148170899) (lf 1135019264605519939) (lf 12148170899) (lf 12148170899)) (node (lf 1843401) (lf 11543642156) (lf 1843401) (lf 1843401)) (node (lf 140203773452463) (lf 1044920334828765192) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 30238650327059) (lf 117653516083216) (lf 972886382974910512) (lf 30238650327059)) (node (lf 9076653869361651826838) (lf 14227767312) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123709622509781) (lf 7527055302971760164908) (lf 123709622509781) (lf 123709622509781)) (node (lf 16577650871) (lf 882790749048438804) (lf 16577650871) (lf 16577650871))) (node (node (lf 303139) (lf 1144003926154002462) (lf 303139) (lf 303139)) (node (lf 8523358271) (lf 139646433361936) (lf 8523358271) (lf 8523358271)) (node (lf 14967038111) (lf 9371909855430677545006) (lf 14967038111) (lf 14967038111)) (node (lf 3293443) (lf 1130533260654116912) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2617368583) (lf 3522881) (lf 972858892499451912) (lf 2617368583)) (node (lf 61026049777679) (lf 1144013269854871604) (lf 61026049777679) (lf 61026049777679)) (node (lf 15638143177) (lf 7895990176750040891422) (lf 15638143177) (lf 15638143177)) (node (lf 1621353597059760200) (lf 1008916275210747976) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 10671480967) (lf 3228021) (lf 9002758786880050085908) (lf 10671480967)) (node (lf 93091568025198314593222676) (lf 117655261069379) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 12544200348022960848916) (lf 12080513076) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16577896691) (lf 1130500272888872972) (lf 16577896691) (lf 16577896691))) (node (node (lf 3825393685) (lf 878296495806578716) (lf 9076861034940148318264) (lf 3825393685)) (node (lf 1007677) (lf 1144008871808172048) (lf 1007677) (lf 1007677)) (node (lf 679963) (lf 900814490990870572) (lf 679963) (lf 679963)) (node (lf 15638143161) (lf 1130512368188047382) (lf 15638143161) (lf 15638143161))) (node (node (lf 810742502000967812) (lf 14228414548) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 17114325151) (lf 139648446742556) (lf 17114325151) (lf 17114325151)) (node (lf 942187) (lf 900818889037381684) (lf 942187) (lf 942187)) (node (lf 3211535) (lf 1098979474550980664) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1122313) (lf 3375437) (lf 972886380290555912) (lf 1122313)) (node (lf 131403384938639) (lf 900825483422752832) (lf 131403384938639) (lf 131403384938639)) (node (lf 59928551661581) (lf 7379562407478526738462) (lf 59928551661581) (lf 59928551661581)) (node (lf 68727060930637) (lf 963886876006727764) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 14161191059) (lf 3506557) (lf 6789194535126662774806) (lf 14161191059)) (node (lf 9002857884217955877012) (lf 139648916504688) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9003002018649834406084) (lf 138551351017536) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16980549875) (lf 698139315632504846) (lf 16980549875) (lf 16980549875))) (node (node (lf 10478020865789331144716) (lf 1008892084880957468) (lf 1108013066178445416) (lf 10478020865789331144716)) (node (lf 1466539) (lf 1144013269854748688) (lf 1466539) (lf 1466539)) (node (lf 9224371956932425629850) (lf 7379508373079091216430) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 114852565098911132447113276) (lf 118758262923300) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1035927981531652258) (lf 878297596391964716) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1663171) (lf 7527082315773431414812) (lf 1663171) (lf 1663171)) (node (lf 1876069) (lf 7527136373262611120182) (lf 1876069) (lf 1876069)) (node (lf 3440925) (lf 118760544624710) (lf 3440925) (lf 3440925)))))) (node (node (node (node (node (lf 548875) (lf 3408159) (lf 1130533262130511942) (lf 548875)) (node (lf 3154485291) (lf 918828887084392492) (lf 3154485291) (lf 3154485291)) (node (lf 46734143692805) (lf 9371756723147742019612) (lf 46734143692805) (lf 46734143692805)) (node (lf 7852630117) (lf 7896107283534492270646) (lf 7852630117) (lf 7852630117))) (node (node (lf 109960357789828) (lf 3375445) (lf 1108004264716713992) (lf 109960357789828)) (node (lf 8781505959783715618958) (lf 963875884313002048) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 12249124504285601153036) (lf 9298023791147809767454) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 110016382146554406048989228) (lf 1008923971792142422) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1220629) (lf 3178881) (lf 972878684648570902) (lf 1220629)) (node (lf 34638441930775) (lf 711654505045000208) (lf 34638441930775) (lf 34638441930775)) (node (lf 9003002018649834291348) (lf 123158724870216) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16980549861) (lf 1130494775464869902) (lf 16980549861) (lf 16980549861))) (node (node (lf 10537312397) (lf 1144003926019784732) (lf 1108019663248212084) (lf 10537312397)) (node (lf 2056347) (lf 100063074762768) (lf 2056347) (lf 2056347)) (node (lf 6510321693) (lf 9371756733043346669614) (lf 6510321693) (lf 6510321693)) (node (lf 1139548161054572732) (lf 792724804284579878) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 1089541) (lf 3391789) (lf 1071984265065775208) (lf 1089541)) (node (lf 59926403915789) (lf 900815587818102830) (lf 59926403915789) (lf 59926403915789)) (node (lf 12027736542807803314182) (lf 918820093407363100) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 9003074085041038983332) (lf 9371846814931498893376) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 42334217805837) (lf 3375457) (lf 972878683977482252) (lf 42334217805837)) (node (lf 11216124835161333678096) (lf 109958679560259) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1630351) (lf 9371909846634584522782) (lf 1630351) (lf 1630351)) (node (lf 1135037413527748780) (lf 1130494775062216712) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 810733704834072708) (lf 100060054863888) (lf 8707908128071660404772) (lf 810733704834072708)) (node (lf 135802102669479) (lf 900806791724777488) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804116164807) (lf 14362214486) (lf 135804116164807) (lf 135804116164807)) (node (lf 13798732086116386258998) (lf 1130538755930636302) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 8191210140077751713934) (lf 918821190502998046) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 16980123837) (lf 1008918473160097808) (lf 16980123837) (lf 16980123837)) (node (lf 9298167940976408625308) (lf 9298059828740921819182) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 8523751489) (lf 828759098861748272) (lf 8523751489) (lf 8523751489)))) (node (node (node (lf 13221601413) (lf 3522871) (lf 5534653800828964536328) (lf 13221601413)) (node (lf 8707655931444491223180) (lf 900818886352986164) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 13490512069) (lf 117658348077086) (lf 13490512069) (lf 13490512069)) (node (lf 16577847527) (lf 9371954901322555981888) (lf 16577847527) (lf 16577847527))) (node (node (lf 918828892453707908) (lf 3195245) (lf 1108004265119367182) (lf 918828892453707908)) (node (lf 1482805) (lf 963886874261880899) (lf 1482805) (lf 1482805)) (node (lf 7718232147) (lf 109962840309806) (lf 7718232147) (lf 7718232147)) (node (lf 7584211053) (lf 1130537656016338952) (lf 7584211053) (lf 7584211053))) (node (node (lf 118209782145171) (lf 7516741648) (lf 1098997068146311216) (lf 118209782145171)) (node (lf 4362543159) (lf 17046683664) (lf 4362543159) (lf 4362543159)) (node (lf 15101272277) (lf 7527082324569524437036) (lf 15101272277) (lf 15101272277)) (node (lf 140204310192311) (lf 1044920335634071572) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1368227) (lf 13087653934) (lf 1368227) (lf 1368227)) (node (lf 8523341871) (lf 9297870667660967264284) (lf 8523341871) (lf 8523341871)) (node (lf 193520556818524) (lf 9371765743541136310324) (lf 193520556818524) (lf 193520556818524)) (node (lf 3482023) (lf 1130538758212337712) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9597689991) (lf 3293509) (lf 972867688592605192) (lf 9597689991)) (node (lf 97318524510375) (lf 918834390481076278) (lf 97318524510375) (lf 97318524510375)) (node (lf 1679563) (lf 7084360459103108497438) (lf 1679563) (lf 1679563)) (node (lf 128108541542600) (lf 9372081006510169096264) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 26939175854093) (lf 3228023) (lf 8560172037099036901396) (lf 26939175854093)) (node (lf 134702322573461) (lf 123152819290179) (lf 134702322573461) (lf 134702322573461)) (node (lf 119311307530389) (lf 112162400469046) (lf 119311307530389) (lf 119311307530389)) (node (lf 16309182643) (lf 1130512367516958732) (lf 16309182643) (lf 16309182643))) (node (node (lf 153935386165268) (lf 819744752848519196) (lf 1098997069488488516) (lf 153935386165268)) (node (lf 1007667) (lf 918829986595848208) (lf 1007667) (lf 1007667)) (node (lf 2056413) (lf 9298077842039919706156) (lf 2056413) (lf 2056413)) (node (lf 135255501242552) (lf 1130531059885998102) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 1368103) (lf 1335408) (lf 1368103) (lf 1368103)) (node (lf 12953575601) (lf 7822194192156302082076) (lf 12953575601) (lf 12953575601)) (node (lf 1876163) (lf 918833287546896436) (lf 1876163) (lf 1876163)) (node (lf 3457297) (lf 1130512371275055172) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1204357) (lf 3522847) (lf 1130538759688732742) (lf 1204357)) (node (lf 11745468587) (lf 1008900885470511148) (lf 11745468587) (lf 11745468587)) (node (lf 117111747322053) (lf 9297978754052024352796) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852564517) (lf 9298077847537477845046) (lf 7852564517) (lf 7852564517))) (node (node (lf 1006739467) (lf 3359063) (lf 6124958620587021942796) (lf 1006739467)) (node (lf 26941189365777) (lf 105560633008192) (lf 26941189365777) (lf 26941189365777)) (node (lf 14832738501) (lf 7896107270340352737310) (lf 14832738501) (lf 14832738501)) (node (lf 139104127639757) (lf 9372081014206750490710) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1946329093) (lf 89620801110032) (lf 1062968269382451222) (lf 1946329093)) (node (lf 30239992635415) (lf 819740897712504848) (lf 30239992635415) (lf 30239992635415)) (node (lf 65426780905495) (lf 116561923440716) (lf 65426780905495) (lf 65426780905495)) (node (lf 16443547829) (lf 1130511268139532302) (lf 16443547829) (lf 16443547829))) (node (node (lf 14832345229) (lf 774708756708950046) (lf 9076870070726705397868) (lf 14832345229)) (node (lf 4362575917) (lf 918839882200645648) (lf 4362575917) (lf 4362575917)) (node (lf 8389369933) (lf 819750797209681966) (lf 8389369933) (lf 8389369933)) (node (lf 8523800687) (lf 1130511269750145062) (lf 8523800687) (lf 8523800687)))) (node (node (node (lf 4630585349) (lf 3506479) (lf 1108013062084804712) (lf 4630585349)) (node (lf 90673421238059478307602444) (lf 963865983540813870) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 15503909063) (lf 9298113862040845713436) (lf 15503909063) (lf 15503909063)) (node (lf 7047274567) (lf 9298077853035035983936) (lf 7047274567) (lf 7047274567))) (node (node (lf 95118293049483) (lf 3514795) (lf 9076861010750892507148) (lf 95118293049483)) (node (lf 105564995961004) (lf 954875276826345507) (lf 105564995961004) (lf 105564995961004)) (node (lf 13624729743) (lf 95669054717996) (lf 13624729743) (lf 13624729743)) (node (lf 13503584177088541573222) (lf 1130511267736879112) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 7822230220957683957892) (lf 109962102112272) (lf 1071975469710950438) (lf 7822230220957683957892)) (node (lf 105015642742935) (lf 11543085072) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804116066455) (lf 138553498501216) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577880279) (lf 747682760227078164) (lf 16577880279) (lf 16577880279))) (node (node (lf 15101075613) (lf 963857187447791646) (lf 15101075613) (lf 15101075613)) (node (lf 12684992669) (lf 1008922871206674448) (lf 12684992669) (lf 12684992669)) (node (lf 8523604055) (lf 9371864819434403758126) (lf 8523604055) (lf 8523604055)) (node (lf 8389402689) (lf 891809493645049904) (lf 8389402689) (lf 8389402689)))) (node (node (node (lf 7231862348606289805445) (lf 3506491) (lf 5534662808028219293704) (lf 7231862348606289805445)) (node (lf 1433647) (lf 963869287243235380) (lf 1433647) (lf 1433647)) (node (lf 15638012103) (lf 139648580960286) (lf 15638012103) (lf 15638012103)) (node (lf 16577781927) (lf 7822338331533634011208) (lf 16577781927) (lf 16577781927))) (node (node (lf 81604190059559036492267526) (lf 3285391) (lf 972859992816402452) (lf 81604190059559036492267526)) (node (lf 64325255864357) (lf 1135023665269669972) (lf 64325255864357) (lf 64325255864357)) (node (lf 16309215443) (lf 139649654702126) (lf 16309215443) (lf 16309215443)) (node (lf 7584210993) (lf 666609718919331852) (lf 7584210993) (lf 7584210993))) (node (node (lf 118209782145159) (lf 139646432993296) (lf 9076861030542101807152) (lf 118209782145159)) (node (lf 12416639157) (lf 864785690750451728) (lf 12416639157) (lf 12416639157)) (node (lf 761939) (lf 9371756731943835041836) (lf 761939) (lf 761939)) (node (lf 16577896633) (lf 738675561106538518) (lf 16577896633) (lf 16577896633))) (node (node (lf 29140078338053) (lf 13087801408) (lf 29140078338053) (lf 29140078338053)) (node (lf 12953575583) (lf 109961632350236) (lf 12953575583) (lf 12953575583)) (node (lf 1843417) (lf 7896071253637961613364) (lf 1843417) (lf 1843417)) (node (lf 3211529) (lf 1130512370469748792) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10134610055) (lf 3227975) (lf 7231916385199915925512) (lf 10134610055)) (node (lf 97318524477583) (lf 1008906383028650038) (lf 97318524477583) (lf 97318524477583)) (node (lf 1663115) (lf 7084369466302363254814) (lf 1663115) (lf 1663115)) (node (lf 15906726091) (lf 9371900864724097204300) (lf 15906726091) (lf 15906726091))) (node (node (lf 1225005488064806920) (lf 3342711) (lf 1071975468502990868) (lf 1225005488064806920)) (node (lf 134702591025301) (lf 1135030264486920288) (lf 134702591025301) (lf 134702591025301)) (node (lf 121510599237781) (lf 139650191573046) (lf 121510599237781) (lf 121510599237781)) (node (lf 68727329415221) (lf 1130531059214909452) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 253979) (lf 900805692213452828) (lf 1062968272603676742) (lf 253979)) (node (lf 1548459) (lf 819754091852234768) (lf 1548459) (lf 1548459)) (node (lf 2056415) (lf 9371900847131911159852) (lf 2056415) (lf 2056415)) (node (lf 2072827) (lf 1130538756467507222) (lf 2072827) (lf 2072827))) (node (node (lf 10847144907794593103878) (lf 16913031292) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 869299194305118384) (lf 7084333436405832597532) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1892547) (lf 9298113875234985246772) (lf 1892547) (lf 1892547)) (node (lf 3408153) (lf 1130531062973005892) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1204359) (lf 3260709) (lf 138004548747372) (lf 1204359)) (node (lf 8633859947400709554314) (lf 1144008874291871788) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 117111747289221) (lf 864776897878818844) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638241477) (lf 1008906379606097974) (lf 15638241477) (lf 15638241477))) (node (node (lf 7453250302387237781643) (lf 3490135) (lf 6493920523659648335884) (lf 7453250302387237781643)) (node (lf 62125695688721) (lf 1135014321366990912) (lf 62125695688721) (lf 62125695688721)) (node (lf 15906480269) (lf 7822338308443889827870) (lf 15906480269) (lf 15906480269)) (node (lf 139104127590573) (lf 1144052852273938544) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 29139004465157) (lf 94568939094032) (lf 9076861016248450646038) (lf 29139004465157)) (node (lf 93696104730989123407855638) (lf 954848888546885648) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12618104419007622332438) (lf 138552156323916) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 139104664330421) (lf 138003205963790) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10551816850382935736334) (lf 810737553727979550) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4094074909) (lf 1144019866924613648) (lf 4094074909) (lf 4094074909)) (node (lf 16980386013) (lf 7822284274044454305838) (lf 16980386013) (lf 16980386013)) (node (lf 1148555360443678910) (lf 138003206160422) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 4630683653) (lf 3375413) (lf 1108015261108060268) (lf 4630683653)) (node (lf 103915728511141) (lf 95665028358190) (lf 103915728511141) (lf 103915728511141)) (node (lf 57729259987013) (lf 9371909845535072895004) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449927719) (lf 9298113881832055013440) (lf 7449927719) (lf 7449927719))) (node (node (lf 112710479093893) (lf 3342691) (lf 6493929531958414721038) (lf 112710479093893)) (node (lf 3691421747) (lf 1008918473160097859) (lf 3691421747) (lf 3691421747)) (node (lf 1071978770662473870) (lf 112161729380396) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 140203773485231) (lf 118757658787848) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 3691241495) (lf 116559171977232) (lf 7305793455477668479024) (lf 3691241495)) (node (lf 9076653869361651925158) (lf 12885426192) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076770979996205891734) (lf 139654889193596) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17114783927) (lf 828747553519894548) (lf 17114783927) (lf 17114783927))) (node (node (lf 123158188507292) (lf 86868935335966) (lf 123158188507292) (lf 123158188507292)) (node (lf 4362592311) (lf 123152819290128) (lf 4362592311) (lf 4362592311)) (node (lf 17114603743) (lf 9371900848231422787630) (lf 17114603743) (lf 17114603743)) (node (lf 3187075) (lf 1044931880975925296) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2617319431) (lf 3440961) (lf 9076437670186895654920) (lf 2617319431)) (node (lf 61026184060943) (lf 98963563241524) (lf 61026184060943) (lf 61026184060943)) (node (lf 15638012101) (lf 774706004842872862) (lf 15638012101) (lf 15638012101)) (node (lf 13282160193960349040712) (lf 9371900862525073948744) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 9961448981879698046982) (lf 3482023) (lf 972867689397911572) (lf 9961448981879698046982)) (node (lf 93091568025198314593337380) (lf 1144030862041055299) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 64327672045637) (lf 112162266251316) (lf 64327672045637) (lf 64327672045637)) (node (lf 7584161841) (lf 1130494775330652172) (lf 7584161841) (lf 7584161841))) (node (node (lf 963870385950048390) (lf 10469531676) (lf 1071975470918910008) (lf 963870385950048390)) (node (lf 516157) (lf 1008900880973791248) (lf 516157) (lf 516157)) (node (lf 778315) (lf 864785693971841068) (lf 778315) (lf 778315)) (node (lf 16443580633) (lf 828747553654112278) (lf 16443580633) (lf 16443580633))) (node (node (lf 125906229502117) (lf 13423370312) (lf 125906229502117) (lf 125906229502117)) (node (lf 17114325175) (lf 123155772080156) (lf 17114325175) (lf 17114325175)) (node (lf 827459) (lf 7527172400960118521908) (lf 827459) (lf 827459)) (node (lf 3195149) (lf 1130531062167699512) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13355901063) (lf 3408201) (lf 972878683709046792) (lf 13355901063)) (node (lf 131403384971431) (lf 1135007169977540662) (lf 131403384971431) (lf 131403384971431)) (node (lf 42336231399437) (lf 819742001116659742) (lf 42336231399437) (lf 42336231399437)) (node (lf 9224444023324234301610) (lf 1135019264605814860) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 82814444134824463330082835) (lf 3391869) (lf 8781695095570539806740) (lf 82814444134824463330082835)) (node (lf 9002857885867424759972) (lf 138549404860528) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134705007206597) (lf 117660629778496) (lf 134705007206597) (lf 134705007206597)) (node (lf 13724936101522781667380) (lf 1098963530625744908) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 1269907) (lf 954848888547205148) (lf 9076861042636729712710) (lf 1269907)) (node (lf 1564843) (lf 954862082686615568) (lf 1564843) (lf 1564843)) (node (lf 1728667) (lf 1144008871808729132) (lf 1728667) (lf 1728667)) (node (lf 2072701) (lf 882795697320525860) (lf 2072701) (lf 2072701))) (node (node (lf 127005875364007) (lf 783720896249823267) (lf 127005875364007) (lf 127005875364007)) (node (lf 680003) (lf 9371729701549977747484) (lf 680003) (lf 680003)) (node (lf 1925283) (lf 1135006070466281524) (lf 1925283) (lf 1925283)) (node (lf 3522841) (lf 1130534361507938372) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1335435) (lf 3211559) (lf 138005085618292) (lf 1335435)) (node (lf 59926403964965) (lf 864786796906020910) (lf 59926403964965) (lf 59926403964965)) (node (lf 8412670170696942895236) (lf 7822320292945868685340) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906676901) (lf 7527172407557188288576) (lf 15906676901) (lf 15906676901))) (node (node (lf 42333143932939) (lf 3440987) (lf 8781316788803793485836) (lf 42333143932939)) (node (lf 62126769446929) (lf 918844280247222339) (lf 62126769446929) (lf 62126769446929)) (node (lf 1958091) (lf 9371864810638310735902) (lf 1958091) (lf 1958091)) (node (lf 1135037413930598572) (lf 1130481580922486792) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 117110136283283) (lf 95662008287248) (lf 1062968270321975332) (lf 117110136283283)) (node (lf 101717107957927) (lf 10603446288) (lf 101717107957927) (lf 101717107957927)) (node (lf 122610110881991) (lf 14227996756) (lf 122610110881991) (lf 122610110881991)) (node (lf 69826975260727) (lf 1130533258372415502) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 10671546511) (lf 864780749256523806) (lf 10671546511) (lf 10671546511)) (node (lf 8389107741) (lf 109958679560208) (lf 8389107741) (lf 8389107741)) (node (lf 14832803997) (lf 9371810776238875213870) (lf 14832803997) (lf 14832803997)) (node (lf 8523849841) (lf 1130533259983028262) (lf 8523849841) (lf 8523849841)))) (node (node (node (lf 11074084997) (lf 3359031) (lf 1108016360619688046) (lf 11074084997)) (node (lf 130304007577741) (lf 819754099167117364) (lf 130304007577741) (lf 130304007577741)) (node (lf 1477220814650114056) (lf 94568603549726) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 16040927463) (lf 9298122889031309770816) (lf 16040927463) (lf 16040927463))) (node (node (lf 918820095354028164) (lf 3260777) (lf 972868788506902542) (lf 918820095354028164)) (node (lf 16308936883) (lf 1135019269370642508) (lf 16308936883) (lf 16308936883)) (node (lf 15101173961) (lf 138550008840236) (lf 15101173961) (lf 15101173961)) (node (lf 16040911023) (lf 1130531058946473992) (lf 16040911023) (lf 16040911023))) (node (node (lf 47830836371475) (lf 117660831105040) (lf 8560181059691454447664) (lf 47830836371475)) (node (lf 9076653868811560468630) (lf 14362001424) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14564384981) (lf 7895990184446622285868) (lf 14564384981) (lf 14564384981)) (node (lf 140204310421719) (lf 891797948303196180) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 319523) (lf 1144001175226966046) (lf 319523) (lf 319523)) (node (lf 4228309039) (lf 1144052852273938448) (lf 4228309039) (lf 4228309039)) (node (lf 2089183) (lf 9371954891426951331886) (lf 2089183) (lf 2089183)) (node (lf 3318163) (lf 1071953478740197424) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4764852231) (lf 3547567) (lf 8707529810309797806088) (lf 4764852231)) (node (lf 91276186993368266130636814) (lf 864791194952532022) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 14564270217) (lf 8264925058224903012382) (lf 14564270217) (lf 14564270217)) (node (lf 1621357445551800392) (lf 9298167929425630068808) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 11745222791) (lf 3277173) (lf 972874286467776532) (lf 11745222791)) (node (lf 101716973740197) (lf 1135024764781297750) (lf 101716973740197) (lf 101716973740197)) (node (lf 12544308438262509879316) (lf 138550545711156) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16443662547) (lf 828747552983023628) (lf 16443662547) (lf 16443662547))) (node (node (lf 3825393673) (lf 783715955829489692) (lf 972886384317087812) (lf 3825393673)) (node (lf 516147) (lf 810743593928343568) (lf 516147) (lf 516147)) (node (lf 104576584825608356753915930) (lf 9371846803936382615596) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 135256306680024) (lf 118757658902550) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 1026919682631049378) (lf 15033172003) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1581121) (lf 6641602571436743295004) (lf 1581121) (lf 1581121)) (node (lf 106994141370981130044981282) (lf 9298059832039456702516) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3244303) (lf 1130537659237564472) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4899086345) (lf 3391821) (lf 1044953869933412360) (lf 4899086345)) (node (lf 7010555477762724118670) (lf 918839888039215168) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 59929625468941) (lf 7527136360068471586846) (lf 59929625468941) (lf 59929625468941)) (node (lf 68727060930605) (lf 9371909876321398472788) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 12013723795) (lf 3539325) (lf 7231916392896497319958) (lf 12013723795)) (node (lf 9002857885867424645268) (lf 139646433361987) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 8117540287063797563540) (lf 139650862661696) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16443662549) (lf 698140415144149006) (lf 16443662549) (lf 16443662549))) (node (node (lf 10478164980977407000588) (lf 89620667564060) (lf 1071986468182671468) (lf 10478164980977407000588)) (node (lf 1466523) (lf 864791188308672528) (lf 1466523) (lf 1466523)) (node (lf 1810525) (lf 7527082325669036064814) (lf 1810525) (lf 1810525)) (node (lf 139104664527069) (lf 1044925283906158628) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1035923583015338118) (lf 810742501865848876) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1728707) (lf 7822230220953321111580) (lf 1728707) (lf 1728707)) (node (lf 7315726437) (lf 7896071254737473241142) (lf 7315726437) (lf 7315726437)) (node (lf 3473693) (lf 138003206422598) (lf 3473693) (lf 3473693)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3440927) (lf 1071965573368102982) (lf 77978150488493595035746308)) (node (lf 3020251147) (lf 918841537910636588) (lf 3020251147) (lf 3020251147)) (node (lf 97926681079912863791333380) (lf 7527091322972686172188) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315693637) (lf 9371846809433940754486) (lf 7315693637) (lf 7315693637))) (node (node (lf 109960357789828) (lf 3391829) (lf 8781713103371979554824) (lf 109960357789828)) (node (lf 8781505959233624260750) (lf 963875879145463872) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12249124504285601103884) (lf 9371810767442782191646) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 110016824881924623630434348) (lf 9298167937122211463254) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 1946329107) (lf 3244417) (lf 972885281718435862) (lf 1946329107)) (node (lf 31339772698647) (lf 10469212176) (lf 31339772698647) (lf 31339772698647)) (node (lf 1761367) (lf 13422690376) (lf 1761367) (lf 1761367)) (node (lf 16980549845) (lf 792718756098211854) (lf 16980549845) (lf 16980549845))) (node (node (lf 12684861589) (lf 1144000075715338268) (lf 8781713156148537688168) (lf 12684861589)) (node (lf 9224227824150015983770) (lf 1135007169977434128) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6241820749) (lf 7379517380278345973806) (lf 6241820749) (lf 6241820749)) (node (lf 1139548160517701820) (lf 1130500274633703462) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 872488965) (lf 3457325) (lf 1130534363923857512) (lf 872488965)) (node (lf 90673421238059478307651620) (lf 918829992434565166) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 98531217821732469624815622) (lf 9298077833243826683932) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892455) (lf 7822338327135587500096) (lf 1892455) (lf 1892455))) (node (node (lf 80999653353768227677749252) (lf 3408225) (lf 972885281047347212) (lf 80999653353768227677749252)) (node (lf 11216124835161333661712) (lf 109964249923656) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 1826959) (lf 1134993975838375966) (lf 1826959) (lf 1826959)) (node (lf 1957999) (lf 792718755695558664) (lf 1957999) (lf 1957999))) (node (node (lf 954848892909928580) (lf 107214597963792) (lf 9076861023945032040484) (lf 954848892909928580)) (node (lf 100617327796375) (lf 918821190502694928) (lf 100617327796375) (lf 100617327796375)) (node (lf 118211661586583) (lf 138552827412566) (lf 118211661586583) (lf 118211661586583)) (node (lf 13798700558169410289718) (lf 698140415546802196) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 12953313437) (lf 954852741804097566) (lf 12953313437) (lf 12953313437)) (node (lf 12685058221) (lf 112157702848528) (lf 12685058221) (lf 12685058221)) (node (lf 6510338135) (lf 9371846805035894243374) (lf 6510338135) (lf 6510338135)) (node (lf 8523620417) (lf 1130504673351368752) (lf 8523620417) (lf 8523620417)))) (node (node (node (lf 11074183301) (lf 3277113) (lf 6124949611188743929864) (lf 11074183301)) (node (lf 8707709976289488486540) (lf 918833290969448500) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 119310502125765) (lf 123155906297886) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040911047) (lf 1135012667536048192) (lf 16040911047) (lf 16040911047))) (node (node (lf 1171471) (lf 3244397) (lf 8707908115977032499214) (lf 1171471)) (node (lf 29140480991253) (lf 1008922871206674499) (lf 29140480991253) (lf 29140480991253)) (node (lf 14430150867) (lf 112161863598126) (lf 14430150867) (lf 14430150867)) (node (lf 62129856946225) (lf 1130538755527983112) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 100615985488007) (lf 138549404860432) (lf 8707908134668730171440) (lf 100615985488007)) (node (lf 4362543157) (lf 783720896249823248) (lf 4362543157) (lf 4362543157)) (node (lf 14564368585) (lf 7822230229749414133804) (lf 14564368585) (lf 14564368585)) (node (lf 9372058511608756486326) (lf 1130531059751780372) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1400995) (lf 12080930868) (lf 1400995) (lf 1400995)) (node (lf 8523341855) (lf 9371657643955939688476) (lf 8523341855) (lf 8523341855)) (node (lf 1843423) (lf 7379562419573154644020) (lf 1843423) (lf 1843423)) (node (lf 3514795) (lf 882806692436803640) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10134560903) (lf 3342661) (lf 8707601867903835865096) (lf 10134560903)) (node (lf 97318524510351) (lf 918834384642531382) (lf 97318524510351) (lf 97318524510351)) (node (lf 15772262603) (lf 7379508364282998194206) (lf 15772262603) (lf 15772262603)) (node (lf 7449976939) (lf 7896161338824648720460) (lf 7449976939) (lf 7449976939))) (node (node (lf 26939175854089) (lf 3252619) (lf 8781532965983954173972) (lf 26939175854089)) (node (lf 103916265447573) (lf 123158389456992) (lf 103916265447573) (lf 103916265447573)) (node (lf 134704470319301) (lf 123157516910646) (lf 134704470319301) (lf 134704470319301)) (node (lf 9224480056519836713138) (lf 118757658820620) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 153935386165256) (lf 819740898585133084) (lf 1108004268743245892) (lf 153935386165256)) (node (lf 94905178124558540946620442) (lf 95665028186128) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1810587) (lf 9371864818334892130348) (lf 1810587) (lf 1810587)) (node (lf 134155989614776) (lf 1071941933532561430) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 30239724199943) (lf 1597552) (lf 30239724199943) (lf 30239724199943)) (node (lf 12953559225) (lf 7895981168451274506268) (lf 12953559225) (lf 12953559225)) (node (lf 1876131) (lf 9298077846437966217268) (lf 1876131) (lf 1876131)) (node (lf 3522833) (lf 118760410406980) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1335429) (lf 3178789) (lf 127557845606504) (lf 1335429)) (node (lf 11611234443) (lf 94565516730412) (lf 11611234443) (lf 11611234443)) (node (lf 125907840344261) (lf 7527136358968959959068) (lf 125907840344261) (lf 125907840344261)) (node (lf 6778560549) (lf 8265105215404137693238) (lf 6778560549) (lf 6778560549))) (node (node (lf 9597722763) (lf 3408215) (lf 972855594232954892) (lf 9597722763)) (node (lf 62125695688749) (lf 107215269527616) (lf 62125695688749) (lf 62125695688749)) (node (lf 15906480325) (lf 900806794409476126) (lf 15906480325) (lf 15906480325)) (node (lf 139104127639725) (lf 1135030259722092640) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 3557007381) (lf 86865915133968) (lf 1071975468637208598) (lf 3557007381)) (node (lf 65424633159703) (lf 864776894657298448) (lf 65424633159703) (lf 65424633159703)) (node (lf 12618104422856248672326) (lf 117661435084876) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16443416757) (lf 891797947900542990) (lf 16443416757) (lf 16443416757))) (node (node (lf 103914386137229) (lf 783715955963707422) (lf 9076897092324469669996) (lf 103914386137229)) (node (lf 4362575901) (lf 954868679756480528) (lf 4362575901) (lf 4362575901)) (node (lf 6241755165) (lf 9297978763947629002798) (lf 6241755165) (lf 6241755165)) (node (lf 8523800671) (lf 891803996086911014) (lf 8523800671) (lf 8523800671)))) (node (node (node (lf 2483134469) (lf 3178801) (lf 1130538761970434152) (lf 2483134469)) (node (lf 97318390292645) (lf 963877534318641198) (lf 97318390292645) (lf 97318390292645)) (node (lf 14430036103) (lf 9371900838335818137628) (lf 14430036103) (lf 14430036103)) (node (lf 7047274535) (lf 9371864829330008408128) (lf 7047274535) (lf 7047274535))) (node (node (lf 112710479093899) (lf 3162467) (lf 6493920524759159963662) (lf 112710479093899)) (node (lf 12886352046) (lf 954875282128011340) (lf 12886352046) (lf 12886352046)) (node (lf 16040681615) (lf 98967589650476) (lf 16040681615) (lf 16040681615)) (node (lf 13503521126143666995246) (lf 891797947497889800) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 954862087519248516) (lf 112161125400592) (lf 1108004266729979942) (lf 954862087519248516)) (node (lf 135802505322663) (lf 11677319184) (lf 135802505322663) (lf 135802505322663)) (node (lf 9076798002144061571270) (lf 139653010145376) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577880247) (lf 1130494775867523092) (lf 16577880247) (lf 16577880247))) (node (node (lf 12886196380) (lf 1008895937332641822) (lf 12886196380) (lf 12886196380)) (node (lf 16980091053) (lf 116555749425168) (lf 16980091053) (lf 16980091053)) (node (lf 6376054815) (lf 7896161322331974303790) (lf 6376054815) (lf 6376054815)) (node (lf 7584096321) (lf 1130512369932877872) (lf 7584096321) (lf 7584096321)))) (node (node (node (lf 1105927) (lf 3350935) (lf 6124958618387998687240) (lf 1105927)) (node (lf 26941189349415) (lf 963869282075697204) (lf 26941189349415) (lf 26941189349415)) (node (lf 13490512009) (lf 6641602572536254922782) (lf 13490512009) (lf 13490512009)) (node (lf 15503777959) (lf 9298077857433082495048) (lf 15503777959) (lf 15503777959))) (node (node (lf 9961376916589078724614) (lf 3309935) (lf 8559964871516177481748) (lf 9961376916589078724614)) (node (lf 64325255864341) (lf 1135023662652096579) (lf 64325255864341) (lf 64325255864341)) (node (lf 14430134419) (lf 100067638165556) (lf 14430134419) (lf 14430134419)) (node (lf 7584194665) (lf 698140415009931276) (lf 7584194665) (lf 7584194665))) (node (node (lf 819742003734659206) (lf 734173611149213724) (lf 972885284000137272) (lf 819742003734659206)) (node (lf 12953526455) (lf 900814488306286608) (lf 12953526455) (lf 12953526455)) (node (lf 761931) (lf 7379562415175108132908) (lf 761931) (lf 761931)) (node (lf 16577798361) (lf 747682760361295894) (lf 16577798361) (lf 16577798361))) (node (node (lf 10773132750418740527108) (lf 13422362659) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 17114341567) (lf 112160655638556) (lf 17114341567) (lf 17114341567)) (node (lf 843877) (lf 864790092018352180) (lf 843877) (lf 843877)) (node (lf 3227913) (lf 118759605100600) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11208351879) (lf 3293511) (lf 7305703361494888349704) (lf 11208351879)) (node (lf 131403519221927) (lf 100066497790006) (lf 131403519221927) (lf 131403519221927)) (node (lf 15772246155) (lf 7379517371482252951582) (lf 15772246155) (lf 15772246155)) (node (lf 15906726059) (lf 8265105227498765598796) (lf 15906726059) (lf 15906726059))) (node (node (lf 1225005488064790536) (lf 3449251) (lf 1098997066267262996) (lf 1225005488064790536)) (node (lf 103915996881045) (lf 1144037461594194016) (lf 103915996881045) (lf 103915996881045)) (node (lf 134704738771141) (lf 109964048269376) (lf 134704738771141) (lf 134704738771141)) (node (lf 68727329300533) (lf 1062934733606715404) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 221203) (lf 918820090991370268) (lf 1071975471858434118) (lf 221203)) (node (lf 1548443) (lf 864790088797028368) (lf 1548443) (lf 1548443)) (node (lf 1826971) (lf 963864885774172204) (lf 1826971) (lf 1826971)) (node (lf 2089211) (lf 747687708499165220) (lf 2089211) (lf 2089211))) (node (node (lf 10847144912192639614982) (lf 17046986878) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 565315) (lf 7895990175650529263644) (lf 565315) (lf 565315)) (node (lf 1892515) (lf 963869283820683316) (lf 1892515) (lf 1892515)) (node (lf 3424537) (lf 1062957274601717828) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1335431) (lf 3309861) (lf 130856380489838) (lf 1335431)) (node (lf 1417261) (lf 810743601377476654) (lf 1417261) (lf 1417261)) (node (lf 8412670172896167502018) (lf 9298023790048298139676) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638241445) (lf 9298167919530025418806) (lf 15638241445) (lf 15638241445))) (node (node (lf 1155085) (lf 3539287) (lf 6789068428839538032652) (lf 1155085)) (node (lf 35737416605713) (lf 1144019869408149568) (lf 35737416605713) (lf 35737416605713)) (node (lf 130305886822541) (lf 7896125284738862252062) (lf 130305886822541) (lf 130305886822541)) (node (lf 130307497500845) (lf 698134917183275016) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 46732801187861) (lf 94562496643088) (lf 972874287541518372) (lf 46732801187861)) (node (lf 93696104703966975552176150) (lf 85769423388688) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 12618104422856248573974) (lf 139651667968076) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 9298262528114529304756) (lf 1044920335231418382) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 10551960965571011592206) (lf 810734798842003486) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8389107765) (lf 918844280247222288) (lf 8389107765) (lf 8389107765)) (node (lf 15101304989) (lf 7896071250339426730030) (lf 15101304989) (lf 15101304989)) (node (lf 1148555360443547838) (lf 1044926383417786406) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 4630814725) (lf 3391797) (lf 1130538762238869612) (lf 4630814725)) (node (lf 97318390243469) (lf 1135002774548742190) (lf 97318390243469) (lf 97318390243469)) (node (lf 40136939708425) (lf 1134992876326748188) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986798663) (lf 9371900858127027437632) (lf 7986798663) (lf 7986798663))) (node (node (lf 112711552835717) (lf 3178857) (lf 6789077437138304417806) (lf 112711552835717)) (node (lf 7717953587) (lf 112157702848547) (lf 7717953587) (lf 7717953587)) (node (lf 1679561) (lf 116559775957036) (lf 1679561) (lf 1679561)) (node (lf 16040943791) (lf 118756383612936) (lf 16040943791) (lf 16040943791))) (node (node (lf 5838725143) (lf 116553870237712) (lf 972885283463266352) (lf 5838725143)) (node (lf 9076653869361651925142) (lf 13422362640) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798002144061472918) (lf 6641611587432091074604) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577781975) (lf 828743703551475732) (lf 16577781975) (lf 16577781975))) (node (node (lf 15033958558) (lf 1134996726899245086) (lf 15033958558) (lf 15033958558)) (node (lf 4362592303) (lf 1135030259721961488) (lf 4362592303) (lf 4362592303)) (node (lf 1827031) (lf 963865985285799982) (lf 1827031) (lf 1827031)) (node (lf 3195139) (lf 1130531061630828592) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4764803079) (lf 3473729) (lf 6493920521460625080328) (lf 4764803079)) (node (lf 25841409253391) (lf 1135006073083625524) (lf 25841409253391) (lf 25841409253391)) (node (lf 13490495625) (lf 9297933719155262193694) (lf 13490495625) (lf 13490495625)) (node (lf 1621357445551800420) (lf 963880278936961096) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 10671480971) (lf 3178869) (lf 6789149498030877360148) (lf 10671480971)) (node (lf 93091568025198314593337364) (lf 1008923970718318659) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 64327135043605) (lf 116560312827956) (lf 64327135043605) (lf 64327135043605)) (node (lf 13577312605488510992432) (lf 792718755963994124) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 963870386419851398) (lf 774708756574732316) (lf 1098997068683182136) (lf 963870386419851398)) (node (lf 499763) (lf 94565516541968) (lf 499763) (lf 499763)) (node (lf 1007711) (lf 7527172396562072010796) (lf 1007711) (lf 1007711)) (node (lf 16443580601) (lf 882790749182656534) (lf 16443580601) (lf 16443580601))) (node (node (lf 125905692565637) (lf 13691543628) (lf 125905692565637) (lf 125905692565637)) (node (lf 12819226783) (lf 10469900316) (lf 12819226783) (lf 12819226783)) (node (lf 942183) (lf 7822320306140008218676) (lf 942183) (lf 942183)) (node (lf 3244301) (lf 1071957876786708536) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13356032135) (lf 3424585) (lf 972885280778911752) (lf 13356032135)) (node (lf 131403384971407) (lf 1144014371850010678) (lf 131403384971407) (lf 131403384971407)) (node (lf 59928551710733) (lf 9297978755151535980574) (lf 59928551710733) (lf 59928551710733)) (node (lf 1941613) (lf 1144026463994773580) (lf 1941613) (lf 1941613))) (node (node (lf 10134659219) (lf 3416479) (lf 9076861015148939018260) (lf 10134659219)) (node (lf 9002857885867424759956) (lf 138546787516483) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 121510330671253) (lf 123158187999296) (lf 121510330671253) (lf 121510330671253)) (node (lf 13724904574675183108148) (lf 1107970729880502284) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1269899) (lf 963859940924637212) (lf 1062977069904658536) (lf 1269899)) (node (lf 1564827) (lf 98963563118608) (lf 1564827) (lf 1564827)) (node (lf 2056395) (lf 9372080991117006307372) (lf 2056395) (lf 2056395)) (node (lf 8389566573) (lf 891802896575283236) (lf 8389566573) (lf 8389566573))) (node (node (lf 127005338427527) (lf 783720904101576748) (lf 127005338427527) (lf 127005338427527)) (node (lf 1614019) (lf 7084360458003596869660) (lf 1614019) (lf 1614019)) (node (lf 1990819) (lf 1144013269855240244) (lf 1990819) (lf 1990819)) (node (lf 3375389) (lf 1130537660042870852) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1335443) (lf 3227943) (lf 135254427000950) (lf 1335443)) (node (lf 26941055082509) (lf 864786790463569966) (lf 26941055082509) (lf 26941055082509)) (node (lf 8412670172895966150788) (lf 9298059818845317169180) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443547845) (lf 7822320312737077985344) (lf 16443547845) (lf 16443547845))) (node (node (lf 24740957921293) (lf 3473755) (lf 972859992279531532) (lf 24740957921293)) (node (lf 11215908654132681342992) (lf 954873083104755784) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1663119) (lf 954849989938020382) (lf 1663119) (lf 1663119)) (node (lf 1067481769849749676) (lf 1130484879457419272) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 99516339626117) (lf 98966985670672) (lf 1071975469576732708) (lf 99516339626117)) (node (lf 101717107957911) (lf 810734797835190288) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804250415303) (lf 138552693194836) (lf 135804250415303) (lf 135804250415303)) (node (lf 69826975162423) (lf 1071941932995690510) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 12819095703) (lf 864777994370547742) (lf 12819095703) (lf 12819095703)) (node (lf 12953559221) (lf 1135017065582231568) (lf 12953559221) (lf 12953559221)) (node (lf 16980353229) (lf 7822320302841473335342) (lf 16980353229) (lf 16980353229)) (node (lf 8523849825) (lf 1071947981182058534) (lf 8523849825) (lf 8523849825)))) (node (node (node (lf 13221568645) (lf 3408183) (lf 1130538762373087342) (lf 13221568645)) (node (lf 130303739076749) (lf 864790095440904244) (lf 130303739076749) (lf 130303739076749)) (node (lf 12101532526851584983048) (lf 109961766567966) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 16577798375) (lf 9371909865326282195008) (lf 16577798375) (lf 16577798375))) (node (node (lf 918828891447050372) (lf 3309929) (lf 972874286065123342) (lf 918828891447050372)) (node (lf 12282388627) (lf 1144026466477916236) (lf 12282388627) (lf 12282388627)) (node (lf 15034056904) (lf 139649520484396) (lf 15034056904) (lf 15034056904)) (node (lf 17114718383) (lf 1130533257969762312) (lf 17114718383) (lf 17114718383))) (node (node (lf 47832447049751) (lf 123156241842192) (lf 1044953872617766960) (lf 47832447049751)) (node (lf 1515577) (lf 15033171984) (lf 1515577) (lf 1515577)) (node (lf 123709622509769) (lf 783720900679024684) (lf 123709622509769) (lf 123709622509769)) (node (lf 140204310421687) (lf 1130512368053829652) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 352291) (lf 11544059948) (lf 352291) (lf 352291)) (node (lf 4228309023) (lf 6641539521041959993372) (lf 4228309023) (lf 4228309023)) (node (lf 1826975) (lf 1135002771931398190) (lf 1826975) (lf 1826975)) (node (lf 3326211) (lf 1130534360165761072) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2617434119) (lf 3178821) (lf 9002677715489687502856) (lf 2617434119)) (node (lf 91277957943850287122169894) (lf 864791188510081078) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 15638012041) (lf 783713204097630238) (lf 15638012041) (lf 15638012041)) (node (lf 1621357445551784008) (lf 9371954905720602493000) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 11745353871) (lf 3309941) (lf 972878684514353172) (lf 11745353871)) (node (lf 134702591025331) (lf 1135024762163740739) (lf 134702591025331) (lf 134702591025331)) (node (lf 12544308434414017740820) (lf 139650057355316) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 16443662515) (lf 882790748511567884) (lf 16443662515) (lf 16443662515))) (node (node (lf 3825377289) (lf 783712101566103580) (lf 1044953873959944260) (lf 3825377289)) (node (lf 516139) (lf 819750793317302288) (lf 516139) (lf 516139)) (node (lf 1827037) (lf 7822338316140471222316) (lf 1827037) (lf 1827037)) (node (lf 135256306679992) (lf 118757323137046) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 1026915284114751620) (lf 15033720928) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 4362543153) (lf 6715389547731715719196) (lf 4362543153) (lf 4362543153)) (node (lf 1892581) (lf 9371846808334429126708) (lf 1892581) (lf 1892581)) (node (lf 3375377) (lf 1107986673805738040) (lf 3375377) (lf 3375377)))) (node (node (node (lf 9740205138888510980100) (lf 3440973) (lf 1062968268442927112) (lf 9740205138888510980100)) (node (lf 8781505959783715651750) (lf 918839882200670272) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12249124504285601153092) (lf 7822284265248361283614) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 62129722466349) (lf 1135023662652325972) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 14161207443) (lf 3359103) (lf 972874286601994262) (lf 14161207443)) (node (lf 1499191) (lf 1144052854756982908) (lf 1499191) (lf 1499191)) (node (lf 9003002018649834406036) (lf 112163608428616) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16443662517) (lf 1130485979371716622) (lf 16443662517) (lf 16443662517))) (node (node (lf 10478164998020038606868) (lf 85769423708188) (lf 1099008065946943596) (lf 10478164998020038606868)) (node (lf 2056371) (lf 900819985864507408) (lf 2056371) (lf 2056371)) (node (lf 6510321749) (lf 7896017207143898185774) (lf 6510321749) (lf 6510321749)) (node (lf 139104664527037) (lf 1062939682415673380) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1035927981061849222) (lf 819749701120606252) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1613893) (lf 7896017197248293535772) (lf 1613893) (lf 1613893)) (node (lf 7852597349) (lf 8265006136212335362102) (lf 7852597349) (lf 7852597349)) (node (lf 3490077) (lf 1044943975603830854) (lf 3490077) (lf 3490077)))))) (node (node (node (node (node (lf 1106053) (lf 3473695) (lf 1130534361642156102) (lf 1106053)) (node (lf 3154468875) (lf 954857689941966892) (lf 3154468875) (lf 3154468875)) (node (lf 97926681115941660810297348) (lf 7822239228152575868956) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315693605) (lf 7896125297933001785398) (lf 7315693605) (lf 7315693605))) (node (node (lf 13422895238) (lf 3424597) (lf 9003074032256896827400) (lf 13422895238)) (node (lf 1450033) (lf 1008911876090257472) (lf 1450033) (lf 1450033)) (node (lf 13758980293) (lf 7527172388865490616350) (lf 13758980293) (lf 13758980293)) (node (lf 110016824868412175078228012) (lf 1135024762163953750) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 29139004465171) (lf 89620666875920) (lf 972886381230080022) (lf 29139004465171)) (node (lf 65424767508519) (lf 783712100156669968) (lf 65424767508519) (lf 65424767508519)) (node (lf 65426781003847) (lf 138551887888456) (lf 65426781003847) (lf 65426781003847)) (node (lf 16980549813) (lf 1130500273023090702) (lf 16980549813) (lf 16980549813))) (node (node (lf 14832345237) (lf 10940039198) (lf 9003074085033454960744) (lf 14832345237)) (node (lf 1548349) (lf 1144014369366392848) (lf 1548349) (lf 1548349)) (node (lf 8389369941) (lf 7896026214343152943150) (lf 8389369941) (lf 8389369941)) (node (lf 9335178535360133824700) (lf 828753601303609382) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1409359877) (lf 3359023) (lf 1099005862830047336) (lf 1409359877)) (node (lf 90673421184014633310388236) (lf 918829986596020270) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 14430052551) (lf 9371864809538799108124) (lf 14430052551) (lf 14430052551)) (node (lf 7449944167) (lf 7896125303430559924288) (lf 7449944167) (lf 7449944167))) (node (node (lf 81000833945388945089052676) (lf 3440993) (lf 1062968268711362572) (lf 81000833945388945089052676)) (node (lf 106114751783085) (lf 1135017065582231619) (lf 106114751783085) (lf 106114751783085)) (node (lf 1958031) (lf 1144001175227334686) (lf 1958031) (lf 1958031)) (node (lf 62129856929839) (lf 1130500272620437512) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 954862087519248530) (lf 105564055535632) (lf 972874287675736102) (lf 954862087519248530)) (node (lf 135801968418983) (lf 1134993975837704208) (lf 135801968418983) (lf 135801968418983)) (node (lf 135804116164759) (lf 139652339056726) (lf 135804116164759) (lf 135804116164759)) (node (lf 13798732086115580952630) (lf 675621316220600340) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 15100797085) (lf 954849988058832926) (lf 15100797085) (lf 15100797085)) (node (lf 12685058205) (lf 1135019264605519888) (lf 12685058205) (lf 12685058205)) (node (lf 8523620447) (lf 7896125293534955274286) (lf 8523620447) (lf 8523620447)) (node (lf 8389533793) (lf 882802294390292528) (lf 8389533793) (lf 8389533793)))) (node (node (node (lf 13221666949) (lf 3359035) (lf 972854494452875272) (lf 13221666949)) (node (lf 8707709974640019669132) (lf 918833285130903604) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 128106595147973) (lf 10604118046) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040911015) (lf 1144019866925006912) (lf 16040911015) (lf 16040911015))) (node (node (lf 25839664226315) (lf 3309933) (lf 9076861011850404134926) (lf 25839664226315)) (node (lf 64324987412517) (lf 116559172206676) (lf 64324987412517) (lf 64324987412517)) (node (lf 16309199059) (lf 123156980039726) (lf 16309199059) (lf 16309199059)) (node (lf 7584211049) (lf 698136016963354636) (lf 7584211049) (lf 7584211049))) (node (node (lf 118208171532423) (lf 138546787147792) (lf 8781695110963702595632) (lf 118208171532423)) (node (lf 1405158271937331252) (lf 810742494416699408) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 15101272265) (lf 810742498443296812) (lf 15101272265) (lf 15101272265)) (node (lf 16577896681) (lf 1071941933398343700) (lf 16577896681) (lf 16577896681))) (node (node (lf 1466531) (lf 12214255651) (lf 1466531) (lf 1466531)) (node (lf 12953575607) (lf 94568469331996) (lf 12953575607) (lf 12953575607)) (node (lf 15101305049) (lf 7527136372163099492404) (lf 15101305049) (lf 15101305049)) (node (lf 3547567) (lf 1130511270958104632) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11208302727) (lf 3162439) (lf 972868788104249352) (lf 11208302727)) (node (lf 131403519221931) (lf 954863187500105782) (lf 131403519221931) (lf 131403519221931)) (node (lf 13758980235) (lf 7896017198347805163550) (lf 13758980235) (lf 13758980235)) (node (lf 7315742795) (lf 954875278705459276) (lf 7315742795) (lf 7315742795))) (node (node (lf 26939175837705) (lf 3277175) (lf 1044953870738718740) (lf 26939175837705)) (node (lf 101716973625493) (lf 1135030262339436640) (lf 101716973625493) (lf 101716973625493)) (node (lf 117112149942421) (lf 12214730806) (lf 117112149942421) (lf 117112149942421)) (node (lf 2007157) (lf 138003205947404) (lf 2007157) (lf 2007157))) (node (node (lf 153935386148872) (lf 864780749122306076) (lf 9076861041537218084932) (lf 153935386148872)) (node (lf 1564861) (lf 1135002771930857488) (lf 1564861) (lf 1564861)) (node (lf 1827027) (lf 7896161321232462676012) (lf 1827027) (lf 1827027)) (node (lf 1024123) (lf 1130534358420930582) (lf 1024123) (lf 1024123))) (node (node (lf 56628540203047) (lf 16912769148) (lf 56628540203047) (lf 56628540203047)) (node (lf 12953559217) (lf 774704905331245084) (lf 12953559217) (lf 12953559217)) (node (lf 1925351) (lf 9371864822732938641460) (lf 1925351) (lf 1925351)) (node (lf 3358995) (lf 138003206406212) (lf 3358995) (lf 3358995))))) (node (node (node (node (lf 1597573) (lf 3195173) (lf 138004280311912) (lf 1597573)) (node (lf 15772000427) (lf 107213927350316) (lf 15772000427) (lf 15772000427)) (node (lf 125908377215173) (lf 7822284264148849655836) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906709733) (lf 963870383332311094) (lf 15906709733) (lf 15906709733))) (node (node (lf 11476770955) (lf 3424599) (lf 6051198665889813790732) (lf 11476770955)) (node (lf 35737416622097) (lf 1135012670153392192) (lf 35737416622097) (lf 35737416622097)) (node (lf 13758931085) (lf 9298059819944828796958) (lf 13758931085) (lf 13758931085)) (node (lf 130307900154029) (lf 1144037459111051360) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 5704491029) (lf 1335312) (lf 1108004265656238102) (lf 5704491029)) (node (lf 93694038668630720082395158) (lf 900805692213133328) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 12617996332616565440534) (lf 123158993305676) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 139104664461525) (lf 1130512367651176462) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 8117414155484147122316) (lf 783713201077731358) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8389140541) (lf 105560632983568) (lf 8389140541) (lf 8389140541)) (node (lf 8389369885) (lf 7379562416274619760686) (lf 8389369885) (lf 8389369885)) (node (lf 115457101795695841518534718) (lf 1130512369261789222) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 4630618117) (lf 3211569) (lf 1130534364192292972) (lf 4630618117)) (node (lf 97318390292621) (lf 1008901984982138926) (lf 97318390292621) (lf 97318390292621)) (node (lf 8486466154191170060422) (lf 8265105201110486532124) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7986864231) (lf 7896161332227578953792) (lf 7986864231) (lf 7986864231))) (node (node (lf 112711552835723) (lf 3195235) (lf 6789068429939049660430) (lf 112711552835723)) (node (lf 12886352044) (lf 954875276826345539) (lf 12886352044) (lf 12886352044)) (node (lf 14966907023) (lf 105564659515436) (lf 14966907023) (lf 14966907023)) (node (lf 13503584176538450182190) (lf 1130512367248523272) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 1237015) (lf 112155286855696) (lf 8707908129171172032550) (lf 1237015)) (node (lf 135801968320663) (lf 12080021520) (lf 135801968320663) (lf 135801968320663)) (node (lf 8191327264458147414166) (lf 16912449648) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17114783975) (lf 792718756500865044) (lf 17114783975) (lf 17114783975))) (node (node (lf 15033680028) (lf 1008893184392585246) (lf 15033680028) (lf 15033680028)) (node (lf 16980091037) (lf 1135023662652096528) (lf 16980091037) (lf 16980091037)) (node (lf 8523603999) (lf 954858786031042606) (lf 8523603999) (lf 8523603999)) (node (lf 1729451534465105984) (lf 118759068229680) (lf 1729451534465105984) (lf 1729451534465105984)))) (node (node (node (lf 1006706695) (lf 3375425) (lf 972855593964519432) (lf 1006706695)) (node (lf 26941189316623) (lf 1008905283517022260) (lf 26941189316623) (lf 26941189316623)) (node (lf 128107668906183) (lf 7527046288075924013086) (lf 128107668906183) (lf 128107668906183)) (node (lf 9076870068535266164902) (lf 9371864833728054919240) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9961448974183116652550) (lf 3342703) (lf 9002686729286012026900) (lf 9961448974183116652550)) (node (lf 64324987297813) (lf 1135023667417153620) (lf 64324987297813) (lf 64324987297813)) (node (lf 8929188018558074372242) (lf 105565196386356) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 62129722695729) (lf 738675560435449868) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 963857191810515078) (lf 711654507528044572) (lf 972886383511781432) (lf 963857191810515078)) (node (lf 12953526453) (lf 918828887084204048) (lf 12953526453) (lf 12953526453)) (node (lf 1007709) (lf 7527136367765052981292) (lf 1007709) (lf 1007709)) (node (lf 16577798329) (lf 792718756635082774) (lf 16577798329) (lf 16577798329))) (node (node (lf 10773348923200854310916) (lf 13423108168) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12819292335) (lf 116558702215196) (lf 12819292335) (lf 12819292335)) (node (lf 876645) (lf 9298023803242437673012) (lf 876645) (lf 876645)) (node (lf 3293449) (lf 138003206307896) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13355835527) (lf 3342663) (lf 972874285662470152) (lf 13355835527)) (node (lf 131403519221903) (lf 100063074869302) (lf 131403519221903) (lf 131403519221903)) (node (lf 1679437) (lf 7527091324072197799966) (lf 1679437) (lf 1679437)) (node (lf 16040943819) (lf 963882477960216652) (lf 16040943819) (lf 16040943819))) (node (node (lf 1204243) (lf 3187075) (lf 1108004265522020372) (lf 1204243)) (node (lf 134702322458773) (lf 1144037459110920259) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311307415701) (lf 112163071557696) (lf 119311307415701) (lf 119311307415701)) (node (lf 68727329169461) (lf 1071941932861472780) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1286299) (lf 918841536836894748) (lf 1098997069622706246) (lf 1286299)) (node (lf 2056381) (lf 900818886352863248) (lf 2056381) (lf 2056381)) (node (lf 1728715) (lf 9371909854331165917228) (lf 1728715) (lf 1728715)) (node (lf 2056435) (lf 792723704772952100) (lf 2056435) (lf 2056435))) (node (node (lf 88859811120685952352403462) (lf 17046683715) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 581699) (lf 783712104586002460) (lf 581699) (lf 581699)) (node (lf 1990891) (lf 9371909858729212428340) (lf 1990891) (lf 1990891)) (node (lf 3473689) (lf 1130533261996294212) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 1597575) (lf 3326245) (lf 138004682965102) (lf 1597575)) (node (lf 26941055131685) (lf 819750800632234030) (lf 26941055131685) (lf 26941055131685)) (node (lf 7822338331541218279556) (lf 9371810766343270563868) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443613413) (lf 9371954895824997842998) (lf 16443613413) (lf 16443613413))) (node (node (lf 15944059559947) (lf 3359067) (lf 972858892767887372) (lf 15944059559947)) (node (lf 62126769446957) (lf 1144019866924638272) (lf 62126769446957) (lf 62126769446957)) (node (lf 8707854107422429315212) (lf 918821192918990878) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104127393965) (lf 1130480481410842632) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 99516339626131) (lf 107213926793232) (lf 972885282657959972) (lf 99516339626131)) (node (lf 93696104730989123407757334) (lf 1134992876326060048) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 103367511432038389123694614) (lf 117661971955796) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2023543) (lf 1130531059349127182) (lf 2023543) (lf 2023543))) (node (node (lf 10551960982613777399830) (lf 819744752982736926) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4094009373) (lf 954873077803057168) (lf 4094009373) (lf 4094009373)) (node (lf 14832804045) (lf 864786793483468846) (lf 14832804045) (lf 14832804045)) (node (lf 1148555359906676926) (lf 1130531060959739942) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 9463472261) (lf 3424565) (lf 1099009161364930670) (lf 9463472261)) (node (lf 130304007577765) (lf 1135002771931029550) (lf 130304007577765) (lf 130304007577765)) (node (lf 57729259986953) (lf 1144000075715706908) (lf 57729259986953) (lf 57729259986953)) (node (lf 7986798631) (lf 8265105220901695832128) (lf 7986798631) (lf 7986798631))) (node (node (lf 112711552966797) (lf 3211625) (lf 972859992413749262) (lf 112711552966797)) (node (lf 12282405043) (lf 112157702848579) (lf 12282405043) (lf 12282405043)) (node (lf 1843405) (lf 123156845821996) (lf 1843405) (lf 1843405)) (node (lf 17114718439) (lf 138003205914632) (lf 17114718439) (lf 17114718439))) (node (node (lf 5838921751) (lf 117658683621392) (lf 8560172052492199690288) (lf 5838921751)) (node (lf 9076626847213796245654) (lf 13690830864) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9076798001593970114710) (lf 7379481350381815316524) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577781943) (lf 1130504671472320532) (lf 16577781943) (lf 16577781943))) (node (node (lf 15033958556) (lf 1134993975838007326) (lf 15033958556) (lf 15033958556)) (node (lf 4362592287) (lf 138546787516432) (lf 4362592287) (lf 4362592287)) (node (lf 17114587351) (lf 9298122879135705120814) (lf 17114587351) (lf 17114587351)) (node (lf 3219847) (lf 1062946279485440048) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1543626759) (lf 3506497) (lf 6789068426640514777096) (lf 1543626759)) (node (lf 61026049810471) (lf 1144013272338382900) (lf 61026049810471) (lf 61026049810471)) (node (lf 128107668906181) (lf 7379481342685233922078) (lf 128107668906181) (lf 128107668906181)) (node (lf 13282160193960349040712) (lf 9371909869724328706120) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 11745222795) (lf 3195253) (lf 972868788909555732) (lf 11745222795)) (node (lf 93091568025196665124454420) (lf 117658683834454) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 12544308438262509879364) (lf 123157382692916) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 7986913395) (lf 792710508485935116) (lf 7986913395) (lf 7986913395))) (node (node (lf 1543675913) (lf 774704902311346204) (lf 1108004267937939512) (lf 1543675913)) (node (lf 499755) (lf 1135001672419213328) (lf 499755) (lf 499755)) (node (lf 680011) (lf 7822320301741961707564) (lf 680011) (lf 680011)) (node (lf 16443449529) (lf 891797948437413910) (lf 16443449529) (lf 16443449529))) (node (node (lf 125906229436549) (lf 13691805772) (lf 125906229436549) (lf 125906229436549)) (node (lf 17114325167) (lf 138548935098396) (lf 17114325167) (lf 17114325167)) (node (lf 843811) (lf 7896107282434980642868) (lf 843811) (lf 843811)) (node (lf 3162383) (lf 1130534360702631992) (lf 3162383) (lf 3162383)))) (node (node (node (lf 7305658333200028598407) (lf 3457353) (lf 8707745983091911983112) (lf 7305658333200028598407)) (node (lf 131404458746023) (lf 900825489529700416) (lf 131404458746023) (lf 131404458746023)) (node (lf 59929625468997) (lf 9371765731446508404766) (lf 59929625468997) (lf 59929625468997)) (node (lf 68726792478797) (lf 9372081008709192351820) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 12013707411) (lf 3441021) (lf 9076897043945958047764) (lf 12013707411)) (node (lf 9002839869819446395028) (lf 138551552344176) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134704470204565) (lf 12885819456) (lf 134704470204565) (lf 134704470204565)) (node (lf 13724936101521842143284) (lf 1130538755796418572) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 1286173) (lf 963856087936163868) (lf 1071984269159415912) (lf 1286173)) (node (lf 2056383) (lf 1135006070465789968) (lf 2056383) (lf 2056383)) (node (lf 1663131) (lf 7084360467899201519662) (lf 1663131) (lf 1663131)) (node (lf 8389500989) (lf 1130512369127571492) (lf 8389500989) (lf 8389500989))) (node (node (lf 819750800901554310) (lf 783720897659125804) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1630403) (lf 7379508363183486566428) (lf 1630403) (lf 1630403)) (node (lf 8929278100447367282850) (lf 9372080995515052818484) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3391773) (lf 1130538759554515012) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1597587) (lf 3309863) (lf 138005219836022) (lf 1597587)) (node (lf 59926672416805) (lf 900815587817930787) (lf 59926672416805) (lf 59926672416805)) (node (lf 1630279) (lf 7822338307344378200092) (lf 1630279) (lf 1630279)) (node (lf 16443547813) (lf 7896107289032050409536) (lf 16443547813) (lf 16443547813))) (node (node (lf 42333143965709) (lf 3539291) (lf 972867688861040652) (lf 42333143965709)) (node (lf 11216124835161333678124) (lf 963880277192015939) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1827015) (lf 8265105202209998159902) (lf 1827015) (lf 1827015)) (node (lf 1135037413930401964) (lf 1130485978969063432) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 117108525670533) (lf 98960543219728) (lf 1098997067341004836) (lf 117108525670533)) (node (lf 105015777091751) (lf 819741997224149008) (lf 105015777091751) (lf 105015777091751)) (node (lf 119311441649815) (lf 139652204838996) (lf 119311441649815) (lf 119311441649815)) (node (lf 69826975031351) (lf 1130534357884059662) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 14966579351) (lf 900806791725080606) (lf 14966579351) (lf 14966579351)) (node (lf 12953559213) (lf 1144024264971190288) (lf 12953559213) (lf 12953559213)) (node (lf 14832738461) (lf 7896107279136445759534) (lf 14832738461) (lf 14832738461)) (node (lf 8523849793) (lf 1130534359494672422) (lf 8523849793) (lf 8523849793)))) (node (node (node (lf 10000375941) (lf 3424567) (lf 1130538762775740532) (lf 10000375941)) (node (lf 6936768500368374268044) (lf 864790088998453300) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1477237857281687560) (lf 112160789856286) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 15638257863) (lf 1008911877164236864) (lf 15638257863) (lf 15638257863))) (node (node (lf 918828892453707914) (lf 3342697) (lf 972878684111699982) (lf 918828892453707914)) (node (lf 16308953267) (lf 1144026463994478659) (lf 16308953267) (lf 16308953267)) (node (lf 1728595) (lf 100067235512366) (lf 1728595) (lf 1728595)) (node (lf 1144045712696983726) (lf 1071941932593037320) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 100615985488019) (lf 123151745310736) (lf 1062968271127281712) (lf 100615985488019)) (node (lf 35737953558581) (lf 917520) (lf 35737953558581) (lf 35737953558581)) (node (lf 15101272279) (lf 9371729710346070769708) (lf 15101272279) (lf 15101272279)) (node (lf 135805995245751) (lf 118757658886164) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 417827) (lf 11677319203) (lf 417827) (lf 417827)) (node (lf 8523341879) (lf 7895918118056491204636) (lf 8523341879) (lf 8523341879)) (node (lf 17114587295) (lf 1144009971320356910) (lf 17114587295) (lf 17114587295)) (node (lf 3350935) (lf 1098975076504469552) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4764917767) (lf 3195205) (lf 6124994647185017716744) (lf 4764917767)) (node (lf 91277957943850287122169870) (lf 900819991971561526) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8560262138234951729288) (lf 9297942726354516951070) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638257865) (lf 1135017065582559304) (lf 15638257865) (lf 15638257865))) (node (node (lf 783713206178758790) (lf 3342709) (lf 9076626827968315326484) (lf 783713206178758790)) (node (lf 99517816152213) (lf 1144031961552699459) (lf 99517816152213) (lf 99517816152213)) (node (lf 12544308438262509764628) (lf 105565330604086) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16577880275) (lf 1130511268005314572) (lf 16577880275) (lf 16577880275))) (node (node (lf 1261038683465875464) (lf 810737553593761820) (lf 1062968272469459012) (lf 1261038683465875464)) (node (lf 1007679) (lf 864786790262095888) (lf 1007679) (lf 1007679)) (node (lf 1810643) (lf 7896125292435443646508) (lf 1810643) (lf 1810643)) (node (lf 135256306548920) (lf 138003206029334) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 1026919682161262724) (lf 15033172035) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 11806208975238779568176) (lf 7379472334386467536924) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1925349) (lf 7822338320538517733428) (lf 1925349) (lf 1925349)) (node (lf 3408145) (lf 1130538758749208632) (lf 3408145) (lf 3408145)))) (node (node (node (lf 9195012228) (lf 3457357) (lf 1071975467697684488) (lf 9195012228)) (node (lf 8781442908838841073806) (lf 954868685058244672) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12249052438445024641036) (lf 7896071241543333707806) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 68726792233005) (lf 1144030862041284692) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 14161436819) (lf 3383707) (lf 8560081966206000955414) (lf 14161436819)) (node (lf 31339772796967) (lf 1144052852273938499) (lf 31339772796967) (lf 31339772796967)) (node (lf 9002984002601856041108) (lf 116561655005256) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 139104664576213) (lf 738675560569667598) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10478164998020038606860) (lf 1134996726765027356) (lf 1108015265201700972) (lf 10478164998020038606860)) (node (lf 1400987) (lf 918834384642424848) (lf 1400987) (lf 1400987)) (node (lf 6510321741) (lf 810743597954924590) (lf 6510321741) (lf 6510321741)) (node (lf 1139548161054703836) (lf 1071946881670430756) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 8486322024707295297670) (lf 864785690951942188) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 46734412161093) (lf 810733702350274588) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047258181) (lf 864791191529979958) (lf 7047258181) (lf 7047258181)) (node (lf 3522845) (lf 1130531063107223622) (lf 3522845) (lf 3522845)))))))
set_option maxRecDepth 524288 in
private def p31667 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18c435652d78c62108a96ac183007e02ea969c05508454b4639485f6865b1b741c24327864e0cb41c2523f8b9a493a223c4470cc523a642688ea915f23c445785da8efb1a6434e877d247d218e45088e88f771eec43148e191de2382967c86924c9023e01f8183011e08bc05c52cd80320302965c1bb00a649a631b9268a59319a434e41fd864607f2963c3ed0056101a962c50505fa054a22bc3f508ad4b0e31c924ea5831fdc401525784220e12393d25710bd1c8e0c6812a8bab1c9c2ea872288af011c22b52bf837618e40f652bd8c82487a95dc8f5114a170a95cc1c303f90a8e1ee82a288af115c20d52b7804e493a95ac24f03d54ace0c1803f24754ac6136921aa55f4a8c3295295a52a208211cc239045e0e12956d1d110d14aae450881ea55317bc35f52a78bf61962952c6592547108c92488b4a54309440f545358fa22134437842288430fbc21045338a66159c29a529f8d9a195294ec4c50a614a6e36c861d0bed4a660338080a3470fd48d15297807e060c9385295909a22fc32a47cf8c6a142c212433991421f3a19bc33706e20ce291ec1b924794a4e01d80690109239640e87db91ca1f6a948c51f085d4a3e005800702994a36003814e85f71cc4399815085ef0bec1b482f6a51716d4213852ca39f01d48e751d787ae475a747ce8f02ab1eac3d28d3282a305540098150a43b1ccc90e5289838201040ec46a381ea048a34fc6a30bbe1a7a3cbc36f06ce1e5a412c8d310494a1e3158658a50b080c12f41e18c420782941c4e70af14a0607a814ea4ff17742ef86bea4fb1f94240885b110149ee42688bea4f30b8c091527791de219c21141cf837200b411181cea4eb048417a408d811a037a939c08d017907fe32581fe890b0f24242483f91da20fa938c08d017549be0ba816f017549b626386e491af23c446b5241a4821afa935c1c5041a0082927c055249d49a618381eca4cf00542fb52658c72108e1f78422a4c70fbc0308424a4c3204c46dc8cb11b5497e1b6837f047d49760238124a4b7070c32385f6a4b321643e4480f80fa203c92bc8f10f9520c64728830a4ab195c929c1eb24a3216445a482d91de20b2927c3ef084601f443388ef0f914936105827a91ef23dc443c8ed110d492e2fb876f0dbe15e2202c3ed080949264778866a48f0c1c67052458372073a921c06501011b6e3b786daa483082c1c2523f84620e1236dc6db0af148f6164860100620742389c7130f0548ee07a8124818716fc1ec8796817f02fc00480c28e871db42db87430f2948e60b583bd0266065a91bc3cd0eda1ca43ca46ff8e1e1bfc2fb47858eda0f342d987950c860e8c2c987850cd2049a2a6c5b32469121610582a705011206240854d090948d63b683cd0f2d48ce2d6816b026a0654748c5111c871f044024e419d1e390c71f879b1c813a3e7488e8f0f3e3a32748c7a30f523a42918c59d0f0948be23487710b761ac43cb83730ce5049e3b587830f0a1b6430b85f68113049c005812c810f02240038086a45b011c20b47b7899a128c29747b5800a1edc3da522b8eda1ca43ca85670dc91fb647687eca4530f5c3cc52278c261052912c6150cc5196e36486270cb5488e3c58d08a44318040e7521f8386487a8f8c3f723e1487e19081fca43b0f4c3c944f389ca13cc2bc521b838619040fd52198c4e1b1c32d4271812209c406f52178e4a174432c5215836a16540d65213857e0e12908c70d0ec1483e15b8332a41b011c094520b808e482627b8128a40f23bc45a520581ea054a3ccc76d0f3121164658844a3ff0fd48ff520387ce0e12900c3f50382012401051ff883a12d420d48dd8b2e15e2464c8ef11911eee3dd88dc893f126424f85250af147f678f8f1d0af147ee8f988b6a3f318840248418a3ef228443151f58336053400c80dea3e723c440751f18a3e1124217481781ee0e123dfc7bf102d024e0ba8092a3df09a41318384a3db027c0508be6a3d71914326827ca3cf1e843ce8d70a3bb128c8f34801a3ba20028f4c76d0f2d479e2508280a3cb192c0fe51e3838607fa8f0c0fb0299477e07a814c9b331e9c6cc51dd91fe228a8edc11f023200828ecc0dd04160a028ebc76d0b761af43cb51d5838619340ff47d591ca1f52462c8e5118924164728904a3a71dac3c251d191e2217a8e7c64d03f94736451888b91fe222a8e5c7f71149208e47a8822912722ac44947c18f82223a8e4c893115621028e3c863114220528e2c39f2365470e41b88ed0ff11e4e3b68792a383217c47888b6a37f0a4c6c751bd85360a445b051bb841609f2468c7c511f11f0e3e188d0a3730d5418951b786760de414251b5838a071c1c251b3841609128d3c0c5050935668d38b9b052a35628d8c76b075a1a5c3c351a5876646928d7c8510fef23d43fb483591ea20d21fcc3f907f615e28d6c4c10a2146ae15b91aa983b0e3c1c68c1ca357082c1d28384a35305a42c7817ca34f0a5c14d8b4c9b0b0ed41d98d84a34b0acc18951a38c3a106a456c80d10b323bc40c47c78f8e21623d9c7b3115a176a414c8d31051209e47f8826a343131427e48f391ea23ca8cfc84f233b23fc40048099156202247ec8ff11f9466e1b48332a3330e9412047c58f8a1ff28cbc169013a05fc8cac0e923271fdc47a87dea32305ac2d483b7032d463e339837f0af1) (ReplayFast.packedGroup 6 0x4dbe13c925089d70f4419a44e389d6138a9b6c2c301114dae37c85f6a6d30f1c1f5535f8b9e4d7a435c05b25ae094c4355367856e0bc245dc64b03f5226e392889b11754d9610885f6a5cb118c23592e4a6c704040105361916e194a9afc2530d5913de27b841ca54b18ac2ff92a4a6bb179c34c535b8b7a068a9acd1c10ca54d5e2ff92aea6ab1c3427c535382621ed29a8c5c103614d3e2e081aea69b164c26752ed80ba4bb29a5c59109f54d260c18088a68f060c2688088a68b49249325343823604029a0c5fd0cb1380e304840698db31b464581331c0531b609b813518d94cfe680813518794cf62de83d103454bfe1b3833aa537184c20c40d1a5fe03425ccc24f25352df65be813d17314cee15e8100a67322d4329533789ee468a99ac5bf0345119e23380929eef3dd47bb8578a36f0f3c8db53338ea61402998d32b0bfe00cc45b91d1080d4c3e02c930ea65f18b40f5532b8bfe195a98bc645085d466e8cd83eaa5ff23940f452dd8eca1b643b15255a4aa499232ec5fd0cb94afe30c8418a5571d1436c8764a537033c47281eaa4f3499431c824f24ab21bc41081eaa4a709b4928c64703f54886326842ea40f18fc217477d8c2e1df28fac3f9262d465e1cb9196a34b00fc903518f8c5a495247fc5fb25b923d6316925291e318b492845d380be174a477c06b23e923b63b8918e91cf0fd499548d380c601fa465c04f261d18de183863691671b1497f48b180a64ad2455c3f52535228603092aa8f9f0fbc3e7489f80c24afa44ec0f724f1216e0dc92208e271dac38947858f0a15320bec16902f9064e0b58192833305ac0cc47798ece1de20e6c1b9039907460dc81d082ff05a40bf418182d206020bcc16902f105ee0b4817a88130fb4204484d867e46920cbc16b032d06560b5819483df06ec0f741e9837607a2212c3ef084907ae0dd81ea8f1f1da43c7484390b6210a405c85b10151ffe42d87fe8fe7216c3f947e590b61f923f8c8ab0fe11ef642687bc8fa321343e847b991421ee2436c8a110d921fe469887e90ef234c43b47e391a61f8a43ac8ed10e920de47688368fcf23d43f347b191ea1ec243dc8f510f5212647f884881e723fc079483b91fe20ea44dc8cb11cd1f4e47887d2800b23bc00245db9166176a44cc8b10bb5156e44f855a912f226c2ad484b913a156a424c8970ab51f9e44c855a86cb212c1b247b190920d92079c7e701e500163d880048f731ee400247bd8f7a001296bc05b25ad07860e081e0a4db1dbc93641cf8c0e073a932c06124c91e5e2d98796a4631dac918522d87ea48b2913c3f5244d487e038921ea3e301cc8f847958c824892138c06d04e104060b981008dcb1dbc3724213838a084a3c8c76d0f211e0e3b6879483f7070c0fd41f9838607e20c7c16f031d077e0e081de83b707040ed41dd838207720fbc1c303ed105e1fa8416883b0fd420e46738ee219ca3c0c76b0f051dfe3b58780899f1dac3bf442f87ee10ba160c1c705810fee1fd84ce83b307040ec41a382e2068a3c3c76b0f0d10661fa8418882b0fd420a432f80e20cba996c5bb24514c1e3249306a57b01c495e52e180da4b823a1c3d30e85030e3b680c2a3ab01d48ea51f987ea47e28d8c59d23614cae2478418a3cb0de41b983328493131429641ed8c5a06ec8f281ec8487090c1b58248a6531e946fa52878116033a903c1830246006405c48198c5620649039286a64f10c404348638c32218a992c06500fd46ae1e791aa8ffb1ff41b288ab10954b16033807e90cf0b0c0944821909a208240cc1bb07de206443381ed258a1092991c31b0709494e0dd865b04a2494a990c063010149560dd82510d92495298fc6430cd217da928d26923cb494432c432f83860cbc8f242e58ade14da096c2e5030a04b20fec1c303f94c763638654a6372294442c8f511094c660c881b2a35f46bc1ef53178db615e407e84cea50703e42bc44f589ea4a0a45fc629117d4c560dd825903d5101e1f68406a6271b1c32b5311837607b2976c1bb0c5a4bb290bc0e100f907fe03881c3065e07fa475c62b084522fe45f88eb242d473e0e191cea54306ec950488f8ab6223c476889aa39f0c848e7530f8c5a4ad2986c5ff0c4e1b2432b530b81ce01f295dd2bb110907f632581fca61319ac2bc527b8fa249ec32b52298d7a48a296ec6cf0cad14a629492dca52301cc94844e389c615e2257c4af0af14c1e1fb80730a5610ba31bc0530c6d4c161ed81ac918723c4461530388c615e2980c60909aa1bd23ebc8ef0fad4bfe110860508f24b9a416c82d0541233e3568821109a233a22bc61308ad4bf60cd814e88af13bc22b484791fe211c1b252b583764ad297dc60f25914afe18292bea5f3070c8e748e991ca033a31bc63724d21b5c39288e91041140e39c833689ff13fc2af8502a5ef00e403f52f580720202979c7390a65106e1fa841a90d7033c3ed886aa59f15bc2b4852c90bf217c4788061259d4bc601b807e905b20b440c52ef806e0202976c30503d94b7e2b7852c90c70fd402192de8ba7174c2e885cd0a161f3c184886d10c61c92975c24b0d5949a60dd9268a5d3094466552e78cca1a0a972c18301754b8e0c181aca52318fc1fb844f25214b86135921aa5570fbc18687cf257e4aac43652df892a106296ec5230af14b6e2da8578a5b3)) (q (ReplayFast.packedGroup 6 0x422445e8339242e431c4748055234923a69cf908903c242ac15188bd0672485c86388e911694e2e30086270d924e440165217804a013c90b527b81ea0b9c0945219a31607348c486c722fe486419c88bd24f548669cf90892432013c02a91a5218d111628f844524414866151939f211207848558025039a46248c5807d01c2431c47488b524314dc617481dea4f70a8c8c581cd2312189c32b932b0bf217f48b3918d08a213b48d5c049083523a692482a3231607348c486270946108c8b9448ba4f601f2151c2a30916444a151c1e1215607348c4939f211210dc8b9917f0546462c8f8864d094644c4863805304b2022c4749374891710c40e69189273e422421b917322fe10e48b390352066055c87a84ef0b9648b42a484870916146228dc4990a33146c28c857885474e7c84480e1277107860e69189273e42240f08431086e10e48b9917f22ce010c2479345082e177427791f1274107860e6918903c24494300918b0c4e46ac1518339117a4c4a8d5d39f2112013c9c542a3a6e20a8c8b9939f211201f48d5914b01ca4ee28d5c1cd23120784892860126e20a8c8b9918b0c4e4de488991ab268a459c9c690f522fe11242e5851f0a9213443639330a71b00fc0c192b30d461344161938f080d4de69cf908902ae056c87a917f22b2060c9afc5cb07d206da8d5c5dd23e245fa0f0d371054645cc9cf90890082078487a9379218e013c8d5807d02ae45fc0729113229647c411a9394a3574de4863918b039a462431387c9067246ac46488bd22961b249af865683c307849c5d0c726f30a8c8d2c4a322e50786020937103c246948a541e1a73e4224027918b039a462431386c904a6039403e87cd067220c445e82a12656195c10a91670bfa0784177918ca34b40d481982350306023c8d282ed05be4eac1c2911307c606740d651ab80820ce445e91aaa6eb09649975371854645cc9cf9089005200ac89291670c424d1622188e6894b0b9c09142a3a73e422402a918b039a462431382a30086459c2ff92af039a4de48c442a3a73e42248c581cd2312189c15190c725ae21b445e84a5249e03948a593752357462c0e691890c4e08d40ee85f90cb113a6277922c894b4e7c8448029005644948b3862111ce11448bf42a3a06a40cc151916722fe1144247841709d2138424e84a50af10a8e0e691890bfe4e7c84480552316189c9519312839b4e7c84493b12296073407390ab095e459c01582a3094645cc9c591ab008200fc89290f50c1a4d14203917f09aa1d4c8c65345808244949c5885d10ca4d143df938d226146ae9cf90892762452c0e680e721560a8c25191732716462c318805523564dc489853cd8b9615228d5d39f211212bc8b384a322e64e2c02a9035206601b48d59125271a49de93b880ca71b18349cf90890056074492282c3042a469487a8157273a4e3488944af8c26114c47341cd85464ec48a5918b273e422481a9033095e45cc02a93db271610d4855917f22ce009422b90f527c21f2c3e491f310b24a84898806d27be449410e802d039a182c16493cca7c34e7c84490ab004a4a443ac9158a7b7462c25791732762452c9ed937322614f6e9ed9167231612bc8b98631273e42241519035206601b49ef91250052493a9efc04923554f76023933691cf010c47353dba31612bc8b98631273e42249ecc02b249d4f5e24193d590fe212a257c4a3054512ae25584aea54318cc95042a3a18e0a8c9d953d3842a46929e8c615279f0b9c0ef42a3a73e4224151802b004e459c87a93c788ae45fa9e1c2cb27850a8e9d8914b2316094c9cf908901ca013c94887cd10621b2c1515291a73e422403e815b02ba45fc88990f52522115c8b9843522cd4ef6319802501c24ef29e2c15d22b14f0e30581d0a7634ec4892939f21124f0c8558025278a462c8bf87590ea645648c682cb0c1607444069249278e115c8b3815b22264a448b98631279310d421153c7a78e45629d8d3c904664ec49e7917f1a0a172c3a98d030efe1e9c68353cf88b245fa9e6d18d0eaa45629e0c025249d4ec630a939f21124e948ac917f27624f048b3446588ca19ca9d8c431273e422421a93b0a7970adc19a53c98c2a077402293b3278f43d49cf815d21114f169cf908900a6013c89892e1218d4f0e9d9939f211240d4819815b02ba444c8bf90f50b9600fc0c192b325ca06bc2de84e2a7174e7c844938b086a010c8b353c188ae4efe0ae90f4a77b09649ddc07d24b207aa9d0d3a122254ee625190c6a76f022c12c80cea76b056c9d9d3a522b14ec68b993af8c7e198a9d6c07123554eae9cf908902b6055c8ac82e721e94ea632681faa74f08b41c253a58eb245fa9c5d39f211210c421a938aa74717040db53a182ae43d29cfd37b22fd4ab62378423255a1012016c02d043a49129cec03305920742952c43300be4a929cdc887112d4e6630f81dea72f157429853958bba07729c9c61503b94e468f99360a5b7131496d538f90ca1efc0e8538da57a45629c5d1670c26239a9c4c03b048546ae3208615257207ec0ef91ab03b94e1e31081dea70b117433153838c4207729c0c23503b94dfe10a823510b644929bec30503d94dee22d8086a6f31b1c8c55377891e12f29bad1250c021962433c035080e07442688866907b20f418953738c7201849b8c25124a9) (ReplayFast.packedGroup 6 0x3b7401d80451d2a3b2421c933109aa3bcc30f815d281a3b6aa08c4a31dc1065609a81948e2716641d48712a81f04841a8540d85d2076aa05c0a302fd502630c861709f1501e2dc8739029214c2a02c83f10a519be3b8866f0af1500e2c1918ca80305040a380208e031c0438885f6a7ff160c9fd53fd8c3a4f7420d80b38166063a115c56f0ad214c2113c22b06ae089a172c5b505ca12ca9fdc397013a05fa9fcc463092d4fde2cd870527e923de2c386ef0ef223dc9f953f5875e1e029f9c4c109b54e7e2d0939ea7d70e2c14493eaa7e317bc38a53ef8dce136a141c7310b6e1e0a13fc28306e609fa9f6c73126594fae1018228a7d316149eb53e78b664f961eb91e8a7c7164c8e953e18c9607e29efc6ef05a94f6e2668100a7a70e8c8e953d1851a080c33e80a304514f1e983922106654f162358092a77f186c0ee52a98bd24aa29dac6df07f54ece3708866a75b1c1c179482b9056097a9d5c5bb24694e9639987829057202441553a184060a34114539f875e474a169c361042e0b4a9c7c7070f014dfe30b92c8a6ef154426d53718e2e0cda44cc7b911314dbe39c8530a6db0adc17a53378e0a4ada8e4d1c906254ade1d685930f014a4641f8804a43f187420c52198c8e07e2905c7ff1111482611f861b03bd480e262852ea3c701cc8ef518d821a05f28c4c553090545fe33f8c34a2e704dc18942d784320b5a8b3c2c7108d452e8a5847e83030e442c280a3022a06028acc63b0cc5452e43f87faa2631fdc3f551258c3208fc1078698a22713f427c90f5808e4afa0ecc04503b1431e05080c905160664855c0e921131f8c40350358c1a00b2819c03b03b9111e30984469c0718e40f5489d805a039c407486781ee0b02278c02901ce203c9bc42a38b661e0a0e6c4d51c05023e0e684a7011d07a6310845111cd04b6036936e814f17fc32c408f83d24e7c84490c7009e029c8b3802b011e01f43e49249025a44c40e684a109e1023e8bf90c7273e422407090ab054603948a5808f030600fc0f480a722ce00ac81a90330b9606bc0db83cb07ce0e1407b889d024a048c8c684d105860b7c3048407271e44920f4c0a722ce07349cf9089086a478a09cc08b03d2032c09c87b4814f029c855917f0b964862053d17f10ce4624151804721ea4cdc8c685fd273e422486380e10116009402781cd09de106c20b862108de449405387cb240601f2053d39f211200943e991f3014e07440bb936ca1eb04b4898939f2112219c8c4862d218e10c490b87c910b2013c9888339117a444c87a9158a22704b4898862d0546011c18291130cb203d430085fd224a46341779208a1eb04b4898939f2112431c43391890c5a485c19c88bd24161962433d3c705474e7c84490f505464f1242fc04103b90a8e87a917f274a4624433914b273e4224013812d2262431c02782a301c242ac1f485cb2432459c21c85ff10be11248b9926510d221bc8f9882126fe4cbc12582aa90bf073425e84a108de45cc42f8404a43311449bb42a3a74a462409691310c5a4e7c8449219256e0a8a905c5f90c0217f4892918d00924dc28d5c6212355462e1f485cb0369219e0969131273e422401390c7009e0734072930f103e0ce403e8157086e444c8bf91730c8a47c2278d26522e5078602293d0825b04b48c493b3273e42248c5939f211207848a58867224a00a40969189218e013c07292910f9647cc9e1918d02ba45fc87a845709e2459c959860d005a42aa433d39f211204b48c490352066219c9d68045277d219e9cf918b21111c8e36e82c084ef16ec3c14273807e1c8a096d39f21120734323812d21ea09cc90f93c484e74e7c84493a1025b48649cf908903c2452c86380e5039a191c0279035206604b403880f503f64ae413b827306420c941c2915927564494014860127b601f43e591d123e6219c9e181d122ce4634161920aa757011417681d907561a8a096d219273e422486381e1229603940279113025a4eac9da8023005200ac892938722cd4ed69cf9089218e013c0f0914b01ca4864889812d275601f43e591f3276a44949bc885b27a642aa9dad219273e4224863804f03c2452c072807d0f964744889812d275646342fe81cd0c8e01140ec81df0c42459c20384d1011204a41d5801303f6060c8d953aba31a17f416193df0f9647cc9da81d127554ed69cf93b521114f7e9cf908900fa4ed601493aba756449290cd39f211210dc151412da2264e7c844812d05d64862096d0c703c2452c9dc912527b604b49da53dba73e422401f80472156459c9bc8439102a0ce490b53b5a76a04a29dcc0450c3e0bbc0ef412d839a191c81a90330016004c07b81fb257209dc1398335070a04b49dac4f122fd4ec6446850ca72b010c20b538d81ca493a9bcc60100594c4e310804908394ac631584370052180424546718ce2084a0f0c1cd03c24624958807122264e7c9da9088a433056c8ac51a58b7623a20f0c1cd218e4e7c84481e1234a480e21b91e3894245ca8d2c1cd04da191c9cf9089206a40cc90b90ab26f2444c038921f23c64564195832502ba08e487a82ab011e480a8c5c15b222507869cf9089218e013c0f082a3854645ca474c3d30f050a8e25081cc83c31f24924939f211210dc47541cd839a46248c582a324324494300862726260a8c0f090ab273e))) (q (q (ReplayFast.packedGroup 6 0xf401c84fb0aee125c3408221021211e46ae8f3f02de043c5f041098ae6159401e803909f6008c4668f390c0e06e411084a11fc200b41f7880d10221f542538f090116038c02d80a516a204240024f7d93f2122c7594d458116038c05449f982de05c4463c5cb035d1a060118e95007a00ec01c8edd1efa3b3c4638ee90d021d4c77246819d923b3c76e836d0aca0dec2b98ef305f2140434048c78c0a1b3c42d91f3116e128477084330c56195a245c29f118e122c2508ee08917231c14f891700460db41bf82450aca129c76380e509163ba46a284351dba3b940248f7d0ea61e1c4fc8ef29a8b008c072848b1dd2015403e87cb23a247cc7cc8ecf0c0e35127ccc02302e605d490080451dba3b240e68ee50ea63bca6a2cf7d248a3b3a245c0550d9e17ec21b862b091534e61908fc8941f129c78649f98da21dd46b848c784420db41bf82450da232e2460c8c723ee1012340c4d5059e351214fc29f122e008c34088c1119a087c3039245101a23244fc8ebf007a3fc24fcc24b06fe0dd433286c50d5a18c44fc803d23ba3f824fcc37f06ea477475648c186da0dfc122824b06ea0a042bb856507fa125c4fc8a0f0cca1b1469c8e95116623048ee88c925b23ab269cc5650aee0ff424b803b1efa3b3c23c8d60941f3afc01d8f7e93f31814011816f043e49144068811102a232446291f713f23bbc75f847900722f847cc840893f3199436286ad116618c4a084931a3e620ba466c8cd009200f475048cd9d5200ec7b9468186fe0dd414f827d0496245c01188cd1efa1a043039245101a2044464883112621b44150493186fe0dd412580e71dde477433286c50d5a18c477048cd86fe0dd414f827d0502092c48b836d048a15dc0b9856502ea480424b893101ce3bbc69c91dd0cca1b14770863100aa1ab4211886d119924c6022817502e64804125802302e224c450786c513f234e411082a1105e230c4598f3902ae05747e2cf551f8a4cc6190928e9a733b7421a941093f31b140ba8173240201f43e587cd23a220c415082211dba3b240e68ee51de6504c3a98ee8926305d40b9920100aa504449884a3200924c63628221054220bc46188b309463f82340cf7d1d9e3dfc07386c5054220bc46188b31ee6011c79482a582e605c40ae81571ee23d2c190814c853f24c414f82a51a723a84073836d06fe09147be8b2a854b34e414f836d06fe091448b893113f21b147be817502e2073c40888311fda0a9406f8e98854b34e41b6837f048a245c49889f90cca3df43628607039e204446288310d02039c15280e71efa0db41bf82450ada0dd48f4879f16b134e61b6837f048a245c49889f91efa34e2800c053254134e61b6837f048a05d40b8940d19550a7e1b6837f048a245c49889f91efa34e476786070d8a008c0b78171248a20444188a051d8e094c982829e9a7315942bb8917007a125c1b6837f048a24c44fc86c51efa05d40b88d39039e2044462883111663fb406f8f089fdb094c07182a09a7300f40ba81711ee611e469c825301be3bfa4fccf7d0aee159477789f91d7e00f424b8eed1fe127e64fc8eee9f33043c7a3493186da0dfc122857702e615940ba9201092e24c4507cff11dde11e41108cb2926315942bb817502e6480424b891700760db41bf82450cca1b145078e9512623b440fd86250c824cc47744a0f8442283c776c4791965283e1108ea913f3039c595496f84a232aa4acc51d066924c6128863300a6233e46781ea922f0db41bf82451fda24c41b6837f048a05cc1ba817512de40047be8f9913f209f40e18021122e256477786c5141d25660b79418922f3df40b78959122e3bb24fccf7d13f228142bb81730ada05d478c81c300420fdc259540d84a6037c7634f7d9efa5054776500192de24c41b6837f048a15dc0b983750aca05d424b83f50042070c13e8a051e3227e47be940d1dd93df610e82211ef93c6678c8253049e3e7278cc5770ada15942b98f0104a247f2502c17502e2037a4b7c93106da0dfc122857702e60dd42b2817502e23edc76a8fbb1ede2814111849707ea00840e1827d1f0627e412c80df1e0924c61b6837f048a15dc0b9856502ea3c647db8ed512623dbc1118a0512de125a502cf6f044605cc0ba8f9908f23e9c4b7c3f5137a0082498ced51f6e0db41bf82450aee05cc0b7856502ea07049008021092e3e9c23c8a0512de02744984f1986da0dfc1228fed06ea0db41bf8245282e129c13d8f190aee05cc2b28175281a088480089f900420fd424b8f9908f23e241278f08a81b3b447638ecf049e087c4fc50019e3208841b6837f048a26f27f6c17302ea07740e085e300413e660b98175140228140104f1986da0dfc122817302ea3e640108eed03823df410e84a71226038c78c4f9986da0dfc12294171f323bb41fa83f71fda4004017863900c250347be821d0c1a49144068859256a129c78c541b886a493aa0bc57702e615940ba81c300420fd42f18497282e3bb4a0d81dd1ef95086315924ea83705bc10e941aa82f15942bb83f5092e5084a0b5391a722216aa10c21f0da2283aa0fd1f3283b22dc32a54178bc605bca0b822128372814a0cc959122f027c48b541783ba3b3a4fcc17302ea27e44fa8020a82b087c767541382ea05cc31381c326620084a06c5e303b94cc60ba81732402) (ReplayFast.packedGroup 6 0x3e344358f00902b112c33147cd8c1e0db42b286630bce245a3dcc02500563b72222c17506da0dfc222823f021205bc1ba817101be09f43dc8794888b11140b78171096e06ba340c5770ada12ca25dc28905222d52222c09706da159434f878106da05bc1ba8171088a1d541f58bde888b025c307869d0bce198a0ffc6cb1b41042604b810903fe183c34092c888433fe421a8fe4853b00a40128ece83ff025c08492d905423df47748eb91fd2009407381ff1ef640d4306881506720a7444e921700aa108214ec435053907fe75c861b088a07fc02a804f08433ff42588f1483ff186c964846f25b23fa403e87cb23a210142e684a1249e3ff2084c09705423df41bf836d047e042425d8ee9042a186c22281ff20190a762508ffc83ff05d40b992011fd212847fe80e7004a07fc815863500aa05cc0b8807d0f9249243e791f728263d820ffc4a11ffa0fb4210805501ce009403e81ff0f9a092c418829c884305bc0b883db0b9606c20ffc02500aa01f43e487d724921f2c2538f15249e1084932808b019a175c7ca87b503fe04ec7b044bb8c76025c334836d06fe08fc30d81c10ada0dd42b284bb0f0620bc3ca84b50d321e0437c87070bee003c0ef482f86fe0dd435f84a704f512ee31d80970cd20db41bf823f0c3605bc1ba856502e21d3c3a383eb0f021a6433184bb03651a0631d868082130a8404b836d06fe08fc75c8eb30c76186c084444582ea05cc9008431094211148ac8eb8888b10c4222843522b23ff2222c43122b23fa2150c09706fe05cc1b6817511960a842229201047e4b62222c4a1088a10e421b9410888b3ab42198ea88543232c2188f7d012e0dfc1b68d39047e3a5421c843705423b9476e8ee1091a43d4a1342a186da0dec74c82a11efe40547f8821d0c32123487a84151e8e13b481b82f9059e32b2150c4a30d9220bc1508f79088a3c42417c6c91ee6111478442a18d92128c1b6837b0c323bb42468047082a13b417c82a11e523be4222c21d26f224c47f642a186fe0dd4251828101ce05bc150821d1dfe094c58380a3021a35ea150c6c901ce009415087d323e64de477f808b009e094c05289f313ee34d408387b48543039c41781571fda0a8477d84451e313a662bb856d0aca15cc7bb8e9920093a5669c8f7d1d2a3afc7508e998d92189c300941f26f134e64658f7d06fe05cc1ba817524023c7474a8ebf1d5210cc75684a31d320a040718d389e3b05d40b992011efa0dfc1ba8439086e3b747f88fe101ce128c1408f091a73094c59648cb9efa505c7c092b1004a039c92888cb284234e2465d251282e3df47c092b102ea05cc90081c107ee008402280e706fe0dd425191dd1e761f2419c8859117a4b4c22494231e3a232c7ce864d23e24e2aa11c6c9261a36841298f08a7173d1c0ab8f64a5a740549868fe49e77009490b807d1e2201447db8efa9a73039c012817502e648040b890051fc24c342ff88b7117a474419c840700fa1344029805120223e347ab8f3b029a057469c5251a82e3df47c092b101ce4b4c25384a11e1a022c02792170f9221643eb88cb019e3e341259250a5a7505c7be8f812562039ca1252b182ea05cc9008f7d1dca3b7496992b11ddd4b4e0ba817324023b747be8627261a508c45a8ee124924b4a958c02b27153e067be94171f021b249588ecf1dde00a49c5c4a11dc24e2ca1054199dba4b6630c92d8a717129ca0c52b19efa505c01280e728564ac47be4f819efa505c04b942d004a039c7c0938b2563508ca148f789f0318ac02a92b100fa3de419c88bd0cae4cac2fc85fd1ee63e04228848d285f13b420a542d9dca3b3c30094231dc218ac02a92ae9eab3ce40ab8fb71ea950aea10938b8aee15b42b285731eee13c49c58053009e40147c6812d1e1950a6278938b009e40542588f10a84f3b240ab8fb71d9950960129420a56301549585423894611247be8b35283303940738ec6a82f27e4759541580c2463a435c08b01c621aaa09c505029d50462508fe0a81b011c35152d9891a4b228fbc055084940460b9816f008a04927e4c66924b53efe7d38ea58c323a927dbc17302e2147c0a74f998bfe18047d380491edd3df64fc8fae9ddb18642288ea5891a1062658c36d0aca245e48b869897bf12e40d949178ea61e02466c7050f011ee625c81ae8d0312d4331453d8c82198a084c4590cc5025e1b6837f048a245c0848fb71daa14f47d38faf0092011c797803d004623347d98f6f039e205419c822303723a940b7845119621a047d583ef00aa10dc03e8bdf020a025c3dc4681a3e21a02658cfb31ede073c8f988b70c0e3a943128cb1086e3eac2508fbb1abb1b0432a4cb19ede088c65848cd80923b54023836d06fe09147b78fb704463cbc1b6856506f61d4c3c38fbf05f20b3c3ba8d488d03055c7a7453d82123b547db891706da0dfc12285770aca0ff423c84970d02088c7b78faf008a3cbc1fe816f0aca15cc29e81db0c3e3efc28084d51bbe043460f453d80763a94022836d06f614f421c8fb30eb2233417a453d99fa0114797803b1d4a05cc0b7817102ae05747a78fa3251e053c1a4853d036123363a98fae8d0315942bb83fd092e042476a8fb706da0dfc1228eec89172d345ef809f1aa90426084829f93f24042084c91706da0dfc122829f091627e47be85730aca)) (q (ReplayFast.packedGroup 6 0x129608881d083f33eac02a829f02de05d40fc829f247e18ac0b780411ede12940218fa71f3218ac9564445800a0a7c2228fab00aa48fc011862b053e05bc0208f6f0926129605f821509e1111614f816f088a015431584a5092648fc05f8023008208547bf84f1a4ee216a252c62b053e05bc36484a5092649bc05f80230086010410a8f730c024e42252c62b00aa4a8c9864445853e05bc8028493247e3df405f802300823f8410a8f75261a47ec42d429d847a124c06041f9804600ac0148fa71ede125411e80c0819f008c92740cda47e0a7a002c29f005a231c003804d13ee001403680cf03f203347c18ed1004a01f419c88bd283e3bb47c840cd805a001403680cf053e27dc0fc829d00d611140128ed51dc23b340668eef282a056c2fe8edb0e963bca222c62d005a0134463807d0f922164997844504a2493c7d54445805a01ac8028f65202a22840ad903b0ea23f5214ec02d009a231c7d98ee91f2a408c012844483f300b40038cad03f22cac7fe41f9886e0a72067c4a7000903367748ecd1da23bd421b88a0800b27dc016804d118e0a7c00280cd1ffa3eac7868ee10116009414e92170f961f243e988590fae4c3c7c680cf0496094c0fc9004884b049c2b683750f0507e614f861b005a005c334925b0c8e005400388c706f615cc0ef81dd03f2085405492a908de1cf434c87010dc90a76218843928263f82066c02d009a001c46380cd086e18ac14e8071278218ac21b8ec70a6a3b342528680853b10dc016804d053a009476a8ec724f23b4214ec62b086e231c927428d88de04ee2ff8404819b00b40268007118e0a7c7d98ee91e2a0094595807d0f9221640668f6100e23e5431c88b0819b0a7c7d98f151dd200b40038b2b10d6408c33488c7009a009403e87c90fae492404580050c3627dc00a801700f20db42b2812f0f9e01dc815864724b604ec12581270cd21afc34c84b50e7a1cec5be80cc82770a7c0038b2b009a009403e87c90fae4a1a002c9f7005a0134463829f06fe0dd40b8925f053a32b403e87cb0f9247cc9248b9507de0a34125827b03e20a0403880051f663dec7748f151ec206e444e821d01161ed42e68c3b02761092002c3ef118e00b4026829d00fa1f243eb924924be18ac21284f11dfe3b3c7a5808b019604ec09e89c7000913c6463802d009a01f43e492490c5610941f787d70f9606e42788f051daa3d3c04587b50276032a278c62b053e13c49ec9418972b3ff47d58b9510b63dd2656d25f005a001c76e8b2b1ffa3b8421c8fe125b23a62595c437086a40347768fe8851b27dc14e88c7051a3b747d594211f650a364638b2d24be231c595828d167d27de016807528220dd4037837f04f60134003829f0942505c4fb8f951eda3e0c7688cad1f11505e2218ea493ef00b402689f71f76408c7bf8eef1fe232b621c84f093ef0a7492f802d009a231ca12881f067201f4a0b82591956509c4fb84391959509e7d984391f4d509631992a103d6508e12c8f04a83f3e547ce930d1f11506e2219412a82f3c5421c8f08894b01f490b84a4a82350447d98ed5005a01bc78280751f06013414f9417277a12847dd5417886210e47d39413891a47e2a08c02d00de01d4a0884a11e3150461ba802d00de0dfc03a827b118e2cb2465c8cb1f054ea61a58150a4a30104928538b8eb23eba9bcc37506fe4cc68ee8eb8a5a701248fb52b18476124c05f52598c820a82928c61b047a077291fc49324dd480630793ae8be305cc0ba85f10be600828fbc237277d40de3ac82f4a06b2d1c0518b709f03172c25e4f7d8086123c9374f7986fe0db40b78175017602fc02082409e8f05cc0ba81c300ea008279dc60d006a203e40792449e53014c03e4f1d8b5e066277cc5fb0cad3b767d984371f553afe21c8fe49d7301d49d44ead90a20f7a754c34f07d520b6128882d25413a8630791589d2b11cc4244d3982de05c40d74d359146170a463cd3502de05c44638ee4894b05cc0b78027053a12947644d359a6a3df40b7817101ce06bc2e58eb29a6b27e47be802d00c63b940718f10805b00b40b78171035e12e40434cad9dd208747bd49f793ee3b7247bc11111ed2f7e13e80de972b15dc2b685650ae63b8410e8f76969b2e5458780a316992e665828b3701462caa4fbc21d1ee527ce1bf837502ea05c406f84b104f925be03e87cb23a248fc20249319efe3f540f08f46922f05bc0b881b08d03056c76d444580fa496495042a18c1e198a084c6f90f01025e2518f14805b3df415084451d7200b41bf810906ea128c1408ee91e2a022c811804f01ce4ea47ca8633173100b615084451d723df47748109012e0dfc0b9836d06ea05d47fe868104fa070c01690231ffa18c475c80e7004a506c7f44815a6623d82340c2a1088a3ae408490231dd23df40ba81710d02070c40a8fe9086a21ac06f8f14902b3df4774809706fe05cc1b68175005b0fd430c9201091a008411f8047005a4034228942e805b3d0c7bd821d037201541f7802506da05bc1bd902705f2182c167802d1a862f6c082880d01360012340c1090542111481186311d7201547be8ee901ce00941bf817306da05d47ca825103d6207c19c807d086a3fa4900823f1ef608744b74445888a04242bb856d0d0218fc2594681888a042404b860f102a1a02465ced11f3a) (q (ReplayFast.packedGroup 6 0x218c11f49f7823e063a4f9c587021e0e6c0be48e98b6623a24e3c38b052a0f7a4e1c4150b3e4ff2210c58d084126fe1ea80dd034525be3248523085d24c6090870d09f9232e2b1818e916304cc8c848a19dce3b942bc489d82924cf2435ce91032d216e0cc908901d520be2d68135032d20568dc83de8faf0a648cb47cd8b7e0f643c147b98e0e1dfa39dc58f02fd18c635b872f0f2117c62c6809f0baf03a43ee87df233a21ec8c481988b9b16cc29ac7310f2113de34b923089e31ac42fb444f8b8206d2210c09f02fd0d6e39792d0862f0a441478b9a862b0f6499a42ff86c20ecc1ef829d85fe096a139c31706b60c520c6c03f031a4b34139427981ee1c8a0f5c053265d05d602384f68273165c23192da81e3019490240cd859e0742065c6c7265501be2468698800b27e40028eb301960a7c037923f005901be06589f9053e15b42b9806900ce018c032852f00de0dd41bf827b02e22cb458d8b3b026a3d3c7a6824f1df5032e0038037005902d60308534812f00d43069244804f05cc0ba89c113860082002c29f016a009c04b800513f21094210406fa47e231a013c06f016a0a7c002837f02e60dd40ba844f004e0fdc7a3844b094609ec2508f1914423684010804d00e648fc1ba837f04f63c6450f8a23118e01f43e587c910b21f5c36585770ada15942b98eef1f3a47f409c8f64804f0a7c00280b5089e009c03780cd005a231c026807d0f922164065806d1f1a4a8425390048197009c14f8005016a10947f080cd1dc201bc22788c7005a013403e87cb0f921f5c42c83ed06fe0dd478680f101164014140942504a63e340658071137e4d4c7ab40f183d63a82013c00501e2009401382790f723b2422b8ee484f30a7c05a80f1005200ac14e82791ee50a7614f80b502de05d414e444f805200ac0b78175084a1ee414e8f7281e302d414f923f01e1111600b926681e30a7c00280b5089e03c40f5c02d002a183c31d80170cd217dc1bd857303d61b9437e86f903be497c34d41eb802a183c31d80170cd20db42b28127096a1a62078c055118e01f43e488590f9600b41f7806f000a15dc2b685650ae607ac2228071249e17342eb86311dde47f47b2889d01161ed4078815b1261113e14f80051d420154463807d0f922164037860f03d614f4222c41f11963c6470141eb918e00b403692c3249e18c47ce406f800a01bc22c8fae80df0a7c00280b5084a3e9c015806f1f5607ac02a844508de124c463896e888b3e047d7442588a63a920f5c431086a3efa037cfaf084a10c40f5806f1e0a0fdc05a8f471f06014c002829f1d423eeca128259103a1f6c22288c7250e3b52212c1eb00de3c141fb80b51e8e3e0c0298005053e3ebc2278ea11f764ef491f8ed483d702d4002829f005a17c43078faf092632c205ac007005a00fc05a8f2f000a05749c58fa2816b0a7c00280b50c8205bc0b881af09720a8205ac1eb012e0a7c00280b5000e00b40218f891f1a10d40118f9d084a18c49c68f0083d7025c003802d0086001414f81e300a613c421080b5084a3c6439d87c910b24a840f5863920091cee011807d01ca3c42340c56d06ea47a205ac007005a19a431d882f0d7a02d2278c29f09e2001229ac63924a913c6003802d092611643e644458862124c3e6442586fe0dd413e8a04816b0034007860f06da159433486bf084a1a6405a869a812f001431f8097053d0a96306939c83f304440878b08819f04340bc409788960a82002c29f000a025c2188863019e10dc21c8ebf1fc20334003803f1ea9033e04b8005053e10c44318fe9247e403421a8ffd000e00fc7a181571f6e3d8204bc37f06ea05d40b881f91f660a947ca80971ffa111400380cf01ca3c54252c4a717bd033e31c80ce888b03340024097800a13c41fb81f9000a05cc0ba80971ef607040208020812f001415281f91f2a3ecc02984451fd200ac04b807d0f9647cc8e8860d019a101c0e8803f02223d0a152c1f9000a3ecc0b884a507ee3d1c01f8f43012e05741528fd100a2205204bc0e5012d0a960fc80051f6611147f484a507ee3d1c0208f7b0c1a00fc7a18075005601f43e591d123e60a9420344a5853e3ff42528f7b008248fa252c055088a3fa4015829f02de1834066803f1e8612940728f150926129c05f9023042a18c493b9244894b0154015807d02ba1f2c7e891d1039a409c3ab900c888b0a7c0218279892a49ba0fcc005053e07e4222802b00521a0413c444583f2128400281f9094a0fdc29a8f47008600fc0208fa71fe21b242224535800a07e425284f1053e1a047c489f300a63e9c78480e50a6a01f2340c619268914d67d38f190a6913c6278829e894b001414f84a509e3001c91f44a583f2128427885ff07fa07e41bf837504fa12947c18fbb1f5e11242519423198512964f98f19094a013c29a80e500f914d63e4833910b222f4997941e894b3c042528053231d13c69bc81f8894b15dc2b685650ae6128c8fe42a5894a0a92222c1711ee63ce43008ff10c4e195c45b91f3247a055c7e24279a4a23dca0fcc005088a07e413c8023019909e614f923f053e09e424984f084f3010400385770ada15942b9821504f247cc42d8f77284203942538efe84f309e43e5886900fa03944758a0e84f305d40b8805500a6013c7c68f0d04f2037a278c16f017d) (ReplayFast.packedGroup 6 0x1c447e8c3c9054e0faa388c11d20560e941e683eb24661dac1d283cd02e246d40d285bf0e221c4c1f587070f7247cc7b282370572287c7e882f6a05734b4663811d074a13dc687923f1a52486435482870e2634642c283c3034a2f4c04f810f02f61fd43fd88fd10fe1f0c38387b90cea1b5424186510aa640ac3ae523f874a0fac1e591fca47b4bdc01c8013024948ce08e876b074a13dc1f181af02de16845be939f0d1a08ec3be82e3031d488632386bea43304748fecfbb035d47ee2dd91e90f061ac439e4711874a1c44349877ea3e70e9438387b9046e0bca8eac6e704761dfa8dcc09f02f546a622584b2a33f0e6c2105005a00a201208ec11d1c820f341ec81b4a3230e6c8d4518d89961cac37e8ae48ce719cc2fb4e4195e234aa465c4c110d5047608e91d711963902858c71d1889232e1a7811d054e232a813c2b7066140163f68164823b401408e8cf49dff019477f411d869e0472777d19d0e393b8647d8778823b401408e8cf495c33dcc9ad411d823a232e1d283ea8adb1574271c561096512b623184b2888b0a4c69442db874a0b6c11a82e71195096e2cd8ee0823b047480283e919e9047669590c7023a096c222426185e21c34092425b856e078c14383a5198e34a42568fab188a0f043cd8d2d0eda1d0c77788071052098412d86a5040215b491a44ad9a521e6c69687cd01860cbc0968314888b0474695921927c21e4c578411d9a56138c08e82b706660cc4813872d0e721cdc15b8f9d074a06bc0b78fa3088a2b840a79191003e3b420c3c063030e01fa041c0630106061e00480de823b138c69589e113ba3eac6728c4515e204cc14181511a4206bc0c390b1216a0c1c2568121023a3462256cf6513ba27848c6418782de0a0c7b2876d0b7613c48f48f91095a045c0908187232b0fec2bc518d9f2213c62dd863109e247a2578d18d1a51138e695817109c60adc19983a51f46409c7ce87370e5a2b848c88af11da146463cd8aec95e31e6c5784f8993c2277476844e3998e138c67242df85be0e12271d0c709c634aa779c83b0fe9138e0d28171050e1d9c4f089dd1a522f4c0b4839b0b1e4644097819f0f3634b43b68f650f9a030c3988f89020603d48d481530fea1fec00387e310fe04943868ef3232a19d450f86950c1e343c3b2809f09c611842414ef38e1a27744f086b101d601ec68185451de53e26694879b1a5a3d944ee89e11f22287c7c4519590760eec3e68f890e2e3e74158884704aa0c627c4cf890f994646694879b1a5a463e18a84a7018546363cd8d2ca18f401467a5027856e409a81dc06502a540ae38b878ea04f1ccc1994f9581923d0c3548f95100d15b62b68384a04722143f55015a14241bc07090bca00b3bec6954ffd8e661f32188d28f264909ce188836104b60974062878b04e6068a188c30f062204bc3c581a3018a09827f8c73902920cd27f4c13306253be62cd8ef88e3b16bc91c471b8e361c743d993389fc34f848ea81f700e214ca7ead2610de93f46007812490570ae417946898d5220aa342d1af02f1173e34485cf0d093f161ab83de9f7f190c3a24edb874a3b6c1784fbb8e0e2df22ebc5850bad3bbe7778cc69f6f0fe40934fb3813e4652353c2090d4e097a7d7c38d08413eae66380c918893e9e09783309ec3071c7b04fa38ee2083c1c24f9d874a074c38582f2861705ac8ce88270616211a7a1c5af1e853e6639982769f2b20a41304741816e1d027c8c1d30e160bda7c6c5bb23d13dce06c8f729eef3ddc1ef4f89a45e0d6a777cc451dde348212bc36104ae0c427c1c3c1033104762609232816704740594eef81920f047774f81a7d63dfe41287fa9efb0234003927283f701c40fd4f7b822e04740104273825e09ca7bbd19f03253dd61d392749ee703540104ecf8a823b3a7b7c37906d60bca706ce0d026a31c2572c2bb0dc9215e17982f5008a07723f8c7f110ad2b865708ae50bed3d9615d86fd245519ce23486729ec30ae40104f578e161d72185c25b0616064a3a0c59f031d1cf63a0873c9e8f09f47a382809eab46d49b283849e9f01049c94f4d826e14427a3c06d25713d0e06481989e733b6c17c4f2f870a46d410785f69e33343c2108bd29e2b467c1ef42db874a0b6c9d34f1180861072786c01902a53c2677d8cf49e0b1b7c2fb4f018b761e4277fc06306293bee3d48d288f3316fc1ec87989df304840c746b98d7217da77ac29b1a511cf639e85f69de71d943af866106b53bbe2d681989dd301049c04ee5827a16b40cb4ee1874a048405b818e88171514090840a881b1034311440b881613fa76ec5f71da207cc1994edb86f2091a374c6e9115d3b56121824704160ab2768c72d0e6e17da275c2b709d53b3e21385329d9b0f0486340d180b20342763c45d25313afe3168ef885a70e4416949c38c3a270a498c59b12613a962d291ac819b182c0664e9980aa4f2247bc39511ed06562d681949d230e4c8c64e03807e4b92658c06b25f932b6029937482db016495a40f382da03ca61dc397141d1ee61d487b88e770e6c39d46318b7618c23e7c0611c05111e31f8446839b00cc0e6405f80be1f3a4dfc5bd137d09e6171827882eb18740ba4bdf80924e0a5cac3a327c52df62d093f4965701d49104a1f879a48d498f8782941f1634a054a058b1a46bca054863a3f2))))) (q (q (q (ReplayFast.packedGroup 6 0xd0404f87f50ff61fe442387e3106e0b5437387810aba1114139825501d109761e5804f073e09742dec34d07d509766638d2d15e234ac0278d290d520a1c3b587690786047466b8bd3072605a41e5839f02e20d3427b8d0f1e3204342c6809f0fea1fec3fc88fd104e1f8c44380e9018a4b34690935b0b561e3c38b825d108e080412a8385064a099c68c808927e6475484842678b32233212ec36105620972113c115243108162ee86be809f013c65b41cb86b603ce2ce9432809f013c0db40d38e6e4daa027cbd3009e06ba067d2310d221a2c2ce878113c2277437c936b1f121ad40f991b6809f191c08e8cd71e121c440678191013a0e5c12589df13b634a46878f190b1a19f43fa87fb0fae1f8c412887f2822089c1148483009e072c1b082050aae034c4df87d9025e1ed408380f2819f191c08e8cd7013a0e5c06783a30b3a1e0491886910d1619d41e4876b02e246d404e8397023a1fec412822904020e1436e81710ed616f44df80dd04ce0fe407d86ff0d6a1c8c0f98284a8770e8c3c054338d221c0c267536b8b3a48c43c0868b0d224daa344c3c10d114c7e31f85f69c2f1c1426747118e2206da507d3a11efe283a388c711196d1ff615987fd141d1c465e98f09074604741cb809d19ae331c3888d29040604340bc87fb104a08a433a867d2462343a6ddce171b120efc6dd49c7909e271a7ccc3d31f31499e98f87f89bfb1b849334275a86637f2048c2750121085e10b884684bb0ccc0f1825ca87301ec0b054378a8a1d92a0fc10702261ef2784c1af1e12507c695526d8c2a077a8f2c6fb24d9098e13191e4a86b1d7c3088762a8671ea47095405a80a21329efc11527bd50c63088714a85f163c7485405a80a0f7aa15c7090ec94fae1c98589022a05f28b9c03902453b961de8ee49e1334ac9f58d2b1e12339466383bb1a562f4c2c7811d19ae0acca1581af07963a443fa883b285a34b43e682830e2e45cc690542d8f3634a2a15c11d27eb335c1a08ce4a70f0f549de531380924e1a948c13d0b5a0c4c9488196a4cf002c16052578566163c0868e912433470c16a48f991f21f147484ee18016004c03f4e418e1217da42bc58f07363b8439d470180824e62222c445198d1bde2d781968de7006c00680ba8d73011491d45d18dee174437944e38d661ae2133c0dd137e16f41fc86b528561a7433591f504cb12cc21384bc823b4fd47dd811c833f19ac259411d836e0d3c72091d7023904fe0038124823b499c15b93f5023a390409f85a10e0e0ea442b8786827f0f2469c83a90ed60adc1c29257236a06bc90c91ef04ce0994389902706664b340cf813f26261c042f485dd0c920fec271876b27a615e4231869ca62748ec9ec521987524862380c3a9001e1c0497dc2f5008a0bca42fc18310bd499e72083c927ea0ea408e942f06f20aeca16878116fa1dfc2ae85610b3a06bc06e92670cd24bec35d93130d3950be9fa83a9023a50b442b877ea85b1c1c9fa542b937e16f423184b30af214948fa54298b5e0f140cb4f1d878a3c72a13d2fb0ec950963ff8894a8474a3c0405267a4ce0a12a10c6cd1d79507e7fe8af0a8333b0c3ba8ebca8230284076540b895a12d498353fd87660f7a9facd2b1c824fae8eb8af0a7c7185430882f6993f04dc0998c9ea11342240c953139eae4c4c3b253e188d24b6a9ecc2f1272207729e4c5af10b51a6e30d869aa4af1dc492b46b58d6a1aec2fb53c1828a04fc01053bd81ba26fc140807104f54e9e1ce92188c8f32dc14c8d2885030a0413d8647257119c61d4938e81230244338539da36a16840b7939f246619a40614e419c823eec9ce53a58b3a48c434592329dff3bfc04040b38b3e0e9c0594e419a5639049ce81a51e114bde97b92f1031d3906720834f03694e76720834f036d4e3626685788baf19f42eb5383900a4c7e3f681628baf02842eb4ff187a23fc296cc70d1ee93bee386859b2705217e9c8885f05e1316e62d8dbb0e3a3622720d2d9074e05bc9c6876d1c8216849cf931f07b2030c8da8669246539066958efb1c814e4e1e993a4a7230bc430f82f4a4fb49f4076538da5b23eec6968e410f3e34aa720ce4119e94e2e1b28f42a63f06d4720ce411f764b62465c5ad1195390608e92d9074e4c7c720468981921a229c1c121265d4e062c586790ef11a263448f4286cb20241b2485785e6186c42b537987fe135c2ab847ca6eb0fac1e581aea6cb03242eb53539efe08a2139c3c3104e20ec139533987b606da0f3c34307bd07960f381e511314cd6035814ca65f14ec8d0531f879a4b42989c7450a4216e40d152fd8aae144296cd2d9036d49e625f9278a5cb1fe43f68160a5b306bc1e5811d073a4b4615483eaa59b16e40a481a29c2f0eec1e18e16853b200c40387b110520a72770c7ff1dc14b0e0b487fc86030c0442352b58ae2158c27d52778ff620941134711998e0a2c65b411d823a1c4493b8b7ca55b04bc0b15279910a136a93bc70702391c4638881b6a4eb155c26d486b8b5a21aa939d19301d944c68988166a48b1624922526f811a001c9384ef59dea33d2933d2f90965497e3838b7d036d495646288b8a49f16241c69245821e05f291fc06300ce09ea919c76b0f9a030c2df86431f6d48661e483ea8e230d3c38851f3821e4fca815c41d2626010c11f4711874a) (ReplayFast.packedGroup 6 0x10d48b453c9838a09029d2d37f20ea4e762199078a6ff10dc21c915aa68715fc2be8e248d43186c35052918cea001293bc57f0afa2e82934c6110c2a0bca8f0c6130835469e2c0857d1c65465660b8e2d013e2e4a895c5830afe15f460f4f0d80923c3288ac2b906fa0aec8ca4919883200342fb4913a22a24641448912a22b0a5414789f4a1fb3b9454150db85724d0a85fc5810b062f5a819c61b20650bbe8fc82eea16316042c1857f184942862c0857f174d0bbe27d82ef09f10026004800701bd417659a8cc3051e33b2797c3a51e5d40ae3fb8c3aa04f186420a4f118c323c42802c37106ce0be27d5c03905f13ce640081969e1b0e9402180471e7101b6035806d204d32ae7728b7a897712ec6608f0d195d094e129824f225512ee65584ba9f2b09648a04f43a142088c88a4f0d85162cca2f7c5ef04253c162c0857f0afa39a277ac56f09653a161a18b309d0743f4837815721b512ee25d8b2c99570a541478caa9c8301ec21d450d8b4a143271fd0bf20e603848514e3780f6418270bc0111e19384e2af86e490130f040b588088df71bec720478f87b21e3a706c5991c2d37f6051867d24ee30ea0e5c6310b76072c345922e83974dac0e583670f05283e051867d141d31c60b88c71034537c65be937f273d34b630b869c9a43013c59e4c9fa33a48e2404d19d1076211c0c98255061d111630b93f10d31013e02781b5019f047406783cd009e475c2dd8445246a1e0c4048d2105060bec64f84a71f5642ca690c3e91012033c9fa83cd23ae16ec3c19235009e0a0c17d8c9f094e3eac85a4d19826a401264fcc9f1c1933961de9404996f0f3413b4c718e820e1213acae72669013e067804f19ae06943e6871707b2047477a8ffd050609d465b813718e233d43d48d2a99af0f640b7876d075e4e72663c3d91ffa0a0c0a94c719c2638fc746838f18e132de7418e370f523a123a0c3290e8131c671f8df118b70ecc70a4c458dde045482e41df9f4637f40ef4ae78032004c06f49f787f23c142bc45f1878203242f849018b76128491a48bf8d261c0c3bf48099f32033a3c7c1710eda46d49d2474181f61a22370d1d705511a2637082c089ef0acc1b0c3bd25210d5e30b871485af0eac3a040cf9a5a04740678cd68403166c1d580b113ed03fe04f9273084103de03891e0819f0b5c6948cf5009e05bc067839f023a03dc2de82010ed613dc2d08b7d04ce1c0c1ab820b079240ac1f583850eae1d5413c8723031e004c07f828125e212ac22f84bc86af033c1cf85bd034a0d842228b7d0dce099c6728cc7188a316c344880306ae20d46388d1881ef033c1538287009e05bc1cf879b023a08043b584f70b422df49cf82670dce1c0c33a868d047606941f483e30efa063c57382b101ee040c0948279001e001c17e8ed1196e331c62286a9078616bc7a18f950d12200c403880903c6014c1ab88350f86240419b82d50f1e4a049348505104201ec45f86d49a1f032442d4cb7998e31147d583c32791191e1e18f428baf0ac4172c6e7044d033e06782d78f4634a2067c11d19ae013c6948cf5019e32dc1d0820116fa099c373839119ca3464159834102220b54419919d034a42c2100c79b1a55033e65b879b019e512a069c739029d033e1c883a1069a06941e4816f0ed227844ee8d2b188a2df49cf826702d60f142d786e70e061be468c8111019e028468780d30d1604bc76e81970562200c3d8883505ad033e1338d190cea0f143b589dd13c20f2432386b5019e200c4038823110a1f8c1148201070a0b94687869d0b0a175c33593f3018a099469042e593ba27841e480d3064a469a067c9e113ba1ad42d783c51e3a065c41780c5025e3484067873905ca1264132544b8c8e069465b8cc7188a080c34440d387460d34069936b03e60cdaa24c1f30a05511e1d185bd878e16f2a22c2b3044d510e1d18266a34f08a40748201234d51061c482d4a87f0314132543d808a08faa19c149137d01de0a3842d00ed50b639584cb0a59492e324924aa82304449f95405900a20fc6dd4fe984060e443d84dbb85660d047f44d89872a1de262dcdbb1e86316a132c5b504c931c608887d786820b521b0c361056631c43eb8d88a7bf150425e42c78162063a112c8230f620b1c11253bd8e7214ec3af4109875a0422966c33f1e292b9e8da83ad15cd4aae1d683849c2b0cfca02427584ea3852919c61b0d31089e1c9822727d5475600d801501bd3c261ec876d02e246d48ea91d297a74b04748404f809e06da12ec33f07bd013e12e91d7035e3c2412e804f023a48cc2cc8d1917a6335c66393eb0fea20ec7fe8ce507760acc3e68717079a0a0c690813724ab0d041895233873e0f343b68171236a4f4c8eac68d246520e63fb8e908f8b0e4c0b488331072211c3e2854f1d21470e8e18e90a12300fc0914f8987264fac8e193de8dc71b8c26682c084bb34b412e8f89035e06dc02782a707aa0eb410585bd27793e26a168d2a9e334a3c3514e6d857e0cca578d2ab0ec5277e736809f185d276e00c800b0175233600c80ba8fb30a4c07447d785261a2212bc2570f1d097612e81ae8e230eb427b46ffa4aa1a0a12ec25d036d1b76253935a84e71ce43b1425d84ba33946968af11a56047466b82b30ed2331c1e18bd3072605a41e5804f073e13dc6878f19021a)) (q (ReplayFast.packedGroup 6 0x10dc46d88bd0672206490b806b1e25498e94a92caa38f057479e516f88f210128b1c4a31e3545567c58f8f28363e6a478c05311e144a63b8876b2251450e3b8876b0d823af4894c2370d35447e2508ec0a22f014c1fb87710ede1db40e0865d0bee17e488b911922521d1428e911ea2534df47b5511f80a64df47af511982b63d8a88bc76f0eda445c81687450a3a403a88bc76f0eda10e47fb8fe7221b14743a250bf886e10e47f14d5d8bf6357284fd00f086e3ada840cec5201610d47fb50639d463e3c21a8f8aa0333adc7fd84351fcd19763b8876f03820fd431085f6814f0fdc3b8876f038219742fb86250c8a029c32d8ff291ff40bc9868fee8cbb186c30f88ff0c5a3e6c7d086cf0cb923fe47f934120613d3e315862d1f1d33fe369932a976b2ed47878f03282a3c7a5dad24910b24c3c7cf92d71f1d2e967ff8feb086a3aea47bc5ff0bfa3fd22e3c21f213d14662e3851891bb23745db867f1749237633e867b174d236e316865891830b9c9444809876e0e2415983df1012213a459c10f24ce4912447c3a90b264e3a422c3cd0f05204e099923906824e0a3dfc46311b91dde0158605080d1c0622d92ee8dc30ba438046878e720532333c0252615174611a8bde8b2f08d47a74409911e145a201c63924c50c0623c802f118222ca0c6c661010e025e180818d012e184c30786150e9e1d1c3a68597080641d488b915f22c61b0c368802922c244d49e184a1101a456c42c82ad049609b43e7912888071d343a786610c1e184c0c683010b2e100c83e843522d64c1c0ad910a88071d343a7860f0c2606341808597012e18542fc8747080610048409063059600d436881d1081241ba201c74d0e9e19843078613031a0c042cb80970c2a17e43a384350056199c88c916f08061b4416593c3227210264088813118a236c2e886f107fe176420486868ccf4c1c25086c302b644322cbd151229a41cc361843522a612848a74409842a0aba201d16b0eea45ba1a3c04f17690c0604b866119da0c040c6860f0cc21d1c68384cf0b261eb46814301831a025c33087a919d9086e3cf8e60831b1d343a386610c1e184c04b818d1a5e086c67b83430602339a181c1371099086e3a687470e9e183c3308613031a086c69743018e661e7c698421b843645420c6d39f0f723834066877f01e634145ea8cd91a3632e4688811501460ffc870818d21490a969838b2b0661086e3ba9154812f184c30786150cc21d3c3a3874d0b2e0d1c25b8096827f004c09f40cf908a341204bc597019e1d343a3874f0cc2185430786130b2e0d1c2fc8d290812346c3a687470c1e184c2cb874f0cc218541a38d05217e100c23787170f3a34c4399873119ce348c04b8775026e021c8858401260e10d48b54097898216942c087670c1e18542fc917d2032447c8aa8777012e2044462830109b6220c42482a50cce086c341430182060b249f18cd8854b222c75283030601025e26082a503a2025c26d82b30436220c445884706063a92204cd29217e11bc268879d1a6223dc8be911f006a102443287bf012e085410f86e1228523de3ba911b22a200d49e191c708110d1e1a384bc819f1e9c0678b3c868f0d1c6828cfd0cf24cfc67f88f71a021cc4a01c79b1a1123de47b8cd10f360e741798d09056e33840d4813705f6442a99fcd0509fe164427c8103035206ac2628c3d1796340499f85ad0f3644cc68483bd07821ccc8eb8cbe868f021c1a38b3700f610021a3c347217f458c3ba915e868f06a40438401108a19e41a39150908b01ec59f4401a0fa1dd484043478802021c1ed8679223641f48be879b086a0b2c9e1916b10264c1c48088452216312c09983468b2f1d1c30793c70c261854330874f0e9a34bc68385971a262d04043807b20c641f48399081217e41d2930c7a11a6532ee33e8cbaa17f19f416583ff012e49842e845978e8e183c9e386130e9a12dc69594031a3a165c27f84f9020615bc26284971a4a02542d2818317ae42fca2dc17b2813472c2e15403a78e34ac2be8d2f0e2e1e8469983cd0e660a0c6748d251e9b169426085c31146222c7a653c787461dfa984c57d0b4a4aec9f951b98b2a063a8d0c5910a72468289bd4090d321dc49845133a3224b040cb51279d224b04417447188e22122860c3d70f25119634584648e1f1a443878786a17b14fc0d750bb872605f2845d137087210dc899504da116039c82648bf8b1a46e2205c70d081503361d688be806300c4066437f8726500a1b6c37f000a19d41b682449033018440c4a05872e28127bdc073278d3d861d38f7b1ec20be27cac51f2119094e12990bb2182094485e425384a63e54893417f872e05faa2cc5a70b52312aa2bc5a70b521694651545589da0bd2a29c5a70b522ca2a28c3b7105d512e03892809f0703247c14ef58b6a14ba2b3c5671de94236039842ea09f19342fb4673838e19ca80ad0151e23512c82780e72119125624a8f108ce70de415d8672a89f0cbc296513b8afe15f46855137a26e10d489d539d8e164e72786cf0d082d4e760e98622a0e3457483a939d20f541b6838906b086641b2a26c5dd085d512e07180e5208d4fd62b7856109f94b7e96f84b2a7e3006400580bca79303e4092537f83824f228cbc5a10f0d3be61d38ef8a1b7132486d51698b06465a8aed37f22ba) (ReplayFast.packedGroup 6 0x34c2077d00707020ddc3b6827d25d23eb2045c5750ac603ba02bc085086215d42b1808b2356015c077d1290b2e125a02bc085086218549938003011646ac80c874d0ad615c42e585490a6e14143a9875921020e041bb81d7008a4acc0ee82150cc61e5431d906304fa015c7578fcb0c6e402202bc0ef1d823a9c365805681df018407741d7810a4c9c0018431011646ac80c85cb06de0ddc3ac83eb0c2a1d4c1be82f503b60b5c0db40ef886a075c76f80e71f51022e993800301de40640458085008a49b41be81e127723dd430a81dd06de172c0f7823526ea06da0f7d327000603bc80c85cb01160214022926d06fa07849dc8f750aea0dbc1bb8563092e47dc1f581b683af10d47f98fa90d9620b2077c08b010a07849dc865d08ae18f43af408b810a4c9c00185630ae2022c98993332031022e1b7856306fa15c4386903709f902160459327000610c41b7837d174a3ffc5ef931323f246ac12d909f010a13b4277935f05e9022e0019327015210c48fc808b01de172c75b40ef886e172c7fd40a9a17e3abc2198eaa8117000c993843106de0df40548eaf08663adc0458eaa8153000c218836f06fa10e421b8fe31ff6022e5ef93132356021412d84ed09de06dc1f482f4810b07a45ef40038862000c949808480af0944664400380ae1f6c218808b1fd646ac05492d32042000c301902909da403a054c7db26fa2f7a001c08b0fb6403c04587db00ae3fac310843111ce3bac012865d0c8a4094a0d90210cca2f7c0e0904f1f2e06ec2b583f70ac61dc42ba8383249640b48d584d123f211bc31293130586085427690290dae1bd403d88d511b21ecc3ea80030151022e02b8431011602b63ed83f7083e1dc42ba83830ad6158c0e080ad17be1884989865d23f246ac10a904f24960b0c312864508de134407781d7202e40f477684ed20721b5c37a88d7116e4a7a0ebc65d0c4a4c748fc846f17be085445b88b51186216465681d70cca1b0434141d7a836458a077d1551f3e199436086ff1ab902b67f380ad1fea075c7c592f916560bf425085050a3a3fcc7fb862701de1b5c44d41d78c5a12847f980ef116a21646568f0a81df19546ae86c901c33fbc8948fa8815b0fdc20f87710ede070430f8757209e17dc96b8fc71f16128431292630d8e3fca045c05707ee107c21887710aea0e0c1b7856b06ee158c1be81c10bf217ec827924b22aa022c7f388f725ae3fbc3ab912906663f1c1f58fa9060e0f7466f408ba62646ac38687b4810b015c3ed84311d763aac98991ab010a17f43868ec2810b015c755865d0c8a3b0431084310c4a2f7c3ed8ebb07020dbca0d88e7010a091446191432839021632e86451d8247e42378bdf042a18843ed8ebb07020dbca0d88e7048a3af48a192e680af07043b7877107ee015c2fb86450c4a413c07084390bfe10c49498ea31d82128c74d825900b2021475386c9252a4c3a042d14322523af433288ce80af038421c8431009b187c30d85ff07da0ddc1be84a300ae0134039807500d23a7c7518eb71d7a3b0c74d862d09423b043328259010a3b143a88331221902160dd86d7061a176c41081ee80af1774251861f0c3617fc1f683fd0aea0dbc2b18571085e1284042803b008a01040eb8eb71d7a3b0c74d8ec11d3a14040c78e97092e3e5428e86270cca135423c808b1d3e3b1460f8ddf1556015c36b941f0bb502162ee842f0942128c30f861b0bfe0ff41fb85750ac607040428eb71d7a3b0c74d8ec11f2a147436086270cca3a7c76280570dae02b424b80ee815b1774251842f1f2a0ddc2b581a307ee07042e584bd217a0df42b88183015a4d8a077ce9b07da0e042ba8e97012600bc23c808b00422ad4077889881c31f6c0708ebb08624a4a3edc1c10c2a4c2a070c3fd0862403c95380e10fb63d8c3a8902d25f23e5c186838106ee12842519025050a4a8c78b47db8ea20e041bb837d06763ae44df918b23b903863a8902d0eae40a436b860907da0ff403991f10a3e473c98b862509463e5c8128f170376014c12c920505fa07bc40d881d115e1f6c332902124a23bac0709286a40b158c2b892050a024f32953c07908620e041bb837d1fa6446499f807323e2147c81693170c9a3dec25190251f2e0a1478b83072547096465f510d8ede1db4324910c92b34be44ac8b2aa4f74acc79e4f2189463c8288cd1191fa53c2e2518f0aa09f1dc43b783f7209d08f63b8876b0d361a6411e846f1d2e4996017813a8cb746ac277945480df1dc43b592a724ca196c037902ea4cb1dc43b5806f1f7140c602a92a29f83011493d4f31886607320f4c04907020dbc0f447b58bf617f4818941b2011031e316805303d606ec7d4802b0bfe47047e086590bfe00ac1f688b7117a474419c813b258e073403e846f09a23cc402282e7025203bc3da80c701323c1c94b8ed8a38317fc3b7876b05d2187c38a84d1080e470446d4eed8cba193ca0d902e903f3e5c0298fb5204a4a8440f83390cce3bac4368621268a49947ff41e983d23bb4122416d9d763fac0158f971f6a3ffc5d28639271e129c78b816d01ca207c19c8f28a71f3e5c7da937320494df6310937d268a3baa9bec38106de0254a0d8244a67f10c49838ba4a63f014c07093b6a6171dc43b783f7263d4b5e3b88575070615ac2b18ff71fc6485e1fb924a9033))) (q (q (ReplayFast.packedGroup 6 0x1dc42ba83830ad6158c3b681c103de3ef47dc92510c363b64827924b005e3e147e1878b1a1211243ad91c10ec507be45a8859038207bc817861b209e3e7c98784a31e3d07be45b91d10bfe000c3648d0508921134809861b01e208f4237802b080907b61c083772661015e3ab805683af1dc43b586a082db1dd456740f18ee21dac91940ef93a617da070c7751a0d016e017916e80af0ba495a87148067000c02d80ef0066015c0708fe71f9e407c2fe862b268222dc45a91d110b24924798826d1e823adc0788f93065e4a947af40f180c24bb40f684031ebe0bf428280f081c300cc02b85fd0c56000c32c88b52492038402a88ea81c303842a3845b00ae00cc37380ef06de0ddc3b5876d016a0fac8949421283234ba05ace8f01690386001876b0eda038202bc03301de016c02b80030ed61db47f5900f205a075c097852101c2403c3b5876d0a8a151c0b6912920421dd468e8d251a6634ac26985ab1d4a07668e685c283af403c9bd91191d7500ce02d80570066403c8148749205900ce02d80330bfe23dc7f387491fed00ce07781d9116e22d48e88859249200cc0f78fdb1fea09b476184571ed2227c0eb426d8c563a620f7c0ef00b64ee4001876b0eda1d247ef8f4902ba3b1422d80e19a0e0384684403380060dbc1bb8fe71f9e406c30f93b91e8200cc20281dd1f620fac36983dd19ed07762ba856b0ac615c489481dc83b318ac001865883af075c7d040ef80b607bc3ab80ef0ea240fa077c1ef0eae016c02b800304da40b47fb862b11ee4dec76281d90ca622dc8e88f31258e3d242688fc101dd076636686d3011e44a47e140ef80ae40b43158f6b26f63b1407781571e9103be9bd8ec50eae23dc001845905ce076430d8215011e1b340478ff70eea194c45b88c323a2173c963934701dd09b63a881ef80b6015c20f900f203e18ac3a5901b0ae2158c27c8fe7201e17fc00181ef1e8207348e888b70ca61b34369901322523ec20f7d00f00061dac22c861b20261b343ba8e5f08be00ec1738ee10251078e001865283bb404c77481dc82db3ed47e9836f06ee1dac3b683eb07ba02d605a8cfa81c31e742e58d02816b33d4045c79d19f1017e199924680b702d402b876b0eda016c7f5900f204a017c810808b1f6a09b47cb80e102da078c3ab90290eea3a4c2a385411d1a3a1c3d2871f1c8a0d3470c41e39f2e1c5c1bb837d1fa60ccc1838ce682db116c75d802b0c0a000c0b686790eea1014814885d0eae21649658fd282db1dac3b68d330f42151c1a340e1a042000c3b5876d01c205b473187a10b96396a0b6c0030aea158c3b6879b0cf619e46ad8e4f046a125a070c0030ed61db47308e5f0f3a172c72c408b80ae3fac02f902100061dc43b7876b0da2022c7cb812d1e2e03845528e5f24b61dd430f902881c31dac3b6845b09723aec0728bb9176e1e745d9408b8da20a1c02b841f0006078c682845b02d9017e00187710ed6494430d91290d321a6c7758fb508de0854017808b080a218402f87d51f2e35140968f168117000c304902927721d5c7a28fd30ba63d8c22b81ee80bf01848948fb524a23bac001885d10ca49243e8805f0cce3d8c22b8eba80b702d431a80030ee21dac02d90171fe617fc070902f24a2186c89486991de23ef4237802f0da6022a070c5ff0c6a000c3668653116a492402f8f6708ae3a64760405b8c6a000c253805b10d221b48e888bd0bb6038436986530bf617e2070c4a700b621b445e86350006038446d84ee8bb7000c3b8876b24a2186c89486990bb611bc3698ed924ca3ea202dc00300be23ac02a805b1e263a6c22b8efc8bf33c6c7f7805b26ad176e00187710ed61db430d8699096e12d47308e5f0f3a3962277c0030ee21dac07084ef1f523c1c02d88eb10d221b48e888bd0ca61b347dc92510c361a6476c846f24c913be001912904da3c0c7cd805b0d9a4aba136c7710eda09b491040e18bfe17ec07044578076116c92140b5816a1b1c22b4459808a4f3a22bc76d0f1634c20ebc03b08b64a6205ac057201e000c3b6878b016a40a40eb902124a244a47758fb50d96398422d8ebb01ce2ee205ac78b00061db49dc87571e8a3f4c05a912920421b0c730845b03df057475d40b59fa60dbc1bb876d1f6a0fac36583dd1c8d022e9ac840480af015c22c808b0c2a1dc43b781c10cbe17dc007926d1f6202d41a7836f06ee0fac05ac91113ca0a6c4e5408b811644a402b84590c2a1dc43b781c10cbe17dc4f280b50ed61db45608b010cf2404a0eec479114103be7fb808f08f23bda05ac76b09721e6c3d08aea80af000c3b5876d00ae03bc894808b0f2a34246838d0519fa1aa433c80b51f3503be30a915900060e041bb876d0f2a09f4042cd091a0a1aa466140578c2a456402b8fbd00060e041bb879504fa2cd466182931a09015e30a9159011612f42e59016800710c40019327010a185402b91f920321d34840915901de3b040ed8ebd03ae1d4c76141db8ee21dac34c41d78f16075a077d3270862015c8fc80ef010a000c80c861522b21d3484087710ed610d47f9878b03b63fd434c8fef03af1b0c0eb41dba64e10c402b91f9010a000c3a9901883af1dac3b687751d2503be21880850c2a14f4993843100ae47e400180850c2a40643a6908122b2401c3c5876d20c603bc89490030d86) (ReplayFast.packedGroup 6 0x12431091fe800701347e780010046110c229845506de4c4c1be82f50236013432e8057000617440158eb70c96056c80d8ffb1f263b9c7af85fd103100ae026900e8007000432e80570c96190c011845308aa000c015881f1d7500ae000802308aa197402b864b0c86110c3128621000600ac03788b510b2016c7c7900720023eb202dc0010cba18940019030805700ac75740578002008c2299313009a4842011c04d0eca00041b78bdf28260e0431088e7048a013432e80031f9e0df41bb863d0c820ccc3b6802319c202141a182a719d90136000931306de0df402684510cb501360008bdf009a07a2029cd052806341a026c00126260e0c1bb8bdf05b64d7a019cd310f3a34ba015cea71d464dcc76040238c76405a000c0330046000401581ef1ffd00ae30a87db1d5e11748ac8063200d000601180010066000c3b8876f0ac61dac2b881c100563f8c7ff83ed0c0a185402681e100ae3cf42809009039a135442e805302da17da029c6250c7618f4320900720163e3c33286d703761eca026c033009a197c019804d0c2a00043b8876f0ed607042fb89eb13ca19e425a89d6809b185400187710ede07040778fcb06ee0df431e86412016017c7c7402b80461f6c00080030ed600ac02b9029201e1124070402b8fb6403c3ed800306ee1db41be84492232342428f93071a023dec816871f19c1008e019802300563f8c2508ff28057008c0158033009a3abc9bd8ffa809b032c88f402b8056013403c86510006014c22f8d0480a7000c3b5876d1a0a34c4697879d0a8e34a2026c6cd000100ae01180010006013402b84a120721b3401583ed0bf61dac3b6805b1f3e06ec31680531d7e22dc45a901723a22164224875102764c446838d09207a19dc38d405ba5f20bf4191903d0c521b5c32988b5202e238422487250a0a2caa026c023000217ec02d84a108921944001837706fa3f5c02691f112b20cc47b38f9f19c20c2488b405b8046128480b404d8c9a19247cf88f12079008e00085fb000619943138023014a029c03e804d1f523a9c7d283ed00b6056c7a88fb10eda112428f8d09139a4c1c68088af0e323f0a026c02300fa029c052862700021b04001804d00b6474405680c708923412063c0010bf600cc00181c11f9e195c45a8859018e3fd430f904f25ae4b2c7c540c7800600ac09d901b0c3e0772056c02300fa02b437386510ec902b60008023014e1b0431380a5009a016c8e886650bf6000c3b58449015a341c4e689d10dd21dda02dc6270d8217ec0019360809b00042fd800326c23aac00085fb0006474402d8e97009a3ba203ec0a7014a189c00086c10cca17ec00180e5116e22d48e888591192031c02b80f100fa3aac761805b039a3a5c0738e9c81e34bac75c407d80ae474400085fb000601f46568f8b1f42016c0e68ed31e5a039e11a88c080fb000402b862700063c8403e81bb00a64c4417e80e680af1dbc3b5861f2772015a073c6270cca1dbc3b5876d01ce19243a28775084e341a073c6e70bf6194407386d7115e2744224875a81cf128c79140c780063a9c0f680c71f09039600085fb03c5029e052862700021b042fd803300063f8c7d68eaf014e4d64001805b1dc608d4370928920120b9c0e68f3c814f00ac31386c10bf6000c1b7837d265622dc8e8805b02763b8c2378235017e217c94440a58066032c031845b1ff5018e01d86a50aea15ac99084b28047008c0658023050e189c00086c10bf6000c1c0837700c63aac32b88b510b202949988f8a814b09440f5404d9d6e1124026406380064c3445a88c90046189c00086c10cca018c356824b04a23ae4751406380060004360930d00462cfc07288b51192189c332806280fb128c7814063850e0e041bb86ad094647741288eb91e05008e00086a50bf600cc0018fe306023b8c98688b7116a47440118eaf0eee134403184d100061b8480481cd1e7a0b9c9a4406380063f2c0ad8f5900c640240e6927a80c74ee48e34023806600042fd800300461c047fd402380c6019c5da40018066029c7f1900324a23b8c01781d71ffe44a47d68023200e1b240008eaf2066085401d8003261a22e44188fed11a63c3a011c0011d5e40cc10a92511dc600bc0eb8fff22523eb400180f108de04ec43091d10faa22dc6a28f0f025a3d3c67f4001a4a23b8c01781d71ffe44a47d6861b00061dbc0738001261a401c078802308de3e3c09d87271e51008e7e484b513a500062ff92511dc600bc00188b7117a47443e983390046101c03e821509a2000402880a51eb205dc08786b91e79075e8948fad24a23b8c30d80030ee21dac0ed846f0d3608540eb8eaf03fe3e3c25a879483ff039c0298f290f961f243e988591a8a4a8478784a7200d075e7d6800307020ddc01d845d1d8e45647c7900704fa09440ff40a780061dc43b781c107ee1f6c0538feb2042494430d91291dd6413c2fb8fb5005e3e5c3128645204a09440eb81ef81963aea0ebc0e700a64eea053c4a100060ddc1be80a7225240bc809844903ae023c3a8851d054a44320ebc76d2445032e2269292814f029c065402380064efc0eb80230519032e001838106ee07047f78ff31f52186c8278f8b04fa094447a8cc300a6113475540a7800607040f780cb11fe186c82780a68197000c7de8627019507be3ed83f70006)) (q (ReplayFast.packedGroup 6 0x43440e190d5038a034c0e38f37070a06c41d8839302d20acc133821d0dce1e042bd85931d221fd48ce88fd1076211c38e8257105b0f2c1ea81a11436095485742578762070c86a8015003a05344cd89ad21920f242d3830d04ae263210ec393021a0acc16a8227106629fc8ce83cb0e3a26920f5c015003a2a3c1e5814d03d626d20d8c3b10726043415981c503821e7c3d287a303621fd4419884f1d2205e4a2083df0af602543738287043a1e0411f8a1083631e7c1ed83b1072604340b482b3233a211c38e882d0ff21fdc41b885128820f7c373824d10621e042c981b107aa28ba418c9b507aa28d2416d3eb15e6099c56348218e62437a40fc341068628f2164c34104c22712069c00d002a00740b8816f04c2048c069814d103e0b244c9813313f23d6a164c01d002a05c4069814d038607041648f871ee23d4c799830d059e3f747ec87491f990b260e181c110420b247a583051ed9208679583051e49207e00e801502e2034c0a6800d02de0984091899712c628ec0868f25026a3cfc85e8a6881a70dd40b881c3002a00740e380d284c3003400e81c703820984179481d838e07049d68a3a903705bc3b583af23690cc63cf89ec81a70cc40698332903329541a28a8e90270d1453d480f937a02744a84801856649523edc33f09ed1f5619f94448fa7028404f8be88fa323745a78b550cf22d5a140c2810023004400380ba8f97499c8c847c98ece161c3f344658b1a043c04b83ff0ff61fe443f888708fe155c26c4211842211923dac76b02711ece2c293788f0b150494546438c861e0a3bbd03b0016490a3bac4a10a651d662d48f828ea302749a993fe8d6b4fcc35a882e8e9b109c77a473d8e621be435687008e4f082c05580d727891c962d988448e3713f4a0684f88e0316dc3c846ff80f6416237dc5a1273e2df432d8d2c8dd3164c2d88e0d0e0a46840bd9203008e505a370d383032d1b661ff90e08d7316cc2c987830c8647a2102c589022a081235bc13511951ad644388048d5b1adc35885d08d431a843cd87a319f11a8669987a919f51a6e67b8d310f3e34ba341c04f127919de2dd92368ce71e042ae85650f0646d41ad4667a18e197632e866599ee1e9c67c465d8f5a1eac697465b875a042406691d30d1a1742321c64323a619a409346598e6623a232bc6690c8a174232ac6db09e61c52124c5b10491194e2d48f390b85010e0218495083a18743c3400f801e246231bc00f1ec118d60078f2e8c5b003c33941cb801e072a315c00f0df518a600793c08c4f003c9b54621801e1ad2271c00f09c513c600784f08c3f003c570460d801e47ea302c00f1ee5180e0078f548bff003c39e435b801e0d6a2fdc00f1db917e60078ed08bef003c50f45eb801e50022f1c00f23b5176e007926a8ba7003c3c24127801e049a2e8c00f0bed008600780208a6b16dc29a45cf8696483a2b5c8bb066a07da2a2c7710ed6183c34c417b898a14e427c4097821e05ea031c63d012e198a02ac06300a906e6005928c818f1b6473640358372183401a8898802f221c43e400f801e278400b80c68a5f16cc3c845218b7e48d2269c3c709a514761a4920e89df0f2415391ba83df04340f744d5872e4912269c3492795115e1e2882e88a301ec076444d82d61da41e2938a801f172c00744498252063a219cf1528a1078e1ce81e2880f027c0de440382660fe6064828b2165076e2d485c2818f031c4f840a981522e92072c397141d031e3d089e4803f0a9c0724017803e005c06385bf07b2076c91a8cc70db90fde0ae90ca86030a6c07541db818e16fc2e081b703b60c021fac58305b50c061fa87a707ed0a967dd81b083330e7475440c7931216a42dd844f079a4e4c42282830e2e031c1e08199124a24ec91c813310d646742a58d34818f16ec22788450e2e475c1e68283272626242d480c7145a28648ce8135077a228c2e1854b10d506662d4876d0b8203241e08199233a228c0d782a503b60c042e140c7879a3e648eb80c687ef1eb454943f595ee1eac5464383a48a043c8984347a056229219cc3ad23a50c8e1c6831f8b86472c92243098fee4912183c3d905050c062c0857f15750b9e088881285b7170c8e5837e859720042e142a582de167c1fc428d8782449a136c137116508f60868162843f0f046874205a7d6482c26d41ff82660d0485a41efa12a424c84782cb043e1de20f6c3cd050507ae09990c883d30ebc0c741e386924da20ebc39d03ad07862ce867083bb0ea417a41db8ed605bc2d083f883af0adc1a482f4839b0adc1a481bf878e0cc20dec10f28b505b615391c4801f12e400789d282771c543b2411b8b6214ba072c3c92499003e0078431002e020407240f1886644d2077c21d214d039621885eb0bc60fdc1fa80e50cc64572073d135086a44e2072c4310bd6178c1fb83f5274a198c83d40e1815a467a065c1bd037e1ec2063ca1913223b941418a2c815b027c8a540a790fe11f2052c7f9110e136203ec31f264501be2ee85e70d39018e088810d179d015666a810f179100a602a8029101d017e874805b82ba454202bd08b20d9013627d921f09f9012633482050d3100ae2c9943a800739f43cf8e308003000498980030c42012438691fe80471cd4296400380020134001862108b2158c2b884fd009247fa001c0010006) (q (ReplayFast.packedGroup 6 0xc241818a8304ae069c4cd813502d6249c02e89e7072a1d9c00e8015029e16cc32c8a5b049e207c15983bd100620141b087b1107e1c5c187878307ae475450d80c9049a0ab4859430380ba095c0d389e7072a0c0c1c187a915ae11844d84495810238da230c345076e20bc8ce884f07be0a3c8eb8a3087071ea44a0430380ba07aa12bc05d13ce095c181897512ce0e540d683830f3e260a1c1c9071ffa1f344b18717076604dc4bd829b1c290c0e12b81ad003a0054181838306132a543cd8a8886070cc47fe87cd06061ea456b43038e2e163c74887f510761ea41818a6c84af06b400e8015147a095c0a9879f231e295a12bcffd0611087602e84950db206b410e82571ffa07aa12bc05d092a1b640d6821d0bca17d4268871504ae118452a881912fe29c456d839304d9118600e801502a6003426881290b0e118437790cf0dfe258c09b89748dff493c3ea87f914d2221c9f9446192be28ec525881f026e1f2a12bc05d092a1b640d6821d04ae1bfc37784608dff017424a86d9035a087452a881912fe25145388393249e0ecc3fb885107be0a6c579425784ae29544bf87d514e1095e12b86f78f3e0c1c52b425784ae1e7c1838a7484af1f543cf8256843b134451e8967151e08742c486ef0ff2221c9f98a830676296c40f86f385663e2219dc1c3038e0f440a4873906751b6624a800d003a134409485e50bea017438a81a70912272400a801d068a1b644da89450de62bf432c814d14e204cc79386f723ae28d237bc28f10111bce3d18af28db31bbc36c86f30f3e26e2379c1c321b2005400e8659029a265c8678137061a26a439890f68db31bbc2c38015003a0edc35a87a906622b5c32c853f0e621c040a68774892b0444244ca3d00ba2954230c7a914a10c263cf8a5683d70cc44f3405d8b96017440d83b127ee4e7c5be83af03d6164c0068015003a04a40d381ab031e025424a830908c2266c4938a89022212241498a1b079e053452d8133103e43243aa86d321991226493800d002a006c25b84b9017a020453b823b00f64152230c6e707620e24230890b136204441a2829b07be214441a94410566265c32c87a31371118637380950cea124c25c8111001a00540408461125a1b644954461868a04441c483b108c20f7c14d86ff154111861a281110762214442988350fda5104159842514be2a8454c83cf05364d94510442580f6059a184c93314fe0d141c48ac705360f7c42a87e30972114454e405d80ba0c240c8876b0be617940e281c1035a0e8c5ca84b70d3a08fc21283e301a646d202ec01d002a01744a681a912ce25ec3d1898307070f6466386dd0185095e183898280bb0074006812303d617941c984890de60c240868257126612dc496841d0386070486990d711660e0c84b90e100ba028c1ff8f3a84af118412b46f3921606a41a2892689130074006812303d60c2424484b7130e06a4379809f10251bce0f5801d001a048c0869096891312dc12b84b706120e4c3b581c5038e0704244809d013e26845008aad02e20eb49f58385047e1fdc0d483b1050e21441ef8a7a89130c2425c810d001a0054040904100f6273a230ce0d0e0a123427f4309801a006c05c87110de50b2614d83de84af17cc2f282671c1a0eb434e4255825e50a2127d0fd14b508764b393eb14fd07ae12a81eb043a0cf40e181c704ae1ce41998ff1049e264a12bc33d147606c41d1881e849f09540f5821d067a0d9c1d882c90fea467418481c30cb2140c52b812f0ded08760d58a3d103e28ec32c821c83d707ac5248255067a070c00a801d1496093c4c98257103606ac1d8814f103e1adc9b88a3a84af257c0f58a4904aa0cf44c9825705921fd48ce8ee51476196422b8a568593257c0f58a4904aa0cf43b581c5038e0b241c2924f147a0f1c184c1b114750b2612a833d01a5095e1b38387074628f41db82570612200a12bc5ad0386071c77281971f4e28ea0f5c255067a003400e93f7024607aa12ac24f1326095452581350b5a007400a814f02d6164c3b5800d0bea095c2e28705149204a41fd84c11eba432c7ad810f0af2257c23083af273e063c33a8489012a4fa45224255849e003400e825704aa1c1409442558b26003400a801b04aa292416483af273e06ac0c78a3d092a124c48e8a45017a08ec528829b09722904040807b07fe41aa164c59304aa2924127895f021e43741648711075a109600681c50382006c0d680bb07d208fa164c95f021e1dac006801b13f624740d680b9013a0f841d18ec92369095e5be802b03590956382932e849f069c48e895f001a005400d84b70972291405d8a410102027c03d9046843b295c3d18a5083d73834382854309fe10943b241b184c227144a881c501a6071c00e800d04c2048c164810d1e6e0e140e190d5072605a41598015036207ac10e814d219204cc09b830d137220844d4421d8762070c86a8f3507aa0f640d08a39215e095412787b11d5907ae0f583cb07b22a520f5c015003a0534864813313720f344cd41b1821a0074006826102460b240e280d3038e3cdc1c283b1038643540e090d11e6a0e4c0b482b30bda17d43c481b1043a07ac7c491910f3a1fd43fc919d108e20dc38e82d50dce095c4d289ad0a8646843a2875e84af070c41690d4843b0b2400e800d04c2048c0868f350382) (ReplayFast.packedGroup 6 0x3e6467441bf879a0a0c69283bd10d6061638b8cb6824707140e3876d079a0e1206fc76b255502e61eb838480bb07ac0c2402793c61ea44f3401b876e4b347724015867e2812006c3090ed6003400a80b9075a006c40d91b502e2245c10e828707320a9c388802713aa261c4a8801d813e0b4a00dc12301720c2400d8377037e0f841f183c9078e0c0c0e180df009e025496a829d077e00743d0829305a626e200ec01d002a053467389b100ba07fc52843bf879228e43d08a3086ef048c184837683130a3c169412381720eb4091830903120f340da418981720eb4091830907f105fe2b784a90a59037e00a801b0342037a05cc00d003605fc05e80b90312124c918417f8612100c221804f077e048c0bf4443861206d4201c309037e0c0c1f183f9903606ba02ec05d13610efe1d781b687330c244ee43958b523b321c1c39308410dde4ee817f82fe272219dc0c906633ecc7d74309911e003a181c1c503820e8c11f802c837f05c43b581be85a71d6406490aa858b04343e5429d838e07041d282f084af1304102424d8b5248e210bc28907bd048e0b8812283d30a24502417f8f5a1e9457c412b813a05e2091c76d07b246d2060c5a103d100b6060802d079226f44e0828b121d030601683cb078e03041b381c703820d3c17982f102561c1c09183c9079a0ec44de898713da27044f3820302d616bc3b48399026648e448790f901920a72095c01523bd048e01680c1078e0f3453a82c306ce0d3c40e8a710f3a29ac0d582608183048c01683cb130e030401683cd0792284c1e38a750796005400e814d026628e400a801b01be0fe44a440c1818200b41e4812b003a00b41e38015079605341e4801b01be05fc4de8403121d05fe01683c9002a006c1e580df078e003400e81c113fa29c451d892104060a2ca2183910192113485c8129058a42b2095c9f5078e0f2450b8a150ed205ac1e58015003a0534099812b100650a2095c3c70792285c1a082b307220ec441a87b105a60f8487c40c1805a0f241e383cd07960ec4060812314222bf452a89b514e2095c51a4123824600b41e483c7079a0ec43b3812b02d616a40bf8a57142629d451c839504060acc3d88803247105fe3ce81228257048c01683cd07961e744dc4123801e00b41e483c7079a0f2c1d88a0b15da26b45358a2f04ae293a060c6e716fa003400d802d06ce1e042ce80c10af60074a21812b07920f1c1e683cb076209340918a5714ea26e451c8abd13062b441c882b302d6080c0c080a3022a1fd4765884682470074006812b042e264c51d8a4512be028c091817e842f1da41c88217134226944cb898d129a060415982032585085e1c8876902d6085c4b88a2914ce2ab410187fc842f05ac1c887690382085c50b8a6312c6080c0c080a3022a1fd48b3908e842f05ac1c8876903820acc12b895b144a4fac08a80a30fea423c10b909284af0acc0b587691fd2200c38e424d805a0f1c1e683cb142627ec4c589fd140e25549f581239dde1fd2016c02d0246003c3b5876d13ce27b43ce89dc824700b41b78ea8805b00340e28015038e006c09183a310360e14002802d0cea48c406041ef88aa116c27f4123849a0f944de83a1073a0e1c006801b12a2279c2c780b9121e4fec40787ff11f625442c789c5001a00740e0812303dd09360e281c7049a0e12127c8f90ef109360068015003605bc05c802c843b07140e3839f26fe4a441c241c38d2e0eb49bf41bf87960e8c8da41b1883213ea0c2c309151d034e24f92de80ff1644262932f0e9614c202ec941019228c2007c9c5001e06140d585e50bea017438a801d001a048c4a889e713b2043403f86ef0a8e43b203fc00d002a01fc48789d9139e01ec622400f803a00340c281ab024606a402e824d130e007400a81a9043a053c2a181ab0362034c00741b1928a24dc483858f224e0f141de89490cb22482007c1ab035208740d88543097212dc00741b186ce0f1c12b400f802a070c0e2801b001e129412740d387d20f9c1f181bf0362034c4b191b5021a3d0212bc3b107c206c44b18a7114d2163c893424f801a0054040801b073e02e480a400f8be617b42f2800d002a17d400d80bb001e00b495a91b4837f070c0e381be849b007400a821d029e150c4c98a4b026a12e448e800d002a1254520421d8a861644262830304ae13ea0c2c05d043a093429f824f149228f42c88331030a06b2198ca3d00ba1bdc52a424f849a087402e800d003a093c1c483450662069c19d8123060e0ddc2c8932f0dce0e0c4c18afd24ae29d21c1c79f13cd0dde565879f15a10cc6127824d0a7e16c410e805d002a00741988acb0f3e2b4432c8731029a1dd43c84331835a4854127824d0a7e01740c2c303098a05bc12b84fb030606142f985e5038607140e084b70946128424c869925b6091c3b68377050a0cc451a8913055626d44a280c91e0d093e126853f0b62087402e8015151e29fc1ca8591098a093c4cd830304ae13ec0bd86e7070614c409791df0cb22a54a14880311e62a249c084b714f50e0e38b87310e722a5452d83bf280a1c72181c53f0b62005400e92030d0e092212bc5e5001a110c25b8418849f093410e8a7f098a164402e8a8f072a14fc006801d034e0cec091896714b613f4086881f05661b9c90c9190849b122402e89e70606)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2b244d985af07da16141f983f102d6212444184d910e212e455183ef10ca055c21d48d980362bea46bc3b5076e263a387c70f27611f6e00d87db11ab25f4056894291a70fb41f78e4091972b7441189b68fb714fc00d8ad910461f6a460c417082a001ca2644cf882a409c30e84ce917322e448447e1a73613623edc1a713650c06052896a814f01ec1f683ef01da10ec43a87e080371e8c05387a900361f6c57f85b3272629cc1db813323ae28dc4a3807b0192422418048bb90ea21f23edc7db07da0fcc1f88b7d273e1b9c33a88c127ee22ec56948c18fb6029c0c8846f09720f4a45dc5850d3711f443e888709ad0f4e1d788c30b664e7c5be86170ed616540b793f70c621be434d86370cb617f42bc83fb002603e4217818f1efa067a00dc7a90fb6165405384b915522a9c1d78b7d07a6230c8e9861714c2288c1488fbb0c6e290c00d8a9e904716b440d8e4328a11f6e05381912609029e25c83ed014e1f6c4118593034e25ac484829b00f61e8c4c2829d12ae19f4050927c90471ea43ed80a711751f6e46080a7129e0ebc3d189bb1186263c148939f07a626645be86170b2a12e41ed83ed04ce18c431b89c30cb626ac0a882ab026e43ea053c0ad014e1e8c4a540a78fb60f6405347db8f521f6c4db40a78b661e0c3d480ad128e164c39986711246029c48f47db911e19644ca8999014f0ecc05342e58f521e8c4118ab912da2afc2c985b3111e19645238a65067e0acc3ed8ab105060d9c133878105ca2aba3edc01b0fb60a4438b9229144d208e3d183b710462bfc4c2888f014e2962411c823119602b44a348cb8b2602b446540a78b1a0fb41f88e91119e1fec36880a6919f0e341a291af1d21232e8eb86311236196c072891490470edc4c08593111e19644b0896507120cfc484829b23ae18c41ef895d0cb621444ab8823014219f49d048c387ae18aa460c7a9136d22f638b8303826e0c0a45dc1a7130102961f683f3014922e61f683f3126a02962c4810f014a493a45bc2b71fe122d6387888d0a1d22be905924491571fdc8cf48a182d2217244fc1a90356253a44dc3af0c5502b61f683f11f5e1634056486190c220ba44cc82f156121b604f8869a7aa11fa42ec3f307e2163404f93d68f9316b40b583f307e21f2442e486582d60fcc1f8855b1016065a430c8050f82206a42fd429032e0edc54b485d911a206a423c9091f062574419c6bd27cd20c62c7858b12d920b608784d8904316b440d889510160ebc31583b1105d207e2d6881b112a202c22b481d835625da1e9c3d30c55206e1f983ef026a143a40cc6e70055137e04e867d214d137626e854b09bd204e0c1943d0251203e05990db0bc51ff604f8f8301920a4c85541dd856e07723e5c4872506483239ece911de62002387c3f107e61f9a37fc68b02451bee6098c150f36305a01fc03f119a049237bc48d204d07ae1e683a30b3a07aa37ac34f28860222356c6ad1cba1e9c73146d9808a49b235cc20b05091ab63d0879b1cb51a86350810d0222306a350cbf7021e375234dc1230d3a1a6437c92b6833f19a40cf46878d421a6a167c63d031a4e120e8c2cf1faa07422fec6170cd6048a2f6c5fd0de9003600685ec8a3b003428e41eb801a07aa108c00d0421070e00681c2889b00342264657801a195a341c00d0d59196e006865a8c87003437d4637801a1cf2315c00d0d7118a6006930a8c4f003431b4621801a27da0e5c00d0395187e006862a8c0b003490b45f9801a18a22fbc00d0c4d17ae006862089c7003427144f1801a13c22f1c00d0c3d0876006821c8ba7003430243bf801a0efa1adc00d06b50e6600683988ba300342fc43e7801a17da196c00d0bd5098600685e2838b003445541c1801a174a093c00d024d048e00685d080430034010402d865a1e02013ccd70369003e9fb8128801b003400780271391003e00781c5038200b41cf82410cea0014091864280370e2400d405d81463e0461d400f801e003402e8260801f003c02ed1d707cd003e341800d001e0172321c9e713da1e6c4f143e7855a190c007c3e907ce003a321c00d0d06279c3d389e28c1b04cc1a18f7684c3098457e87a115e509863d3879d15f1003e0d58261001d17fe26285390a610036006890e8bf70f5406f45ed8c5617b22fac4c50a7616d421580228be7166c0d945ed8b36178c99745e5a5f2513a28ec3a30c4d0cae1958325070913f615e93da894b1cb415f8334892b131c3df4493831a50aa244c3af232d1186308860f099d116e005800702a50406190831b0201115612c931f11ca1f3a226c629137d110e5eb879b17a9100e86e815720e505fe2b4817e812f162404b42498a7209221fcc39f1fa10e461e3851c82f716440bd42258b3a1c3a0f2c391044906ee0dd81e486170eec18543bf8ed63eda17fc35505fd0e661e785fa86ef409c786430986f64452181c38918b50b4e1de8dba80ef036403b429d875a3c2210ec3d30c1907fe68d87a11a3d06fe0ff81bf0322113c006857d043a1e84a2181cb1a3d08760df8191089e15f4a218d1a84230e8c1e681ea83ff06fc2bf8583179a0ebc133913a83d7190c91a41c7875e46c434b80b705ae4ee476a41c3a65a1af410885fe837f170433385810b062f5c2a581bf1a661e8469741bf837e069462441bf879a0a0c6928135037e) (ReplayFast.packedGroup 6 0x2b4a17fc2ff06250e8654093f715220d7e3d38a8a844b13242e941c38b3208420cbc5bf03d505d61f783f30b4a143c44a880b112221dc0b58823032e3b94a14835f0bfe15ec2bf858102ea26144b4896d038626020bad42902ea2a045698aaf159a070e2dd81ea82eb065c1e0942902ea217ca218afe82eb0fb41f781c302ea390410e8ab9096a2a9a10ec5bb0421070e5488a5d143a29f41d78225038505d61d0892f1246251c112821c80870ebc2d080430182011c0ba841d0c3212220eec7570f01038607080ad803602b2070c43d0f4a15f42d583ed07e60fbc2e188a3114a222c442850d09b2135c38f86e701c204440818a5d147e0f4c1a581dc87a71e7454840e18afa16ac07085c30afa0fb41f983ef1146229444588850a1a136426b871f0206044437381a512ca075c4b040e18afa16ac07083ed07e60fbc2e188a3114a222c442850d09b2135c38f810302221b9c1e9443d81c210f44c2801b12f215f42d280e1129e0fcc1f787cd0e2e1f260ec850c887b10f44f487c9003626bc3f2c7a713651f6e44587170a191f263e487a70f56069454547c980362b8c3d481a5150d10f61f683f3087a1694374c57d2576135c3738b7c887b006c5778cd7135d038600d83f307e205ac2d68135103622543e0880b032e0d7c44b857d015b013c49f401b887a006c0d580e1015a227c4bb881f130902b6070801b035202b437489ba815b02b42c481690f920fb41f983f10ed22124441882c8dd31f24070843d15be04d437447c981c210f43e485af0b5a2b7a3e4c0e1003606a421e89ab0b5626ea070c01b0356038200bc3ed07e60fc400b46e9815a16240b4801b07da0fcc1f7850f0bfe22343b3888515fe206426b43d39332075c4ca401b815a10f400d8a8507da0fcc1e9896902d2162408784d9110622248ce87ff0dd22a5c4f984d502fa2a444ff83530b260a74417899c8dd30fcc1f887690b5621221e9c0ad087a006c54281a7133a207c3e48a9710422a42056c01b07a602b44ce801b07a624a442584b714f902b621e801b07a62a142d680ad152e10ee40d8895101620bc1e091d714390f4e056843d09720fcc1f781ab01c22b7c55481a91376252c2d681350a1e10ec44840e1838206a4374889f136e24342c780e107a51c3e1f983ef0e1d1ba63928717038210f41f986e915ba04d443583c123ae28da374c43d0dd225dc49c858f01c212dc55846e98e4a1c5c2d6876702d60fcc1f783f1026a145c44688950fce202c2c78846815b1ba421e801b07e60fbc3ed8a8512d216ac0d3899d078a04d4056882e8fb71ba444f83c50fca1ba43ed88608fcb1ba421e881c8fb710f42d585af12ee06944d546e98fb610f43748ac3103e06a44d346e9a88605dc0d486e9096e20c2374c1690dd20f4c3b4843d07e60fc42d783c50fce200c25b88988dd305a43b483f307e21ba42d587e70ab6200c3ff8457136e467c48647db8ed210f400d8a850b5612dc53e87e512511ba63b4843d1356217449c40178b0a11fc00b84d8887b14fc00d843d12521ba454b84b914f201ec3a191d71516297450e82930fb62196183899c8fb70eec09980c90fb51ba621e801b125210f400d84b714fa1da425c8a7907e60fc44348969034e26740b585af11a621c442488650b0a162c0978a810dd22a42434c177109606b242ec5af0fc9212e00d84b914f20fb41f881a712d2163404f88d3117611fa3f2c58d0fc910f60d581ed10960fb41f983f1087a06a4484890d129605a42c685af0ed2212443c847d0cea2e544a3879b128510f60f6884b035210f23f2c3ed07e60fc40b4886c887b10f423787e5106221744c280e115fd2176237883107da0fcc1f8876912fa05a404f847f10f2220442487ff0b5e1cec4db47e5972a19d457d87690fca22844be47e58b5e26ca21ec869172a19d425c83ed07de0fc442e8aa9130a01ec2c6809f08fa21f444088750fca10f436980ec90bb21a45ca867508de12e41f6885d2886223c81389730112258408890e090bb1da40b4809f10ba16bca2189a708ca267a434c46f07da0fcc1f8883110e6260457f89b702d2027c3b485af10d121ce3cd898501c30fb41f880e0909712e41f983f1035206ac25b8a9b12da268c497816910e604cc53288b50e86131455f8aaf0ed216bc2c4884a916b12dc0d489a310e604cc532812f0b624dba439c4b7125e06a44d184b9153621940f68abe90cb50a421d8806906320c44c0858d157117fe1f983ef11690b962d885fe815b390c28740a78dd21c1438d401b815a029c172801b07a712dc4d142e5803612e425b82e50f461ea455f83d31571029e0568865096e006c25c8a9b0536029c0d385c912da027450187a30f522afc14e8ab890cb006c25b892e9097212c21dc87711a502b600d84b7156d006e25c801b015a16cc551843b12864e4c0d391d714de26cc51988d7026601ec064828f0fb74224075443b803623521bbc41902f50c069169395237102b600d8afb06021da41bb80ad00360fcc1f889b302d616bc13393f71c1a0eb44be8675141a163405193d686ef006c57d879f15e90c0600d81a711a902b621d87db08de12e41f683f307e2069c43288b90b0a0c04056807b11a621cc43d888508fe135c26c80a10dce04444ab896106ee021c83a4865834e25cc0568934887723641dc87690036)) (q (ReplayFast.packedGroup 6 0xa3c74486590c1a339a286c1a70f5230c2169c5ff05a633ca26fc07b10b50b4e20e84b705a62f4420e86e909be475c38f44df9a462cec8eb919f0ff621fc3fa919d013e163c3cd87571946154c91c8e11069a0fe434f80bf1ade172c26f42d396762f4420e86e905a61c7c04f850d0a2e1e6c3878db485a734342d992370a9a1a0c59d919f0ff621fc3f187f51076467404f858f05a5114662c8ca101ca3142169c7250e2e16cc9c98b3b08a2310c2a385530eae37b41698e0e8eaf19e424145479f0648e46c344518e4a06341e68b3b03320d3c38582870eca11442a38d008e3f39bc3cd8e708e1f191c3cd8803115639ba2c3c5870dde3622374c1a90839119604f84648d370ef4099866b821e44ca31bc7fb0fc611422ffc41d035633ca28bce891b7239c4149858b0cf213c2286cca30f363282278c0c901d21f743ef919d10f646247c144d7876a36e223fc09507fa11fa12fcfc504bd12263d387ab1c7110f671e87a11c710616153818488770aa40cc441388263a2a20ec41d009e2cea20ecd250f4e348a209c7a71d111036099865287e71e843ce8e8687e3134ca25839087df0eb431543ed819a0e862dd81d686ff339491c421d80160fea0ebc7830e5213c20a9c3d523b103ee142832501f601c40a94185869e4e9a0bac6310cb503862ed93c4815b074c206401b8c3a105200bc017003627ba052c70d03ad006e00d80ad0f3a135a00dc0a5002e03843fc87ff110e006ca21817515a5006e00d80ad0b0605a41f983f10ed2169c2ad40e1814a510c00b80ad01c22b4c3d08ac881c3005c00d80ad0b060fb41f893eb01c229643dc86710cea167455f847d10fa221c0bac01b015a043c1d040e1803602b42d381690ed205d2052c017014a02b40708a9682eb043c0ba4017814a02b400d821d0f4e005c28281ed050614d4398843d06e20f5c50e8631039629f407289ff019a196c08ac6371c261a0a00bc0ad043a1e9c052801b06fe0f340c2843d28862b0c08a86710f720d3c3838f650aba16741f3861b1562033417b8a090206028c00b4185814a087405687a703090d8e1e685bb0cee13c42498782830b0dfc1b1818507dd0dfe1bf8363150a10ec4ce437f86c61f3438b837f07de2a121bfc7cd0e2e0d8c1bf83ef803602b42c183f307de1f221bfc01b015a160c21e94431586043c2e1931b07410d8e056801b0b4a16a421e836313562a141ec81970cee475c2788ab1145603340728a0886c707b4432421d86c6029400d80ad0b0605a41f983ef07e22a2c0f68ad90b4a0dfc38b8137043a145c57a888d28861fdc3f38ac906b249121bfc0a5196e2a2a1b1cf9914dd029605687a50f5a02941d983b715f629bc7fe89b2814b02b43d687a50f56029208acac3149a02b400d93eb022a1fe444383a0814b0294209841d15f60dfc1b1834314e63ff44654363803602b42c1816907e60fbc1bf8add0b4a232c3e68ffd0e2e29cc286870f026e22541b1884306250dfe056801b07e60fbc3898ad914a6208c1bf89b30fea1f6c3e6441d814a2b22209cafb05060d9c57a82671591104639a872b02450296052801a88130eb413343d38cd6474a1afc6930f0d089620884130d0608942f1940b0f31087600d858f0ece05a41f983ef07e2102207cc5b9065a068a070c7a5043902f6308860f091100662dd85a10ed605bc0e58b7d273e18c432d86f90e0617f431b857907f6006400580f9017a030200dc01b015a1e7400d80ad01c20d7c3d08ad886bf006c05683d306be17fc0d2841d0d36510c4d3469b8b4e0fb41f986e8883b05bc20e87b502d6169c3b487a115923eec0ba811114a5107620e816b0b4e1da4a218fbb155e291c0888174883b05ac20e45ff803602b426bc7a115e910762d3876907e60fc42bf88491a690d7e00d80ad0f4a0d7a1d0c3ed07e615f426c435f803602b410ec7a11515076e2d0821c80370f4c070801b03b60e8420e843d06be2b540f68a8686bf0d7c3d38ad886bf07b41af443d95ba07b4548441d8036107457487ad15e910763d4801b0f562b8a1d0c0e107a6076c57f801b15de1e9c57d41db875e006c1f683f316fa099c37383a115de2b4c2be84d715f62214452841d152e06940ed89ba883b006c3d68aee8743006c1d0841d0bfe2b521d0c3af04ce10f400d87570d3615f41d08ad50e3e2a1a34dcb7d273e185c31b8b7d0dce0fcc1f683af04ce1d5c26b8885114a335c00d869b15a910765be841d273d1d5e5578ac315021c7e2db81ea8d37076c4d5443d875e0fb41f983f108de4e7c5be82670cea1b9c1d0843d083a1a6c56145ff8f5a2b6221ec46f07420fb41f983f10d362b4a20ec6170c6d0f4e20e83d312d1107600d89790f5a25f21e9c01b12f203844bb81ed130a1e844be43a180360e84562858515650e862be857f155d05d61f683f307e215f43f040e181c202b40ba8135026e0e844b9894f12ca0f4c4b4944313023ff43ce898487a70e8400d9338874303840568175074204dc1e9841d14ba10f4548879d1ffa2a5a21ed3f71501107609b841c844b08943df441d887a1eb453793f71ffa107221ec7ad159110763d587a515fd0f4e07080ad02ea0e8400d81b4874304d41e94175815a03840ba895307420f4e0d289a728861f944db43a181c202b44a9801b036a0e843d587ad0f4a2bd41d78cd704ce) (ReplayFast.packedGroup 6 0x1ac6358912b060e39d461b8e93013e3ebc3dc87fb0fee19d443f88a50e03120c2a985c28d630c1c203cfbb1d25054e895801d1cfe329c73a8c370b52101a00ed1d70e620a0c29a8371003a0456066811502e9007661a8dbd1ce63294147801c802f005c22740bd8e86475c31882830a6a339c1d886b10c8636f46f98ca5051e1d641c492cc802f1eac3d287ad0b8206dc0b883071bea39fc749876b0b4218dc0668b7d273e042434680171b7e02f41ea89bf0bd6054c3be86a782820b0200bc111068a0e2414783b5002e0f7c73088531d9e1fb4956414b8296050c05741d38b6a463439887010f060dcc1b883a50c621a0c26b81d3089a1a9c8cc47dd898a14b4039929c8fb70a6c1478cc88f93325c3d08c9a87a7043c73543bf87a60efa3ded1ab048517ee10585fa8083010493847b5961e2e5c9f58b6e8f332ec43d08bac8de705cc9c6435f875a1c0c1af4147867e1bca057c147015e00823c3c1f9162604345b94727841e091205cc76d041602e238fc245048601142ed470f9a3a1e9c68d46a78eda08e41eb82ac8d270c1c0da468f81923642342c7ab1ce518de2d087350cb5125624a93248c4b0b042f492b88bf30d2c45b45f78abe4e5a26bc6950d1e048a0a3c14700410bae3ad82eb0ec50b7e00082de889b0dcc0e982ad047d012635f8049089911262e984cd09563bd2058c55f099a1122055c19b015602c40ce8141029216e41d5816f084e50b41608fa30a8e17dc0c784d70abe158c01192408bef483401c845e8a8f197c33081228a1b10ac39a853289c7132c29844dd86860d146e14467a6264e6427c41478bb6119a055c1470282176c05544d78b720eac259856d08d6063c058832c815705041d5832d025202ac0c785610125132609193df28591256058847d80720302228c129004202ac060444d841e091a212c5671de90cee2e084bc866302ac349430b857a037a16cc57d0afe324a15ac2b505a7329c3d38ca8856b1e743d08ca484c3176c1c2423384662eec3d38bb884671e743d08bb681c300d400a826128862cec388804f0466170422680e105a63a2473c85a7037908ce2e0804f0465098601a80cd04c20052070c9df0466027c07041318026001c094404f802a2cec0d5804f026200d40ed801484c30f341d041d782ba03b2098c2d31a4504662d084e281d739e43d08e7a81c339bc3d08e7081330464070826080a30d140868684802b005425b84d6802b33cc26b8035167600540288e6f23ae3a241dc888f097237b472a80991862163423288cf1cf210242644099911e37b45be93f70dce39e41ff8111068a1374811842480a32cec01a84d719e6005404c8b3b006a475c25c829b01d639c41dc805081d70a6c3d18c331cae027c31b8fae81330ebc461829b111e4fdc0d3850d09721e8c6f78e7b1cae005e1c4834502220f7c3f88424802b33cc26b80351676075c00a8e6f1b6a005c618858d076a223c4678dec802f0ed44478019034e37b47448ca10712191c8ce884f068a0f7a00ac015006a135c59d8cf303ae369c1da801700a3223c6f08c21071a233c08683450b120f7c73288510e0a1fdc95b85f902f1005e00a8cf3006a00643d18e70802b33cc3d18b3b19e6075c00b8051002a30cc6dc833b194500566798547006a135c4478b3b03ae005c2c9865902ea0aac05f85f91dae02640758bed1afa34ec00a8d8681d717dc064833117fa2f941858c08813311445df4051806a135c4478b3b03ae33cc0288495186637bc2c688ce80a300d426b8b3b0b26030c1ec829d0cb20aac05f84b90dba172c253845b2486405200bccf30f4600d426b8cf31676075c2c983af0f021b9c8e98675111e099c00c84951b7237bc73d83890b0a069c65180c909e202540508099018235bc081865b0c4a0d141ef884f10a221548ce8827106a21ec3f18f8303261a9ca2082d901d6154c0288131056a005c23e4019875e099c00c435b819a0d6a349c0b1004117de1c6838917f9138e37483d7075e05bc3b58fbb0bee2df49cf86f90e0601bc2718603243a09e416093f1018117de1d78b7d01e617dc37c86928dd3033432d81090d27138c39790c08c4716840ba460d8e52138a226c5830afe308205ec3ad07aa05bc105858f0ed61c9c06e89bf089a0cac10080b1050a010c06085eb008a02f438186930c4517fe349868d0245135e59d804f09ae10f621e87ad0f4a3a2226bc1b5036e335c01a44c989920a5414c8e388993354414d8d6c83af075c6ca829b1b69075e14782931c7102b62dd81d70f06063434a870b01590b3e3af8765059e018a185c20301920ed419f830b138d12561dc84d6844b1db42df87bf099212541ec822485ff30c43d08c32846730c417f8c32845b08b411983848bf317e4050809f17c917e66af809d184114be3d3804e85ff1e8461742d38f42349a12fc2d303261c5c403919d0a5e20a442786a504bd0b4e1db83430266064c4038805233a20a441f884f05fd00d6692803505a61074419854c8b1f1dbc909450d87720edc651421d843a106a01ac50d096e107200bc017006906ee00b81ba8a2f005c3de420d841a17e2286c2d31676107428b850c8a9b1ea43cf8e888a8f0edc1da8c588a2f1ea41c78e6f1b6a3ebc1da828f0fee1e7c4288e8907be19641a18e0e8a1b14343d4838f194236d41e080c90f3e))) (q (q (ReplayFast.packedGroup 6 0x31a0aac5ff0efd04b6213942d025a197c32d85ff0abe1dfc3a3844c825b03343b187650e721cd420887071f4606243a0874c818f005c03bc1ed009709d4019401f8b82007c38884bc803f005c0438407079616e40b8839f003e1314226940700c6124c3b284110e1a1dc41078fa302aa31c43a087b6803f101c00b83cb003e17e4063401f802e101c00681ed0b823f84025819b010e170400f907320ce41841828ce70f4e33a2025c087079616e40d1804b00c61d7c2268611097a456429284ac80970f2c2dc81a31fc201dc0b881ed0ec61cd429585270096158c2ba84a50965012e1e585b903461d8c293852b0e6a4b743b28171073e012c385863505c610441708469033e15e476d84910b45012e96e87650ec60f2c2dc81a3028205c404480490d1204b40ea861d0472012a0a5c2a704160e7c904816c827717749ae412d873e0f2c9ad814105820982071c5e90cc502c69d78532815305cc40b40938e1206c2046c01125dd003600b800d28861c445be85a100864e7c31b86f90cb61a3404685410a8e10a422f84950a65023600680858e220cea036c5a905961d62024d2dd0275003600b81ed001a069477d81850092078c0364049809212d400b804907c600340f680b3069e069477d818502de0e7c2e08087003e023415b873909a6483c7ce814b25c204b41388eb9065647fc76080a90109023600b81a500db1c3c2be86b08093005c0f6800d030a3bec0d2804903c602c2024c017001a3bec782834f034a06140b781ed073e17041f1809306761504036804908b101b62a0800902de038c03588ef011a1ce4036818e81c73e442a0816f1d9e1d3428684110abe3e8c0c7823b094e18b2049c01703da0f8c0068efb1e0a0d3c0d28185073e0cec049823503060bc415b86b08127109c2a085b5002e00341a7918d02de0e7c2e0809308b20b8c3b28547041e067c16f82468127005c0f6800d030a06942a08efb1e0a0e7c0c7855f2516012639c86b0801b005c00680b705ae01241cf81fa8093005c1cf816f001a02dc04982d7034a09140244093827217d404940498b6a005c0f6800d05ae167c05b81a502de0e7c2e084b5009208bc2de8087003e405429d818b026212b40fb91df24fe0c7c8ac87350a6e15c43e580e304eb1e9c93040e399ce09d416780e3209a412c1869052859f4124822830d208509d602b8d04845f07b425a85b5073e0f8c1f482cf0a76062c256927f0be610447d187392765062e215851b01271dbc1c0800109ae091a024c4630b6a4f7436d93f909ae1a542fa87148043083c010846d0125003600b839f009216f42da816f001a0cec2a084270316082c1e4825d0046129c7a3418b8b6a0cec2a08427001a005c0f68049034a0e7c2de88ef240602c200fc07b0bb5003600b839f009216f42da816f0b8212f42a0800d04160f2400f825d0bca1d32006c5b50b8212f42a08427285a05bc00b81ed031613142cd85f524061294132846908d600342a384c900ca103c22f418b802e0e7c02485bd034a07b4058cf050d61012600b85c1097a109c2a082a702de07b41cf81a507c60fa40c580c7009202c4477822f04ba3bd20c5c4270a8216d4262920325161d0413a4049884e15042da816f018e0124117818b04ba3bd4011928b094a1d041328575047101262da84270a8250b40b78049031e04c443391df1f463bd428686bf0acd012621385410b6a157c2b6802300924a2a2edc6ad019d129633786be816305bc05884c50b3611340c78739276609d624984a481630024573816f048a02c40c78563089a1ce43448275070a3bd421685da889b1d7c3b1861108991ac6a2c84cb0b86228c8ce92390eb232fa2f9d27f25521c548ac875c8997312c3d08c4680db158c2fb806d04e90456208876280db483c036811485c71c2c17184a59f46104222cd18d0ebe1d8c1718fa30a8e12f2226c5b50ec614b4945842b0cc507ee10582a707f208fc0fd8458818f1ce4063424595ce002409441fb848a186c11f40c78ebe1d8c30887150bd2031c0fd84a483bf1b6ca184049809249fc0ef86be880f0fa400b431fa5521afc26b872684bb15c4371838481270084198809283a7317c3d38c5c8313132c3718fa30245055620886891f4504560a185db065502f6159810d0fad02ae2c1831e81173ebc3fb885103cd005e00b808b017a2e3c3d080ab172502f63d687a5177202ae14183710a6a1cc408a408b81162e3c3d38b9081171eb43d58bb6803b05540454017802e1c442e0801d0d26022a00ec0170e221eb43d287ab1d261d0c18393ed050638646528dbd06ea0ec4147875903a646746f9884f0712097200bc01d002e13142e0853b0812022c2db830727da1cc414185350a5a0dc41b3837306ea19148f280ab024617cc33740ab8e121d6c3078615055a090200ec7ab0f4a1eb400b84091d260c1c0558189003902ae18380bd0039005e05580170b82101c92f808a880f1704349408b8116391c3d38e488157113c00b93a3268602ac3ce87a10b4e39146e68e311c5218dc5be939f0dce19d408885c3114a21ec44287b309b6388425f878482a73b3c25e40ab8b824f7c1838e470f4e39242d0865b067602ac28640178f5a1e943d580170d62054c0c4c7ab0f4a1eb4203918d074a1eac3d691d71f760a0c29a8dbd194a1a0c0c480950899) (ReplayFast.packedGroup 6 0xadc9b692fb05e63e8c7ce82df0ba20832162c137058913ee09b873c89df04d41e28652858b0d0416244eb8e1a50da26dc291051e2eda264c34926cd12f65898c3b16a112b609b8135163d12461d2876d0e0e1ee4066868d0ce511fe0b484c1248a025c0878490831f166c0c7847f0a01083610684ea892b22fc8cf810f1a66510c68f449189b20d6474a448582224c2223ec4d3072201c40a7447388e61362020c48509de01040f985fe884f510c6f44077a88636b200bc077002e4fb421387a50f5a39d2213c42700ee33ba236c34519a5109e03b842708b31e84688442783da01dc68a433b9d2213546ef41b5884e2f8203bc017036a0f540b885c100ee0034132876b137e50cc0db814116fa4e7c1d787030e0e1be403787230c05099618380b480ef06d400b800d23ae069403b944304ca0c941678bd90afe0b8c68f42cf8afe2c641678bb084cb005c0da80772886069406e800d0b82169c3d084590f720d3c38386710ac20cec1328541284d098e2bf82630b4e1e840a641538b4e1e845d68153162909c6295851f0eb505365f391ed029a35a2131c32517d20b3c6b541bd8bea187a0dac01727da132c00b91d70b8206d42e0804b2886098c8fe81bd0f42337468f823519d506f62d4857f037a170a131c01700960e8c1e48245001a170439c834d288e098c1438d39035e163c9cf8b7d0cea01bc32185fd0cd211340508271287e03a2226ccb90f4232f2214c5c123ce1252207c7a50f5a2ee2203cb590f422d521e9cc530cfe3292191cb0b01422f7218fc31f0f4a1eb4653431f99021e8464242d9821e11f211ac5a905cd06f6451919d2472339a055c133077a06f200bc01703da02ac66280ab002e17042bf823528860b646df8db3001a2da469f82e3014219f414c8bf304e203a49cf8b7d018a01bc30b86f90bfa4b2413242d9a88615fc3d085a71b5e00345b28d3d05c6170c0508bef114a4e7c5be8fbb10f6221433a86e71afe120c0889274846b02ac0a1c1431b821e9c6df41438f3a1e846de40ab8156005c0a1840f2886069416c81bf0469050e0558017216206940a190a08157005c0f680aa85c7027c167c10f029a025c2a985510ff61fe443f8887059d0b4e33e917e859f120c21484da81570b3c00680ab1aca2ea4169801704060a2c0368c9b034a309c9fd82e30ff21fdc33a8887114a4f4c9e385c30b321b9c2a88e6b07a6136a055c31f002e0b3c169800d080e02841ca944306461704055844d08da4e7c5be867d00de1be432185fd04e219a4a1f87d8889b005c16782d3063e00341919443080e2f64055c20301ca30ec1cb82e31cfe1fe40558675021e221c2a893ef278d0c7e16782d30ed6003400b831f02de16840d2939f16fa510c7dd945300de1b9c37c879916f216d42e185fd0222229493c8578880f003465e42d3859e113400682cf002e1704119832309220b4c24a84ad080e14bc0d28c36895b080c07282e3094b19fc74944959aea14bc6b94491872a35d43d38d7288fb04cc370446d986e069465344298cea10a2226ce750f4e39da1e1cc3b01464d4a167c0170f121e743d085a7078600347398d612886399c22687c9034a0b3c611444d801a35842d3844d1c120aa4a23444da886399c38e82e71006378c3fb8fbb09aa308a1e1c017089a00342d387a105520f0c1e581a52886066422ccbd51a36054c1fa8d468787003400b844d07861e84154944719ce1034623444d8f12012a207c40f216110a637393c6884f3a446a1440fa88644aa203c1a5187100a6300843700510f8e33c867d18a90db637c812286572c5461d8b54864b1f4c58c80a316b10c8e14582931ae50c7e58c8b5901ca2ee2186c7ad0d090bb62c5875680ff16c403f40bd872602f216fc2ed05bd08960b8822481ef0c9407b40e1801a0382069c5b501a50c1630e865485e30cfc404407f8a8601fa171c3970ea10b862c185c284bb0ed41dc8daa837b04348994017889e005c183801c82a715fc0de405780ae33b200bd3a3273e2df430b83af0b42005c3b585b902e2170434e867108d219a433682650af2066c0d0825d0e72054a165c2cb1ba10b6e61b83231cfd0b3e1cb80aa837b028c0de42cb8f42373213ac10f1b9109c62bf87df0fc621ec4548700804f009c0db42619ae619e46ba4037806e11f20aac00502aa0db2006c01703da0034122cb3f0f422d0a120c7eb0fda221445393770b8508e63b893e0846b49dca2190a0845f1cfc73641fba3f2218c12041f78cd218ec35f4041854e082c1cf80408363001446381558cea3de20a6c5830379050e2bf81bf187d04b66978bd5233e3442034c4c5025a01a4040412d807a00e427d406980ca01a490140c78662060c0a184fc810b4a3c008814c803f123c121400d802e0e7c2e0800d003e082c15385bd270e06ba020c16d0082090200fc01f0a820214063401f802e007c1cf81b1001a17040d780c7002e0e7c0aa801f0b7a00341a78711288644ac0f685c1079612f4945812d097e1d6c37381f70f42169c66c82db17a907de66e8d1f040a2f620aac72b02a9075696090ba836317040069374834717043568e5f0f3a39820c5c38504ba1a24298414d919a05320aac7350e9605520c4c735031a198a096c6610cbe4a2c2b98188803f007c006934e803f005c1cf81710b720f2c203801f025a)) (q (ReplayFast.packedGroup 6 0x1dc66b818e816b1eac6f940278f5a009c1ed85c106161e947fe8df503c2063a013c7ab004e2edc5ba83a90e0e103c5be878f00ed009e3d583db0b8202d46f987a5004e37d205ac0b5061b1c1c3388b7d0b3a01da05ac3db02e217041318e191b7a0ecc14780b504ca1f343b685bf083a1c5c2d2830d097e13043df8e7c861b0d0c09b8511112a1f1c421881486173ff405a42ff85660eec7f4883c85f30edc21942e386d24bfa16fc047083101ce039814e85bb454c875815d20fd0b6e22d86a285ab2f4c38e42d1872e0f0a167c71709f50b361cb93d08433131438d41e587660e2c1ef885102d2043415988350fee05f40bc82d105aa153c111821903c903e623580f884f3213c2aa8c9e841314cc2fb865723a506ee1eb86e90aba4f943c186b306b505d61cd86ef27d623449c0410787361d9c15981070dd60b3437687b1061e08240dd4155852e2812066c0cd075a18c41f6817506e20554917836d0efd05562af868d0bfe1dec1ad86e482970ea431540418e5a0adc37e8ae526da4bec9e4402d80562e5430b83a30b261dac1e482a704160fe40aa80df005a06ac16e85eb00820b0400589db029508de24c85288423128c13f41d984160f3c18541c38c2a0be2092c53f0e621dd42e640eb8e7250a409782e480ef063c019801701d605340e185831f32076409283d90f9a1c5c10887ad071a382409b834300ee22cc6f187131ccd08462c18df9026e01dc6e38713092238946a78ea5284a13520ecc30d1c561e9c71441c3981a1eb4611414d9c4e1eb473740779d221fe43f6823d00ee37e2092d35101d7063c019801704c64d3c2df87cd0422070c38b857b01d630842d28ffd03b208da075c263031e4d3c2df82110af6070c29083a3079a1db401980171ffa0534096923701d61c1c3dc834f07ce186c7b782f70152049422d86dc81d71694a0480ea84c700cc131423d868208f2131cd130f4e344211ec51b1d2108de602823d183d074630581d083af04dc09a8c6e831f063c0198458836b040c052418f806634520b1c1d70fe9053601980171a1903ae19d81b48067005c2bf80330f561eb411b814d01d61f3466b87171d0e3ff42d28ce7068604dc2e188a3114a229c41d888b10f61fb442691ad0a22058c6f98e7d0aae12fc08183a7031d08f609b91ac846f1eb43d283db0b8210f405a82370b420ebc5be867104ce1b9c6fa84851cfd08de2d283db0b8202d43d687a50afe30dc10b8df50e260b6a10bc5a507e9054e1a2838907bd053601983db274503ae01983db089d03a61c583b5042d01de1a2823c8067005c060803300ee03a466b85a1075e2df421e867104ce1b9c07587a10a3d03ae6e684851c6103a6019865c80ef4e8c019c0c1034a005c060803301d61f3438b85bf038615fc096814d1ffa01dc0a985a50b86228c45288a911161fdc43d87e3046e098c752812f026e0c545ee8323018a0a640744263980e09e45f14237897a0f445854153802e00cc07580c10b7e070c1d24077838615fc03b85a50b86228c45287f7110a30ec23f8cb480ef15fc59d82e31ace03948eb8076829b005c060803301d604b43e687170b7e070c2bf8ffd029a30c46148f4d19cd05362bf81530b4a05345d6832b17061fd409b81d7911646b20a9c57f16760b8c73c412d87960fb2075c017006615fc096944302a61e840758325059e16942e18263114a1fdc61d8bd882a7510c0758bd50b4a15fc0a9814d8b860d1c0a64153880e054c5dc40eb8afe03aa096c033018215fc07085a5025a1e842e188a3114a1fdc442944303ae12545ec41d7963211fc5d8412d81c216941e5857f025a0d3c38387b9033208dc17b8103167e170c45287f7117e2f52096c5a5025a2f542bf82e307ea109a096c5a5162a0fd45ba40338182069406080170066075c0964279814204dc33e82de83af1e9c3e687170afe170420e85a50b86228c45288a91076222c3fb887b0fc63ff45a08ce9026e14445eb8557084222fc04f848306a60d5436881d7062504b62e08017083a16942bf85c3114a1fdc0968b3e806715fc00b83f30b4a170c45287f700661e8420984950465030617f934f09de076c5be86e7075e15fc00b80c118fe16942e18fbb04ce2294631852718f9030617f934f09de076c9cf8b7d0c2e19d41d7816f0eda15fc00b85a90ab21a7433686690ac604d42e18653114622941d8888b10f61e4c1c287170a22155c24180950182487413c4563875e3eec133921d1b9638bc11a8dfa8ab30bfc9a7862309df0bfc9a784ef0ab21e9c6244559988e13be2bf801709de1e9c02781350ca60f041de8f9923ae3632277c57f002e170420e81350ca60ef47cc8ce6891332043d38c82863f122471d42ff802e012c9a785a1075e2df4373804f05fe0c7c13386710a3d0c7e00b804b009e2df437394570afe170c45288851f76510c2bf8d1f2822337217fc01700964d3c0278b7d0dce0ebc2d0857f0f420bfc18f845704ce156217fc0170096013c2bf87a116fa1b9c2778fbb28860bfa2acc671100638c46e68527910a504228fce35090a374217fcc69090a3272075c0eb05fe0b8c59d451b821a499a209cc370f4e30e21f9c3f30825063e386818e8a03224c2ac851089fb04dc09a8c6a87a304dc75243a5967615fc5e882e31a2d0b7e97e8482841b0e940b883d10696) (q (ReplayFast.packedGroup 6 0x2ce02587a116f22c2407281cb16e101de02582cc80db475c02b404f851603241ca916917f1012e03b804b009e1eb43d08cfa809f01dc0258cf70f4a34c2025c04f009601dc0f5404f836601dc0d284cb037e1e840d7804b00ee063c28e81b316fa1b9c0cb857d022208d4242822100da33ac027827f069a02cca248d09025e50e20cbc04b2886065a0dfc1b300ee0694265804b00ee063c28e81af042a06cc5be86e72886065c69881bf022208d41e28ce704ca0d34a23804f05520784a2441b3809601dc0d981eb831e1c4422641b380960e8c03b818f0b3a1e043739443035e0bdc0cb93ff0fee0814452855105c106be03b8244809701dc025419780ee07fa0a6c4a30c9d038619f830880ef038403b85c1062604b62e08019036503862e0866700ef07ac7fe81a50b8201dc070812d061a0534297821717ad05360f581a51ffa01dc0708bd5047a339a03bd1d703d6065c0f587cd0e2e3ff42df81a502e207b41ed876d0b8200d42d2830d058a14bc03b8217181606bc15983bb026e0d0440082d7108205344498230858b1694185876719ce0b141dd823d026e0d044008be705fe1404420430d861a1e9c58b823d17090c3658a823d170507ae9a781db1f3207ac2e0830d0a5e07b49a7804f0b4a16ec422871718920dfc674430d83da4d3c0278f9919ce16942dd88450e2e0dfc623430b986a08f470c41eba69e2cfc3d381db168105ae0b581ea832f065c187430987124ff217bcbd50f422f62131c00d065502d605a87ad04c50b6648288e281c7038c0c740b5816a373216bd1c91d49058e0b18bfe859b336c3d38cd8847b160c11e42c59b7a0b145f7427584ea0ad60868111181d08f609b823c84ff332c3d08cc884e733743d08cd884cb15f435a42639b9e1e9c6e640e386460b2a024c04901c61c52049c56f0ac2024c9fa40f38ad203ca130c58923e508b6000822c83b305cc0ec425b82e217ea126c813011109060b88448844315f412040f38ac20efa04cc201013102ce1d1851d01e648c4345865f016503be0778f430442171a077d11b01de44fa119c67b1ced07ae15983651dc907860978652830306047bf82cc83a70c945d441af97e2065c5f541a3876a0ee45f9419984c235920a6cc290f4e30aa006c30d058600348eb804a8287128413f4139a1064184285907882430a5465c403b80763eaa08ac1150d8a1b248ba4115a2f61b3c8bb40c1a2ca142c882400d822a0c340138057001a04840608233037e01b2090c30d01820ad208bc3f720c103061e68199061a098c2e08d39035e030412d82a88183167c1e68f650a0a03041e6843a81830b5c08b83fb0eda16ec9814017800208b49ec400d801a0c3401a400d8242030402b81ed001a005c1e085a9027208cc0648429051612d426f81a28273078400b41218182009c00b81e103da0ad2074c34b04e5030602b8027018203a471c87ab061a3a1a074c017064607843b6874305060dd41d881390242050c3d58e1901d230d473e85a906860b62074c5a9068604cc45886e1233a040c42782d701d235c20a1c1e102420c8c14185350e8637fc35283b1049a201c414800d171e12ec6a980c92509048624487ab194903063d680c1087a0c7c7dd81e11822053407280cd1aa1030600b832303c21eb414183750eda04e48d387a707621d0c700840d0911015e02b80c11b021e9c6bf40c18182015c6bf87a10396360a060c12107b6015c01380c11af5048602b8d770f5a35fa02bc115004e015c3d38cc880af0c340e9814303da17046db8135035e07b46db83cd03320d3c02b83bd03d5015e329854b00ae21ac3868ef902421c5c3ae859705ed07ae7cc8d8c822b009c22740578b0215f46d840338ad60732013c11500ae009c0198d7a804f045402b8d7f004e1e846c14027822a015c5ad8d7f004e17042df81eb0a5e3602118c511097e1efa013c115004e08c46cb85c1036e335c6cc42319b361e846cb4225813e02746a1411580ae2cbc1128057004e045411880770e22170466c852f19b5089608a85bf00ae009c118822516da01dc0f58b770f4e2dd2112c057004e045411883d9050616fc2e0807704ca07ac20e8225057235242978d468573160c2d2833a844b0894600426580ae009c08a93a3046317040d28cd716da373c2978dcc844b1e9c5ff411580ae170408a82650e22063a08ac18f096a015c15c8231004e0b2c08a83a3031e16741e5822500f60aa41f5808703ba41ba15ccb790f422dd2132c23304ca1e842978df684cb37d43ce8df284630a4c1458d46844b37743d08dd882c71e84601411580ae33743ce8cda8167150408a40ad8e161a0a048c1632489015e02b81a501220d1c03b85bf07b20d3c33b8845015a1cbc1d0808700c6135c7ce8f91273a0ae4112925c81230d1c02b839d07b20d3c9684057868e009c2e081b70b7e0f643b685c119ae099418587cd0742015c118826280af335c15584bb04c606341ec80b301220894205880f1dfe4c1c02b4231874e05c405984630b3e02dc16b825b0af2045c18485d307f6178c1c285e1207612d48ff8549092e08c480a8b32812316fc23181710eda167c2bc83a707b20c241c28353062a0244061435381fa385c2f783fa864700742ce8322868f063c0f0804a867750249ff432b8f5a4ca2191c67100390c4e66b81b6861f) (ReplayFast.packedGroup 6 0x1ea46d041e1834e080c32c8ce1045207843d48b9c84531ea464742038cb2338464681e1167d07a6982865919c20ed40d38bcb00a2307425b831703ce21443fb8cfd08422e740bcc7a9167d01465e58051019a12dc0bc865919c20eec447834303d2080c14881e5119e16346aa41e99a8207a46e942038b26196467082030f020d9c15182830e2e395465c82890605080e373870503a61f542c68e4a82f307040bc80cd1a9905e632c8ce10382223c6e282b30776164c10187c5017a1b9c9a6878106d20d9c91582a30e5e388417f80e51c3501460e0805123ae363a028c88f0382164c32c8bcb035a475c14e8d7916c2014469b416d825e04cc1628ce080a304341c48295013a05e402887fb06ba36141208825045205b433a82a58e064d3213acdc50f463362120c3b307723812019c2b7078e00ca119c39d099108569f588d10b0d084e2c688850fee491408784c106b211cc3f3420f813a01420ebc05910b203520e9d1c3017906863659110833b0b4c0eb8e06828f06bc30140f981f2051c65d8d12828f19ec33c8cb281f3344465c867f1a5d03ce10a823303a5036610a80d9169a027460c405380a60dda06ac633262900fe59f803f0f521e8c5dd4039801a00e406a819d0b96109206ac1a10073003401c80f301aa174c19684cd0a7e3bd2079c0390b7203e42594039807200340618146807300342e584b9034e06a4079803906d60da40b883a901be022410789bf09760aac184420f80720dbc1d48171001a172c2e481a90b7205240cd84b301a611a4208870308c20d443b241c784ea0ad45fa40e78976039a079c00d00a616440b8811c80a705ec02391a08073030c1608381001a14fc0b8803900a615b406985b90ace008c25980f3028f06a43434127982630dc3cf8c3481e3336408682ca81b302845a64053833600e201fcb910f362e4a01dc59125b500e600680c326b603544df81a905820e0425b81710b9212e424e85cb25b614cc029820f00721cd409340398582003425b81a9137e4d6c06a80d9034e030c2e484b90b960e0424e817125b60904029820f06f20ab429985b90de6030c0b8803f204e1a6430b860f007200ec89e91410d8e071a01dd13d01e244e201cc21320e200ec01c8739028e2cfc3c386cb0da643ca0a3c2a50536051c66c42a5861e1bec1498d1108ca38c201fc31f007e3a0c10982a50c7a063431042a5854a4e548384213855246f48df8212854b0a94838905c807f00fc38f431fa5de4e22109cb890f462e7a029c2ab0976084c2ef866d082a474c04380e700a50b0600685b9058215c42ba84b30b96066c77a4313a20e453c0ad9078858300340d482c101861a1a187cbeb1b2611946c842c185820c36447800c858305c416083848617052435342c1801a164c25b81710a7e1e048e987030582065c39a850d0336034a160c00d0a7e16e4a16806f0d3a17f40cf86f303364bcc16042c787560b1a184c0871d05028604f80a1178d0bfe34886fe85ef44dc12342f18f4632a2170c15118da045a16bc7a318710b4e0eb813319290b360598ca4858b164c9e9853f069a1ce428182c525e5029e447853f0b2613140534051871a0142165ccd9022230a2164c4c5099a04a2162c7630896496215cc53f231a173439887630ebe18443414147851e36bc6de8d8b028e2fba154cb9b1b420a3c71040e781ce41ba152d0270f79003e447800e8517437497a907284ff0f14893427987660d0c16440e18266038413c82f0816b02d40ff427381da464c0bc42658a860d8a131c5cb022f045c8814233864a027461341998332098c33e823284c7129473a425f97c219ec612425587c6313c33d8c9884430f4c64b421b97ce0b4c61142058fa22e5410d82050cfa0882122c135026e31ca11ec53b023a16d4997929d0fba477a11cc293043d08d609d82a0846316b409a866a801b00346904221801a2eca10dc00d1745085e00687ae840b00345a941ff801a2cf2095c397025507ae08e932e83c30d0c09983b7051e032412f41dd8e2e063a0edc69f053d072e60a809f1c55071e72f821b1c4106fe06e81ac837b320c3cd8c80836738ec3cd8e38835f1dbc3b88122834b06945e380a11799069604e809f196505b60b6818e832f164c32d418f87ae0a8a0b6c60d27cd058e8ce8254825b1c148898e0c823b08e40de4107891e4e52071c00d1a0502de26d8b66816b003408e40b38f521e7c6534077801a2eac5c68baf03822ec2036c1dd066d015e05b81c70d2e05b2027c111021a30b2025ccab1641009e14d829716a100761dd8106801b012c00682630096013c071800d801a009c3d6801d0096058c6344027a3ae015c027804b004e04b202bc04f0cc90076027804b0b82064402b801d00da0a94195406d8096015c02782cb0b8200747dd931880af0034027804b016a0644096404f801a013c03b8711031e02cc027c05723ae07b403b806d009e012c0138c4d18ce0ae40ed8bbc82c7030c35e8026809f01dc0278711031e013c059c0cd00ed013e025827323ae013c02bc04b04e5013e03b81db00da012c02b875910061fdc027804b02c64ffc6a387a11a95013e036804b00ee015c3ac919d114616a405981cb009d02ce1708bda80db01dc0258b750f422de40cb806d00961e845bc80b3019a2d1a0cbc04b00ee2dd43d081db16f1))))) (q (q (q (ReplayFast.packedGroup 6 0xa960c181e0853b172c006428398ee1e6c63a41c3a206453c285915683670a0c0d987a303850a0e745854d1c7909d60d581fe84cb06a40ff42558b5e1a6a117d109220a082483040ff871a0a6c07f4229875a17fc76a404d8b220132060c0c122b5089667b8b3305263302110c43108090866218842280a310fc028420f88820142104c43900a1081621b8050839710d4028416b877a05aa020c34b008103ce19280f280670d24019414b8cea081206ac1cb1721029e9fb80a680b3016406a40b5829602d20f6c4b7001907961a181e483bf0d141a18ccc83871534743417f8c260b7a092c1b90d4502b600a94430069022e00a81c1006900660f68019011602b425c8050815b022c2db853f03da16541418375060e173432c80ad0e621db4218812502fe070c250823d251e0c140ef924320e107b618381ed0359070e045853f0cb202b40f6873106a21d7a056c0ad0019039e9348f56815b0ae4398853f015a0bac25c80510b9a18ec1418373060e4fb432c81ed04120ab43318ea10c26466409284a10622039a056c7310a7e0a0c1b883670b9a463405684b90c76198c38581c284130ba43ad84b90c764892056c0ad0eb5080e00a93d3006907de39584e28343022416d8591043101ee03d80508327095411041178342064c08b40f381e635920f4c225053906ee279801a8343100c08b419382b2056c82c404f809e300a0bec17d0da606820bed1010d8e43fa0b6ce91021a44c20a4d07100a104ae1ff805081c714542a88512811707b4349405182fa038c0d4805101160524095944303761ed2095c1492886038c0a4808b00a206ec5e582cb117e04ac13a87111aae4fac6a041498116014407181bb179605246ed816d233e0b8a0b6c08b16dd052602881bb179650bc0718e910b1a0522045c08b111e038a045c08b00a206ec5e58d0702da27cc3cd8e5082db022c1a780e303762f2c0288d072322040c4f98e530e4a19640f682fb18da021c131408b83762f2c028808b0206464438980e3173a22fc0a4c4b71c99022e04580e2817b0d3c132408b8b221c341a780a50a864cbc04382e080a3038c02880bd03523194071888f011502f6071808b0b2619c4071808b038201443fa919d1bba50a422b816d1bad022e07187f5233a022c05e81f68117022c01a81ed03d2038a045c0e300a21fec43f87f5233a06ec01a81ed0116338438e83bd247204cc7318b9f1bba064c2a980c91b4a12dc0c28e4f1cc20c94176408b81c614fc1a687390ec61d7c308808b0a7a0e42045c73903da038c02887f5233a3774a14812f05ca0522028c7f5233a038c028808b040600d405ecee508ae02f2101c0e303ef06a461e40bd99c21964684408b80a21fe444387f5233a038c0dd8bcb005606a4a2186e70116322c1308c888117038c0e08d0908ae3402028c05119c2038c0dd8bcb0ff220dc0f680bd0dce00ac04581e983523234648879b191d022e3fa919d0e3a3422028c0e3096e14fc1a687390ec61d7c30883c7058614f429f87390ec61d7c3088333045e0dec0288591023901460dd808b00a21c520a4c5b1069a14fc39c8531045617dc2b9814883c3276c84841bb82fa06ac071417d811633b206cc589119d022e06c808b01c607840f4408b82fa06ec62b83d90116038c1ed87a90f9a368c3988733034e18ac107801519c22f2c1c382a51b3906ee045817d07b606443d482291b45022e0fb81bb17960e340be80e301b219646c28ce107b60aa45cd808b1a2107de25b80e2837706ec06c80e3034e080a0ddc17d1b41036606c8d08830328141ae82d082fb03648eb8d0882931d7c0ef876281b31e8c682405180a22f2c44786a10112052470e8dd51912392c01581c1072616343738e5302fa074c1e287f519c2449c8ce944703ee0a9c06c4149979605240c081ad27d61fe444387f5233a0e4c2c48b950056070433a86e703a650446709447050e06ec0fb8c911b4a17c472741f78376511c143834d03822e541048c8d190e322c62b80ff0a7e1ce4354807905ba07dc3b142098c8e50a40b68d9e837707045cf8b23167605b4a144181911e1dcc66c8dc51ba631946bc81c11bba16bc3fe82c08293223c6688bcb0b12164c9f587f50ff2467444380d9256e0d7c1d68197021200b40dd86e718f2388c0e994111e3a50a46708e1f018a04bc39b81f30a7e08248db40d999da2e54015806f0e061be406c80bf0cc6048c84c866921361b1c68240519796223c0d486a1011201446e28e1d1c362e242c28383013e1fe444381811b1e052405f85cb212d05260d4888f1b8a4adc0cb825b0dce0ac40e99411044e338470f833d029251220c0c1a91712223c6e283830ff2221c3fd87e3013e161471081810fb2353406292b70dce074ca088ce1113a387a028c2d31ca22f2c6888585111e33641a281a900a239841dc88cf1ab20aa495b85d704b509d66e993eb1c95083e44793f700a23424107827485c712dc6e9420f99da4fdc0288d0917964cdc1dc82e319722cfc6ac820e85c74fdc169c0510f463422165c1ab0d410b065ce888f16dd0ad608792e524890a9609b834311650a8e2a184fe853b2c240508bf8844b089481a4295882a409c152406d85c601b2144ccdd068a33ea120c1b92485036606c848a836f4e7c9e3934d036d08a600c81ac83c300640f091d71b46) (ReplayFast.packedGroup 6 0x481c003929a816b01ec0b3409b826e0a0c1224097a4e61cea030c79b1c65010605b828f053636f2017ce2b0f4639da016c02d28862cfc055858d03fe00bc0208061078a1e6c03b8b77021a42ec89387f5167646740754077869a150c0d4870d014a0bac1f8832d0e6e124c25c866280c307fc32c94430352026a020c02f069a07fc32c802d28862cfc055858d17760e6c33c804116764ef417586e7049e2de2020c0ab167e00b4a2181ff005e19645dd867903522ca41a685430b1a05dc2d6813500820fe45b483c1051a44cc0da8b78808302fc34f80f3214d00be0ff802d288606a459f80610156163458f8b850f362e1c00c80bd16762dac14691d716b900b60308b31069a010459f81ff02ee02ac3c381a9005a511c03b402d808205dc3c3834d03fe196459f80ab0b1a06a403b877300561b9c0168b3b012e00bc5d8827f16e500be017825716f1025e6208257163900b60ff80ab167e01041a681770f0e06a403b859327a619d40158287011219642c6853f0e720b143b1812f0ca200b46208097163900b602081770f0e02ac2c6802d17622dcc0ea9428805b19440ff802b0b264f4c33a804102ee1e1c0448b3f015616340168b79012f42ec3fd87c30daa1a9405a402d82ee07fca148803100e1fdc3e1809727d61b540f486a9005a2d6a03bc1ff0cb2163404d80e1019601dc59d879b0b6214fc39c8b770ebe1d8c85d86110e2a1fd40b181f681c32ec43cd8bae80ef032c3cd802e80832cfc0ff817701560e740d4834f061a01dc32c85bd0082038c59d809b01c22ebc0178bba81c707fc1ce82b7078e0c341a7853f0e720bb407480e709a61904038921b030a051c0a581da81c30f1c1ce879b0cf20e6c14382b70b1a2ec44f987ff11f61de4373936d05e60724808822d1bfa2d6203bc30d03fe06a459f806117022e1458f89f30fea1e6c4458b870e4a006438b8b3b095a16b48d6406183fe01dc2a194430b222cfc1328061015603841ce834f0e1a0cb43af863d01c605ec22982b881c707fc2c882fd0e8a0aec36f82f309720bba070c09b03fe150c2c882fd0b1a05dc1de813301c21e6c5bc912703a61cf459d86e70e2e4cbc0d082e481c32eec16a8b7680ef2cfc132807700c202ac2c68c4117621e6c5d7871d061a200c41c8b7280ef07fc0d4807681972de40ba8bba80ef018403b830d167e2d0c3cd8b4081372ca43cd8b2680ef018403b809b02ee134404481f903fe02ac0158b3f016b12e426882950256439487086c70ea6438a04dc4d103fe026c2c993d3005619a430b86f90cae048c31d84b9052a021c2e581488137018403bc09b0156163403b81d281372c745bb825516f101de3778b4080c301840ff81a91635018600c8b3b077a0184055858d224e2cba030c019167607fc392871703821e241ed80ab035202f40308077164e0ef435b406183fe2cfc1a781a9073a006459d87250e2e2c6c1cd8767026e0b0c0b483bd0b5a3b9411891331006201c4028103021604143fb88f3019621dc41f87c10e764e0404d86e705ea0ac41b0831902ba144407184c300c218e428b886f11be08642f69301041d02ae0ff80b5164a02ac5b880e1171609d45888179175207043928ba7069e196400c82fb16fe2cec0ce83bd0b5a08c48998ba102061c3413181ef010d05e60558b71061a0d245d340e1967e02ac5b8830d054d02ae0bc8b7f056602ac5d381ff01c200ac3739443174209d41a08227162105e60558ba701c2510c5d081ff03822ea405a8b2503562c4401793eb16761fd40b182c481c32cfc5c580e10f462ea2070c0b5164a2e2c0558ba7068e07fc32c801916fe2cec07084f703ba2d8a055c0b5164a07fc1a48ba90cb200645bf8b3b0b5a02ac588817903562e2a1a4c79b167d0d1e5c58345068d02d60ff81a9171602d45d481e58f462cfa05ac1ff07b22cfc05a8b4f07de0a9a05acb3f07b207945b880b5054d05e60ff8b1102f2069c592417996220d240bc8ba6869307fc44d83d716c6038659f829101c20d1e1868b70854f1ea45d341e5854e2c4414b81ff03ca19645bf4221827e4bd2109cb3702562ce2087c1572139028e5d38b1701462d5a040c065010100be2c4810f098216ac0b48135078a115c89386b70d6a200c40287190fee22143f687c1012e13640b0850f0426182401781cb04421eec37841cd9656073219fce8516650cee0d3800c866711b46774047890e011c27a91e081031644040845b0a7201a2196c5430ec9087e03d821e8657127c84643258b9641ba191d073229a072c8a7431f8da22cfa170c2e122710c5e09b82e8862b31fc0998dfa8623439c0ab910885e30e2417c42cd871e0be41a287a919b102ce05982f1059906f60de8c84861f052495f8309a2ea45ac102907c860f16c497c85e502350c1683e915f041245d212fd07d22be072c8b5421b84362f1c33e825e860730ac08682ff9bd6043c60042ed8e72173a0e6c1cd260e0e42175c34b0e1a4ef2174c07b02c90b8e258930706290b8683781cb22690b6e1e7820b247d0b4e03d82a885a3172c08b41838306045a165d1d70d0d0b062e582a885731d94997817f02f5077e0ef8cdf0682333a140c0bf04160a02154c12b20e9050e25192f90285035604f80d5232a1e6c68842998fb60892090c12105320a6c6574121824233da153c1a703fd)) (q (ReplayFast.packedGroup 6 0x1b5c0e84059a0260a7c02c40c798061e8c5fa4059806e011e023817e806300c41fe8059053a0c1205bc0b7167d016602c807d853a41f202cc07b006207b4055812b167e01142508499053e01f402c80e1016f00b40658b190f362c5a02cc4a1167e0164706803e80fb00dc780922f031a181202ccb8d0f461ea45d88baf018e474a018c1ed00fa00c48108fef0c2618a2018c07d053e126402c81c9006200ec07a9227030a1d6a018c29f039247e425184a11656230405b81c50061016614e915e8063448c8629185225e461c8788059115a00c203ec15d00fa41da0e4c01b006e1264279407d80fa41f20e2c037093213d203ec07d03da2cac8348ebd053e47e427488c120ca416c03a84ed09c200dc25590870af2414401884a9101a075c842415d853a01ec2508b3f0d8e45ea0abc087053a0682068d083001601ec24c80d1203a407c01d922704264592068c4a300f618fc59d8b2b211a1284896910f2302430c12c8135026e0342005c00b010e420a005d171039605748b291572536184c91384af02fe002c07b9159215243bc8c08157221e4af4658912d08aa430a0aec1cb02ba45940bf90ee805f00bc68841b5836a0b820e1c1c9038607120e4c1c9038645120e4c1c30d9646120e2c6d30d8e45220e1c6c30da21b348a341c1808a15e20dec2df08324a3c08b41b58d96063a0d5c6791c59063e8b6818f22c106a60508b3e834f44f48378205227106868419179040a45c2003c0072279065e1488b2c80d302bc03a8068831f072c83f41898c7a45c40439083039645940c4912103da47e20c4c63d010e420c31d918122e2190489681cb22ca12bc85484552186407480f8189244e4a6c0bf8037093a13cc87791830062203442c87cf0496002403382ac83134604237848d011e181c0e782231022231436192e6830b011411b40b1831201dc05841838f3e33a2017c02f0f521e6c71640778c2206343af400d80ee003205ec0bd001905ee192800c810302040064179858200320b3c2a300190136026800c82c70ae40064129a696003208fc2d10019022e045800c80a7014c006403b8076003208dc2950019029e053800c8217065c006410586020032080c2e5001901fe03f800c81ef0924006402b8056003207ac5190019038e8dc800c81c32e5400640dfa56e0032063c797001902e60e0800c815f16c400640a98a72003203ec53f001901d62c8800c80e316cc006406783520032022c5c9001900de2e2800c80431654006400f8b260032003d135041241ba000c00d0b2a05bc0d3820b0756032c01b8007001e4bdc00091b9066200841e7858f03e60af40a383850ae24cec080832f053a50d2010c00d06a205442e58182800300342ca83ab001e4bdc0038037019600841a885cb001a0eac105816f00fa07cc0d392e3035e00040b7820b079e0eac2c7824709ae151430c86170209008600681a7000e003c940859507564bdc01b80cb041605bc02281df079e163c0f9829d00ce0c9c054833101c609ac010810b048d0086006819700e2048c010811f06ae1d7a038c60f0c2e1d82033c00d06fa0cd425c81af031a1dc45958149038a1d92022c00d0b9600340d38007001e4a041d580cb002a00dc105816f008a12e459540458386192c95c8fcf064d003e006800f0262032c01b81f103be0d440fa806700e201d40098007002a0eac0d3816f0172150c02b81c301c61d149d9876f23dd003e00680cb006e07c41a8806700e20eac0d391b90b96015a003c00d006e032c1d581a70b2a001c8dc82c7258a003c0f8807106a214fc02b400f801a0cc406384cd0b960c1a003c00d006e003c003807500e204c416485390235003e00680f5006e082c19880e304d614fc0228129015e003c0704045801a05bc0d383ab019600dc07a833101c609a42d881670a7e082c08f8045048e03dc8f780df0ae21dbc18385310a5a0d5c19081630ec103de006820b048e14fc2d8816724a609ac1be8625057e03dc03e81f304520d5c115876123524962071c3ab0416038c08f824c82cf192c39c92b881eb00dc00984cd01ea059c95c8739001a16c429f853082cf00342d8864b0c9a14da02bd2e3022d00de0658057006e053600c8686806f00340d3803702a2032c0a6829d02ee015c1d5816f022e1a1c05cc00d031e4ecc05c414d806e032c1a8406d8942084202bc00d019600dc0cb8057053a192431f83510ec5015e00681970bce015c9fb80430b2a042495b876b006e032c0d3806d02ee05243aa863b0c7a151c0a681510b624b3c3799335096505362998313002a04e40e580c080db00340cb92b70e921d4c35d864e806f003406583ab041616540b783cf02ce015c06f81d911864fdc0cb804300da00dc163824d029a0a1431d86450b9605220a6c00d032e4adc0ec826f0972053418e8cb10a7e10ac1918333051205e41548cf1068a33520bcc07b019e1e8c599414d8e6e0cdc3aa814c80db00340b381970e6e015c9fb8043273e07641e783ab041616540078451237208ec13e827b23d60b6c31d806b00da05220bbc0eb010d05d605981bc82cf032c0b3414988be05220b3c00d0cb21a1a082c75b0e6e04120b1c60f0c51042e36c93b90ec90416075842f029103ae25c800c81c7082c90491b281c300341d5859502de16c4164846705ed032e0d5800c816f) (q (ReplayFast.packedGroup 6 0x2304056944307d2016c0a1825302fa3322030c00500c21db47cc81ed06a2128446091f90e1a1a047c681c520090186029800500c207b446093f70d0d018614e8087006e07b424c88c1035a05c403084e509ce1a1c06f875b030a02fc983810e80c301d414e8579025a1db4343405f967e065c112403b96da2c845c98b8d0b5e0b9a012c03f005e0b4c0014005800a01841a680cb069e021c029829d03da019c01d91f900be00bc03e80890dee041c012810f07ca0fa40eb8071014101f68fc834f00fe0fa487a82a5048603e4012405f853a09c4292928f23c6013400d403b808a018414e81ed000a0d3c043805307d200ec75b807b03cd00ee14e81ed010e00bc03984a1093200ec294875b088a00940e181d700be346a002c061069a0d3c057829d0ed6003c01580e107460fa41f087030df21d2c33a8657000a10ac24c84a301a6048c379866d03150186215829d03da021c02984a3029a042c18680a7055e0d4408d8739113a01cc03e875b035a01b41e787030df20ebc18d81468007074400187a300c1014e3a78755010e075414e81ed00f607cc0378025036e034419e802f02ba01140d8805309f213fc0fa84bf02061da43c680b520ea3ac43f4847708e1014e309844711ce014c0b6809683eb00940db807b09fe040c05a907508021fbc23c8e930fc61b4407641b1805e489c15481b103a107ce14e80370f22469400c84a10f9a025c0a881388363000c33c87a31c65057614e80cb0e9e32dc1a6834f0eaa07b403781b7005e021c01281d500f6011403383e90362020c11e922705520572041c067012e04ec041415d853a02240ae86d11a3505761708ea702ba3a0a0eac75503f207541a88f9903e907560ea81f90e9e0c340f981ac83ab07e43aa81f7012e021c14e833b16fa07ec1a593a9095a075483041fb86a23e6401f41f9810e1d540fc41f7810e1d540fb81f9819607b4015806f013600920fbc0190eaa07d601f81b703da01ba0eac1ed03a907ce3e6803e83e31ea416b4091871a02420cacd19032906864578260833b41fc360907a82bb18fc1954029967e2374360916d20fe00a488e414b81ee04dc03a80f3029200dc3ad815d090e052c24d8790829703dc3ad814b0ec60cf401f81490c3a239c2728037006a01d40d080f3005e44dc012816d80f641e47588eb5208e141c285850908f611d417487f30ab5052e0a4861d11ce13949ee803700ea03cc0b683e9026e057424391f9226e12741218025202a052a0b6c14909ca00dc03a80f300ce045c0dc8137009a121c0aec6db0c3a15e4279821c826f403c75b82051ff503ce8068ff9040a3aca074c29d010e0522073cd1102da336204bc015005600d204ad1ab27ba0572048c39b1c89022e27e83148107016c83040818d520a4c0518bd9189616342784071a24a090a017c091005e00640458f9900e20a740418d110156039c3d48c0d1bf20e6c09b80eb00f6475c15a8d9101e60a4c04b81ad012a030c8c784a701020ab480a40e79c563e647058d11015630941c6801901160d0c13c88530fda03ac18b40919a260244688879b1a2902f61ce834f078e0adc39c80e905da039c29e409181063e6400c81f100ce067461f8bcd0032022c2d68cb70e2e3e641cd809103e602f468541f399c632dc38b837f19a507c60f88067193107c67cc8e0b0032022c65b87170b5a0ef41bf86b71bca02f47344083853a3444055833b019600bc7cc801902a2067404580eb23ae01ec8308083216e07c43d4868f18f507c60558e2b193201046d485ad043d03ce71287a91cd1027604e879b01e507be34c84090d3907a61a282f083cf032c07a401392de004c9da413d96f604f459041df89ea48b20eec7370ec505b62c6816c83b70c3404441b580f6075209dc06702a104ce1e3919a810b01dc9d7846f00ee04ec0ed8067073e0fe41f58373078e07ec0c782e1036a0214823823f1e22027c3ca88ef1782339c5f7813304a2417a042c03724de02142598e03022d04ee0ef93ab050e411c95884af00c6198c070818f2106077409d878b012e3a4a0efc46f013e018c84180770cc604ec16f92272536045c03380f7037104ee23793ab0552063c3c58c37185a1b0ca21813b0049077695884af004a1b0c0c741db88de02fc050904683b30a3c6df40e3895e05fc07141d5853a01e40ea800f08c2018c331915901a218fc3188b4303b201bc0db41d9853a1c14913878b031d075603c81d483af032c04d41d581562cfc5a082350cf20092054cda9013e2fc2051cbd91a2a027c5a1409d814602a4050809d184902a605180a11ac501a6054806883a7326c04f8bc483a33a0473f87a91c69073e003920105c1072601b857883670ecc0f341a596f62c345c88b8d073609b2087d097021e411a0c2c1a51731023e078808f0f52071a0c1c18319d505d60ba81b280df183c11a866301be01ba0bac13502e90576044925d073a20aa07ac02d1609026e59f802d015619e458b408f85fe0b0c088830280fb0aac25d800680e73acc80682091fc9017e03d817880b704d404d4059855e1ae4156403180e6054415e8f7a804b00c4012829d061100960188025053a097a023c02d1605009603e829d004a184c31e81af0e9e0a7c01b804700bd009603e805921d212bc8538025011e07b48fc92272236134402d875522fa) (ReplayFast.packedGroup 6 0xa5c45e8b0a804f019459f80270f462ec2013c1ed00c20c340328b73068a0e240558b3f1f3200645c08b3b0766019c5a8802702aa0be402f8b1280cf0334030405d80c2383433a8409061a07b40558b3f16122d1c02e87a316b6475c5bc406583ca134403081ed01560a7418680eb000a046c095914d06860d145bc8f9916d5018659f87a91681017e19d8c4080b70d1486e401d82d2007202cc0d50079015603a81628017002c0ab405380ea0472026c29d0925012603a935480370a7400d40138a46004a023c29d00ed00d614e92dc801f003c0844033801e0ce2016c021058d00ae14e875e80530a743b14023853a1d9200ec11300390036006801781d60012006c017288601d4006829d03da03ac1b180b700f6008c0b180870105008e14e81ed002e03ac1b19443004602dc03d8067001a00a401a805b010e4182014c70900ea0a740808069023a1d1c0de80728047005c075829d03da019c03a800d019604ec94784c502c601343868f18802f03ac006829d019600a400b8023044204fc04a806723be02c40318035240e030409c81cb0625008e00b829d005201dc00680cb004600ac09d801903da00bc05b807b22b20212015c06500ce508a011c29d0045005e006829d00ce014c00b81510047021c08b4017806e00a4015874700ce003c3b5800d053a00b431d863f0046005c2b984cd266a034a016c02905420382014c00d053a1d943b1802d01c2019c05c80530dee00c457880870052045a018c64901d100b614e800d0ec607b4043803700120a74039814912024c1c24c80b700ce01c403d85231d6e0702014d28f0a56468c0a4400d853a003439c876300ee1d7c28282fd01960f6c07580bd010e198c320863b0c7e04cc07b81890112012416e87730f16175416c8216802f14cc22580b0801b07b400b8067001a0a7406580bf00220fe401992f103c2045a00bc067001a3e6414e80cb002e0fe40168031022e061c0438029021611740ee4029853a045c03c80cb006a00bc01480b7026a16b404f8047216e03245f7879b015100c60658053005e00c405b4047986e08e45f94031813e110c0514029805e011c04f802903a500b614e803100aa425c01690a302b6411a02ac159214500c614e909c805b00b491e401780ce3e6414e80cb0062040c02980350d3e005c853809b0332086c0c9845710061fdc45f802e80a7032ca2181da8063019c006829d02ee045a00bc02f013a06a2006c1b9078e0a740f680eb0062090400b8053083200348ac8148802f00dc035814f15ce0af407e81730482014c24e80450af21dbc3b88398801b00dc14e81ed001a06e41e380eb00620904259805305ba024c2348419002e17440a480d10ebe18bc3c580eb053a07b47cc82fd01960f6c024877301c2085c33a89031192238439085d90d5e1aac0f380811a29014e1e3829d00ee1d943b1861d065205240758f7a802f1a9400681b9078e0e740f182b7272208cc0298675002e00dc2b9856502e615dc47685d108f9014e15b839d27220a7405281e301d608cc0e6841b23ee097a006c1b901960494006923a805b021c770845d09d645ca014cbc10f362f0a00fcd1123ae14144df80dd0676007c22d8e17017602ac28280eb000a1ddc71f802f0f460c3426e401f867626fc0558d1123ae0514075800500f600bc3d1830d184e379c1a2810d0515006e00287648013001414e922700361d92003c1210002017a002c087000e0014029833d001200a401681ed003d00f637d81f1024d007e0d683d526b604bc14e80450292007c8eb8309007a00bc01f807b20f6059436687eb0fee049c0488420807b3834267402d8052002414e800500a6021c0a48007069a0f241f4803d003e0a04016403d82921234247802d80b20c22014c0cb03da0024043800723ae00a40108053000a0a740798149061a0d2c1d381050296503c0f58931098e3efc2b34029800a0a7402980870292002400f8309000e000415781a702424e7c3e8401f806e067c30c81ef0ded00260028053010e001c004829d026e07b4010829d01e605248fc8037093a036c06b81df03762df400f8001058e189a00fc69f01f20c22004c1ed000a014c14e8087003e069c0a48009069e001c1e4813701e60cf401b849d094e036c0dd875b005607f48dd802d0d3e045200fc3e9001306fc003c00500a6007c0039321007a03a2003c33d00a6001400f8009053a019c0034009853a04dc079814900122b9c01b81ed093a129c20b92bf061e01d470692db09ea13cc10180c5196200a4200819d032a3292014c14923f201ec0148310803f07b4043829d000a014c00f83e9000d007e14e800500a6021c00f833d034e01541a780cb005a0a4c07a402d819e039c5ea401f80aa0d3c14e800500a6021c0a49313003e0fa406581a7005a01ec83d86d3199100b60168b06803f0524246848f07d2007c80a80ef168901660d39015063d0156043800500a60a74003401f891a007a003c2ad00be069a002c00500a60a74043806100aa001c02c8351061a0a7404382cb000f0ab4003805f8532017a02cc4a316560f3c250805900d90156030829d010e0014029834d00ce0544480805500e300d402d822e80ab0a741a780cb03da021ca2186f503ce015403d905880c301841a680050946019c0a8829d1656014c0f684a11202)))) (q (q (ReplayFast.packedGroup 5 0x18402d80c680c3016c66c404380d2022402183dd20ae023484a404380d2010c3ef87e30fee21ec42a80650902068c095815317f5010601e801f011e01741c680668037005c007833b03da003420480eb005e00f400f806900ba0e34036801b00cd008e3e683d90742063406180170046187407582e301d1008e00687cd07b20e840c68f9906a2008a00bc04107b2005c0304041801a003c020801503da0c34017833b007a007c032838d0fee21440d98183041a1b9c38681a1000501060f6830d005e0cec00680190bf200f4032838d0fee214400f81b30305007e00e879f0081003e007830d003d003e10583d5137e0374007801f0216096c35d80fa803f475c00686868037043466c400f801e26fc09791d706760034a1980eb028201a400d803d00ca01b43fc8cd90fda0d14086815e8037037c391825a801f26fc14e81ed001a00bc00f830d001e096c1858014800f001c00d406d81fe006a02cc059003501ae090801a80d301ec00d406784e6006a032cfaf0035017e71f801a806f00dc8fa405d813e006a021c0ed003500fe01b84b280770a6c00d40278356392200ec01b0536076200dc00d003a1e2401381ed007e0c345b6803b16420cec586810d01d6010c5c68e0d0e0a01bc00d404383da0a7405584d10256022400490e0807703ac006801d0f1200fc02e8b7d0dce009c9fb8b8d03da02ac2c283c5061a2db408886b5002a010c0c8829d000a00ec0958b7b21c21ce409892f5005206d40bc405d8322012a00ec027053a00345c98f9900322cec02e801d0676054409e80eb000a0cfc881405d819a017200ec00d004e2c340f680ab167e2e4433c801d171a017c10a8b6c80bf0034013801d171a2c345c8801916763e645bd805f164216b434d406184ee0e840c6870b0045017e00e8027001a3e6400c8b3b07b21f341d0818d0e16008c19e81a4803b003401391d716be2e44586801916763e6400e8b6d0e1a012c1ec87cd01d60e840c6801a809700340d6401d804e2dec1dd839b0ece07b4055858d167e017c590813d009616b40b591331006201410388f3107e00749c0405f859e1f3202ec00d004e2d2c02e8b0d004e07b40558b3f01ca475c5af405d80323e64006802703da2cfc19d808b02a2017434f81191be22df41558f010e8e05f202ecf99003207b419d8151004e003404580ab167e2d2c33e829d2215009e59f83db00c2009c20481e500ba0a5c25d91d716b101760f6805f00c2009c9fb805d0156163474887f710a207941a28267070e383433a8409036606045ac8f991691017e0f28061004e029c59d83db27ee06b402e8409167e2c645e38f990f9a) (ReplayFast.packedGroup 4 0x1d1200bc013000a011c93f80e900524c1c4df4013800a07b406187cd0e521a0c1718047009a0024074400181d6003c0f6800d000a004c014800102fe4a6c01681ac8003003c00040079c8e392401388568003021c00280130052011c14e800d0cc618c431f8687061a06b40008007002d006606f810b0e8e00c2009c04b053a07b4006802300d2021c0099307003e00647cc808b20c1004e14e81ed010e008c010400f83da003c02580eb003a008c0438012804700141d581050402013420c4013803a03ac14e80130043018c0a44013803a012c01080eb00d2001414e816f001a128498384990946015c00f876d00323e647c681c9002a017c830837100260d0c1a2813525b2318200fc0eb000a0a74006930700ae045c324810b094601a40f68025013210b40ba9060803b03ac0028029008e4ebc075808700463c0414e804b01d607b400583ab000a00a4071800d031e1e2c00f830d0066000400e82ad039d007e02583ab053a07b407580050052038c015816f001a02cc012870d00a6000400a801f059a07a46fb402381d60014014804722b1006e02281c8802f0ab4170400f83da0cec00780170046006c0758005001a0a740208d1104ba00ec3d18de7184e0364735404180d201040198675008603c43d1806d009d010e044804300ba)) (q (ReplayFast.packedGroup 3 0x3362008c1ed0026001419d804d002e0234008819b252e047a00bc069053a021c823401191ce004400b856f098e25bc074803f0e8e3efc0b3820d03c1005e14e804903c204a2001c00d00260a740f6833b0012005c00c802f00b2000c00dc12b214a00449778024802f005c14e81ed001200340098005067600ac373801b001a0a741868089038e01a40439058803700bc01e8059000604ac8b091650f16001a00bc29d03da002400680150026001419d8171002e007431d810b035e00bc02c800302564294250849b13b6006c01580c1008a00da00dc49b02e24ed400d401d802600140748029006a192498384b1267a) (q (ReplayFast.packedGroup 2 0x40b8833b01d600140098003000e0024678800b0216006421580290c7600e2005c02f00b2006a003c005053a07b402980548007004c14e81ed000a0cec006801500061024017803d00b201a42c68011005200ac32886e70e1a001c00b810d21761fec3fc88770fda01440b0841f0a16002a00bcdcf0f36) (ReplayFast.packedGroup 0 0x20034075806900d60abc043817a80030a740f6800d001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31667 : (runProg 6 (evenMask 217) (s31667,get4 s31667 0) p31667).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3217 := (m.upC 62 0 [63, 58, 46] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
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
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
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
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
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
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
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
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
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
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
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
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6171 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6641 := (m.poolC false [43, 57] [12] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h20 h44 h64 h72 h76 h80 h84 h103 h104 h120 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s31667 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3460,Z6582,(R u1 Z8 1)⟩,⟨Z1042,Z4334,Z1042,Z1042⟩,⟨Z1725,Z5125,Z1725,Z1725⟩,⟨(R u49 Z2526 49),Z5661,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3679,(R Z6866 u44 44),(R (R Z189 u72 72) u76 76)⟩,⟨Z1198,Z4527,Z1198,Z1198⟩,⟨(R Z1947 u40 40),(R Z5264 u120 120),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨Z2756,Z5852,Z2756,Z2756⟩⟩,⟨⟨Z455,Z3885,Z7339,Z455⟩,⟨Z1363,Z4732,Z1363,Z1363⟩,⟨Z2187,(R (R Z5376 u20 20) u84 84),Z2187,Z2187⟩,⟨Z2979,Z6118,Z2979,Z2979⟩⟩,⟨⟨Z696,Z4183,(R Z7828 u44 44),Z696⟩,⟨(R u93 Z1497 93),(R Z4842 u72 72),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2332 45),Z5519,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3206 u128 128),Z6390,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3506,Z6656,(R u65 Z34 65)⟩,⟨Z1111,Z4382,Z1111,Z1111⟩,⟨(R Z1787 u39 39),Z5159,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u113 Z2558 113),(R Z5713 u120 120),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z263,Z3756,(R Z6975 u44 44),Z263⟩,⟨(R Z1224 u20 20),(R Z4574 u120 120),(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨(R u104 (R u103 Z2009 103) 104),(R Z5299 u120 120),(R u104 (R u103 Z2009 103) 104),(R u104 (R u103 Z2009 103) 104)⟩,⟨Z2785,Z5974,Z2785,Z2785⟩⟩,⟨⟨Z504,(R Z4002 u72 72),(R Z7550 u44 44),Z504⟩,⟨Z1394,(R Z4773 u72 72),Z1394,Z1394⟩,⟨Z2225,(R (R Z5403 u20 20) u84 84),Z2225,Z2225⟩,⟨(R Z3021 u60 60),Z6160,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u80 Z758 80),Z4218,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1529 93),(R Z4869 u72 72),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2365 109),(R Z5547 u120 120),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u64 Z3272 64),Z6440,(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3578,Z6714,(R u65 Z67 65)⟩,⟨Z1143,Z4430,Z1143,Z1143⟩,⟨(R (R Z1844 u40 40) u44 44),(R (R Z5201 u20 20) u84 84),(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R u113 Z2605 113),Z5745,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z298,Z3810,(R Z7154 u44 44),Z298⟩,⟨Z1304,Z4620,Z1304,Z1304⟩,⟨(R u45 Z2084 45),(R (R Z5329 u20 20) u84 84),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2841,Z6016,Z2841,Z2841⟩⟩,⟨⟨Z551,(R (R Z4034 u72 72) u120 120),(R Z7669 u44 44),Z551⟩,⟨(R u12 Z1416 12),(R (R (R Z4797 u20 20) u72 72) u84 84),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u124 Z2276 124),Z5433,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3043,(R Z6208 u44 44),Z3043,Z3043⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4258 u20 20) u84 84),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1567 29),(R Z5069 u120 120),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2435,Z5586,Z2435,Z2435⟩,⟨Z3333,Z6484,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3635,(R Z6772 u44 44),(R u1 Z104 1)⟩,⟨Z1173,Z4475,Z1173,Z1173⟩,⟨Z1871,Z5235,Z1871,Z1871⟩,⟨(R u124 Z2668 124),(R Z5785 u120 120),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z354,Z3850,(R Z7250 u44 44),Z354⟩,⟨Z1342,(R Z4694 u120 120),Z1342,Z1342⟩,⟨Z2164,(R (R Z5353 u20 20) u84 84),Z2164,Z2164⟩,⟨(R u113 Z2934 113),Z6066,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),Z4139,(R Z7750 u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨(R u29 Z1477 29),(R Z4816 u72 72),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2315 109),(R Z5477 u120 120),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 Z3102 124),Z6270,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z934,(R (R Z4296 u20 20) u84 84),Z934,Z934⟩,⟨(R u80 Z1638 80),Z5093,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2508 113),Z5619,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3394,Z6534,Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3465,Z6592,(R u65 Z20 65)⟩,⟨(R u29 Z1057 29),Z4347,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1737,Z5132,Z1737,Z1737⟩,⟨(R u49 Z2530 49),(R Z5676 u120 120),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z3715,Z6876,(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1203,(R Z4538 u120 120),Z1203,Z1203⟩,⟨(R u104 Z1953 104),Z5270,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨Z2760,(R Z5859 u120 120),Z2760,Z2760⟩⟩,⟨⟨Z466,(R Z3979 u72 72),(R Z7377 u44 44),Z466⟩,⟨Z1370,(R Z4755 u72 72),Z1370,Z1370⟩,⟨Z2206,(R (R Z5381 u20 20) u84 84),Z2206,Z2206⟩,⟨(R u124 Z2986 124),Z6130,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u80 Z711 80),(R (R Z4192 u20 20) u84 84),Z7835,(R u80 Z711 80)⟩,⟨(R u29 Z1501 29),(R Z4849 u72 72),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2336 45),Z5527,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3211,Z6410,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3540,Z6664,(R u1 Z38 1)⟩,⟨Z1119,Z4394,Z1119,Z1119⟩,⟨Z1799,(R Z5174 u120 120),Z1799,Z1799⟩,⟨(R u49 Z2577 49),(R Z5721 u120 120),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z270,Z3761,(R Z7020 u44 44),Z270⟩,⟨(R (R (R Z1250 u72 72) u84 84) u120 120),Z4587,(R (R (R Z1250 u72 72) u84 84) u120 120),(R (R (R Z1250 u72 72) u84 84) u120 120)⟩,⟨(R u103 Z2015 103),Z5312,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2796,Z5990,Z2796,Z2796⟩⟩,⟨⟨(R Z509 u76 76),(R Z4007 u72 72),(R Z7590 u44 44),(R Z509 u76 76)⟩,⟨Z1402,(R Z4783 u72 72),Z1402,Z1402⟩,⟨Z2232,(R (R (R Z5408 u20 20) u84 84) u120 120),Z2232,Z2232⟩,⟨(R u124 Z3026 124),Z6178,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R u80 Z813 80),Z4230,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u93 Z1533 93),(R Z4875 u72 72),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2386 45),Z5557,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u64 Z3279 64),Z6456,(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3591,Z6729,(R u65 Z71 65)⟩,⟨Z1147,Z4442,Z1147,Z1147⟩,⟨(R u104 Z1849 104),(R (R Z5206 u20 20) u84 84),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u113 Z2615 113),Z5752,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z308,Z3818,Z7177,Z308⟩,⟨Z1321,(R Z4659 u120 120),Z1321,Z1321⟩,⟨(R u109 Z2116 109),(R (R (R Z5336 u20 20) u84 84) u120 120),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2847,Z6034,Z2847,Z2847⟩⟩,⟨⟨Z557,(R Z4046 u72 72),Z7678,Z557⟩,⟨Z1440,(R Z4801 u72 72),Z1440,Z1440⟩,⟨(R Z2290 u76 76),Z5441,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨(R u124 Z3081 124),Z6228,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨Z883,(R (R Z4270 u20 20) u84 84),Z883,Z883⟩,⟨(R u93 Z1581 93),(R (R Z5075 u20 20) u84 84),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u104 (R u80 Z2476 80) 104),Z5601,(R u104 (R u80 Z2476 80) 104),(R u104 (R u80 Z2476 80) 104)⟩,⟨Z3351,Z6498,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3644,Z6813,(R u65 Z118 65)⟩,⟨Z1179,Z4490,Z1179,Z1179⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5243 u120 120),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2708 113),Z5800,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z377 u16 16) u40 40),Z3856,(R Z7273 u44 44),(R (R Z377 u16 16) u40 40)⟩,⟨Z1348,Z4703,Z1348,Z1348⟩,⟨Z2173,(R (R Z5361 u20 20) u84 84),Z2173,Z2173⟩,⟨Z2952,Z6078,Z2952,Z2952⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4147,(R Z7776 u44 44),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1485 93),(R Z4825 u72 72),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2319 109),(R Z5490 u120 120),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6284,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R Z957 u20 20),(R (R Z4307 u20 20) u84 84),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R u80 Z1649 80),Z5101,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u113 Z2512 113),(R Z5634 u120 120),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3432,Z6546,Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3491,(R Z6634 u44 44),(R u65 Z24 65)⟩,⟨(R u93 Z1083 93),Z4362,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1755,Z5142,Z1755,Z1755⟩,⟨(R u113 Z2550 113),Z5697,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3721,Z6904,(R u65 Z232 65)⟩,⟨Z1210,Z4547,Z1210,Z1210⟩,⟨(R u104 Z1965 104),Z5276,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨Z2777,Z5868,Z2777,Z2777⟩⟩,⟨⟨(R u12 Z475 12),(R (R (R Z3988 u20 20) u72 72) u84 84),Z7384,(R u12 Z475 12)⟩,⟨Z1382,(R Z4759 u72 72),Z1382,Z1382⟩,⟨(R Z2212 u44 44),(R (R (R Z5386 u20 20) u84 84) u120 120),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2990,(R Z6142 u44 44),Z2990,Z2990⟩⟩,⟨⟨Z724,Z4200,Z724,Z724⟩,⟨(R u29 Z1505 29),(R Z4857 u72 72),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2356 109),Z5533,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3258 u128 128),(R Z6422 u44 44),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3547,Z6680,(R u1 Z43 1)⟩,⟨Z1125,(R Z4406 u120 120),Z1125,Z1125⟩,⟨Z1818,(R Z5179 u120 120),Z1818,Z1818⟩,⟨(R u49 Z2587 49),(R Z5734 u120 120),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z290,Z3773,Z7055,Z290⟩,⟨Z1254,Z4599,Z1254,Z1254⟩,⟨(R u103 Z2022 103),(R (R Z5317 u20 20) u84 84),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u103 Z2827 103),(R Z6001 u44 44),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u12 Z513 12),(R Z4016 u72 72),Z7625,(R u12 Z513 12)⟩,⟨Z1407,(R (R (R Z4787 u20 20) u72 72) u84 84),Z1407,Z1407⟩,⟨Z2238,(R (R (R Z5414 u20 20) u84 84) u120 120),Z2238,Z2238⟩,⟨(R u124 Z3031 124),Z6188,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R Z4238 u120 120),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨Z1553,(R Z4888 u72 72),Z1553,Z1553⟩,⟨(R u109 Z2409 109),Z5570,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3317,(R Z6468 u44 44),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3615,Z6743,(R u1 Z90 1)⟩,⟨Z1155,(R Z4454 u120 120),Z1155,Z1155⟩,⟨(R u104 Z1855 104),Z5216,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z2628,(R Z5770 u120 120),Z2628,Z2628⟩⟩,⟨⟨(R Z325 u39 39),Z3829,Z7204,(R Z325 u39 39)⟩,⟨Z1328,Z4670,Z1328,Z1328⟩,⟨Z2136,(R (R Z5342 u20 20) u84 84),Z2136,Z2136⟩,⟨(R u64 Z2855 64),Z6050,(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R Z561 u76 76),(R (R Z4126 u20 20) u84 84),(R Z7713 u44 44),(R Z561 u76 76)⟩,⟨(R (R Z1460 u76 76) u84 84),(R Z4806 u72 72),(R (R Z1460 u76 76) u84 84),(R (R Z1460 u76 76) u84 84)⟩,⟨(R u45 Z2302 45),Z5458,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R u124 Z3088 124),Z6248,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R Z907 u20 20),(R (R Z4275 u20 20) u84 84),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u93 Z1591 93),(R (R Z5082 u20 20) u84 84),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2492 49),Z5607,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3359,Z6510,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3652,Z6823,(R u65 Z128 65)⟩,⟨Z1186,Z4506,Z1186,Z1186⟩,⟨Z1930,Z5253,Z1930,Z1930⟩,⟨(R u113 Z2720 113),Z5806,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3868,Z7278,(R u1 Z408 1)⟩,⟨Z1354,Z4708,Z1354,Z1354⟩,⟨Z2178,(R (R Z5366 u20 20) u84 84),Z2178,Z2178⟩,⟨(R Z2968 u60 60),Z6088,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4162,(R Z7780 u44 44),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1489 93),(R Z4829 u72 72),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2323 109),(R Z5504 u120 120),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6358,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z979,(R (R Z4312 u20 20) u84 84),Z979,Z979⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5113,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2516 113),(R Z5643 u120 120),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3437,Z6554,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3498,(R Z6641 u44 44),(R u65 Z28 65)⟩,⟨Z1101,Z4376,Z1101,Z1101⟩,⟨Z1761,Z5148,Z1761,Z1761⟩,⟨(R u113 Z2554 113),(R Z5703 u120 120),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z251,Z3735,Z6911,Z251⟩,⟨Z1217,Z4554,Z1217,Z1217⟩,⟨(R u104 (R u103 Z2004 103) 104),Z5283,(R u104 (R u103 Z2004 103) 104),(R u104 (R u103 Z2004 103) 104)⟩,⟨(R Z2781 u120 120),Z5958,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z492,(R Z3994 u72 72),(R Z7532 u44 44),Z492⟩,⟨Z1386,(R Z4767 u72 72),Z1386,Z1386⟩,⟨Z2217,(R (R Z5398 u20 20) u84 84),Z2217,Z2217⟩,⟨Z3011,Z6150,Z3011,Z3011⟩⟩,⟨⟨(R Z748 u16 16),Z4207,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1509 29),(R Z4862 u72 72),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2361 109),Z5540,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3263,Z6430,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3569,Z6692,(R u65 Z63 65)⟩,⟨Z1135,Z4418,Z1135,Z1135⟩,⟨Z1834,Z5192,Z1834,Z1834⟩,⟨(R u49 Z2591 49),(R Z5739 u120 120),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z294 u72 72),Z3795,Z7083,(R Z294 u72 72)⟩,⟨(R u93 Z1286 93),Z4615,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u104 (R u103 Z2061 103) 104),(R (R (R Z5323 u20 20) u84 84) u120 120),(R u104 (R u103 Z2061 103) 104),(R u104 (R u103 Z2061 103) 104)⟩,⟨Z2831,Z6006,Z2831,Z2831⟩⟩,⟨⟨Z524,(R Z4027 u72 72),(R Z7653 u44 44),Z524⟩,⟨Z1411,(R (R (R Z4792 u20 20) u72 72) u84 84),Z1411,Z1411⟩,⟨Z2269,Z5422,Z2269,Z2269⟩,⟨(R u124 Z3035 124),Z6194,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4250,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1557 29),(R (R Z4900 u72 72) u120 120),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2421 109),Z5576,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3325,Z6476,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3619,(R Z6757 u44 44),(R u1 Z100 1)⟩,⟨Z1167,Z4467,Z1167,Z1167⟩,⟨(R u104 Z1861 104),Z5229,(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R (R Z2652 u20 20) u60 60),(R Z5779 u120 120),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R u103 Z344 103),Z3845,Z7224,(R u103 Z344 103)⟩,⟨Z1333,(R Z4679 u120 120),Z1333,Z1333⟩,⟨(R Z2158 u44 44),(R (R (R Z5348 u20 20) u84 84) u120 120),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u113 Z2921 113),Z6056,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u12 Z568 12),Z4132,Z7725,(R u12 Z568 12)⟩,⟨(R u29 Z1472 29),(R Z4812 u72 72),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2308 45),(R Z5469 u120 120),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u124 Z3098 124),Z6260,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R Z930 u84 84),(R (R Z4286 u20 20) u84 84),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u93 Z1595 93),(R (R Z5087 u20 20) u84 84),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2499 49),(R Z5613 u120 120),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3384,Z6522,Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z141,Z3671,(R Z6849 u44 44),Z141⟩,⟨Z1193,Z4515,Z1193,Z1193⟩,⟨Z1943,Z5258,Z1943,Z1943⟩,⟨Z2748,(R Z5839 u120 120),Z2748,Z2748⟩⟩,⟨⟨(R u65 Z441 65),Z3878,Z7332,(R u65 Z441 65)⟩,⟨Z1358,(R Z4718 u120 120),Z1358,Z1358⟩,⟨Z2183,(R (R Z5371 u20 20) u84 84),Z2183,Z2183⟩,⟨(R u124 Z2973 124),Z6102,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R Z692 u16 16),Z4171,(R Z7821 u44 44),(R Z692 u16 16)⟩,⟨(R u93 Z1493 93),(R Z4837 u72 72),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2328 109),Z5511,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3183,(R Z6374 u44 44),Z3183,Z3183⟩⟩,⟨⟨(R Z984 u84 84),Z4316,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5118,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2522,Z5654,Z2522,Z2522⟩,⟨Z3454,(R Z6574 u44 44),Z3454,Z3454⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3462,Z6584,(R u1 Z14 1)⟩,⟨(R u29 Z1044 29),Z4335,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1727,Z5126,Z1727,Z1727⟩,⟨(R u49 Z2527 49),Z5666,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3707,(R Z6867 u44 44),(R (R Z190 u72 72) u84 84)⟩,⟨Z1199,Z4530,Z1199,Z1199⟩,⟨(R Z1948 u40 40),Z5266,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨Z2757,(R Z5853 u120 120),Z2757,Z2757⟩⟩,⟨⟨Z459,Z3887,(R Z7346 u44 44),Z459⟩,⟨Z1366,(R Z4751 u72 72),Z1366,Z1366⟩,⟨Z2188,(R (R Z5377 u20 20) u84 84),Z2188,Z2188⟩,⟨(R u124 Z2983 124),Z6120,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u80 Z708 80),Z4186,(R Z7830 u44 44),(R u80 Z708 80)⟩,⟨(R u93 Z1498 93),(R (R Z4845 u72 72) u120 120),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2333 45),Z5520,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3207 u128 128),Z6402,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨Z35,Z3528,Z6658,Z35⟩,⟨Z1114,Z4383,Z1114,Z1114⟩,⟨(R Z1788 u39 39),(R Z5161 u120 120),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2574,Z5716,Z2574,Z2574⟩⟩,⟨⟨Z267,Z3758,(R Z6985 u44 44),Z267⟩,⟨(R Z1226 u20 20),(R Z4575 u120 120),(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨(R u104 (R u103 Z2010 103) 104),Z5302,(R u104 (R u103 Z2010 103) 104),(R u104 (R u103 Z2010 103) 104)⟩,⟨(R Z2786 u120 120),Z5980,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R Z506 u76 76),(R Z4003 u72 72),Z7552,(R Z506 u76 76)⟩,⟨Z1395,(R Z4774 u72 72),Z1395,Z1395⟩,⟨Z2229,(R (R (R Z5404 u20 20) u84 84) u120 120),Z2229,Z2229⟩,⟨(R Z3022 u60 60),Z6164,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨Z776,Z4219,Z776,Z776⟩,⟨(R u93 Z1530 93),(R Z4871 u72 72),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨Z2381,Z5549,Z2381,Z2381⟩,⟨(R u64 Z3273 64),Z6450,(R u64 Z3273 64),(R u64 Z3273 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3579,Z6715,(R u65 Z68 65)⟩,⟨Z1144,Z4431,Z1144,Z1144⟩,⟨(R u104 Z1845 104),(R (R Z5202 u20 20) u84 84),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u113 Z2612 113),Z5746,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z299 u72 72),Z3811,(R Z7156 u44 44),(R Z299 u72 72)⟩,⟨Z1307,Z4651,Z1307,Z1307⟩,⟨(R u45 Z2095 45),(R (R Z5330 u20 20) u84 84),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u64 Z2842 64),Z6020,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨Z554,(R (R Z4035 u72 72) u120 120),(R Z7670 u44 44),Z554⟩,⟨(R u12 Z1419 12),(R (R (R Z4798 u20 20) u72 72) u84 84),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u124 Z2280 124),Z5434,(R u124 Z2280 124),(R u124 Z2280 124)⟩,⟨Z3044,Z6210,Z3044,Z3044⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4260 u20 20) u84 84),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1568 29),Z5071,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R (R Z2457 u16 16) u40 40) u44 44),Z5597,(R (R (R Z2457 u16 16) u40 40) u44 44),(R (R (R Z2457 u16 16) u40 40) u44 44)⟩,⟨Z3335,Z6488,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3639,(R Z6799 u44 44),(R u65 Z115 65)⟩,⟨Z1175,Z4478,Z1175,Z1175⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5236,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R (R Z2677 u84 84) u120 120),Z5788,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z356,Z3853,Z7251,Z356⟩,⟨Z1343,(R Z4695 u120 120),Z1343,Z1343⟩,⟨Z2166,(R (R Z5354 u20 20) u84 84),Z2166,Z2166⟩,⟨(R u113 Z2939 113),Z6068,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),Z4142,(R Z7751 u44 44),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨(R u29 Z1479 29),(R Z4817 u72 72),(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u109 Z2316 109),Z5479,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R u124 Z3103 124) u128 128),Z6272,(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩,⟨⟨Z936,(R (R (R Z4298 u20 20) u84 84) u120 120),Z936,Z936⟩,⟨(R u80 Z1640 80),Z5095,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u113 Z2509 113),(R Z5621 u120 120),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3395,Z6536,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3467,Z6596,(R u65 Z21 65)⟩,⟨(R u93 Z1070 93),Z4350,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1749,Z5136,Z1749,Z1749⟩,⟨(R u49 Z2531 49),Z5678,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3716,Z6888,(R u1 Z195 1)⟩,⟨Z1204,(R Z4539 u120 120),Z1204,Z1204⟩,⟨(R u104 Z1961 104),Z5271,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨Z2768,Z5862,Z2768,Z2768⟩⟩,⟨⟨(R u12 Z470 12),(R Z3982 u72 72),(R Z7378 u44 44),(R u12 Z470 12)⟩,⟨Z1374,(R Z4756 u72 72),Z1374,Z1374⟩,⟨Z2209,(R (R Z5383 u20 20) u84 84),Z2209,Z2209⟩,⟨(R u124 Z2987 124),Z6132,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u80 Z712 80),Z4194,Z7844,(R u80 Z712 80)⟩,⟨(R u29 Z1502 29),(R Z4850 u72 72),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2337 45),(R Z5528 u120 120),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u64 Z3216 64),Z6412,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3542,Z6666,(R u1 Z39 1)⟩,⟨Z1121,Z4399,Z1121,Z1121⟩,⟨(R u103 Z1808 103),Z5176,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u49 Z2578 49),Z5723,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z281,Z3763,Z7029,Z281⟩,⟨(R (R Z1251 u72 72) u120 120),Z4593,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u103 Z2016 103),(R (R Z5313 u20 20) u84 84),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R Z2808 u39 39),Z5992,(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨Z510,(R Z4010 u72 72),(R Z7614 u44 44),Z510⟩,⟨Z1403,(R (R (R Z4784 u20 20) u72 72) u84 84),Z1403,Z1403⟩,⟨Z2235,(R (R Z5410 u20 20) u84 84),Z2235,Z2235⟩,⟨(R u124 Z3028 124),Z6182,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R u80 Z819 80),Z4231,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u93 Z1534 93),(R Z4884 u72 72),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2394 45),Z5558,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u64 Z3280 64),Z6458,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩⟩,⟨⟨⟨Z87,Z3595,Z6732,Z87⟩,⟨Z1148,Z4446,Z1148,Z1148⟩,⟨(R u104 Z1850 104),(R (R Z5207 u20 20) u84 84),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u113 Z2616 113),Z5754,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z321,Z3823,(R Z7181 u44 44),Z321⟩,⟨Z1322,Z4666,Z1322,Z1322⟩,⟨(R u109 Z2121 109),(R (R Z5339 u20 20) u84 84),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u64 Z2849 64),Z6035,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨Z558,(R Z4047 u72 72),Z7680,Z558⟩,⟨(R u124 Z1443 124),(R Z4802 u72 72),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u45 Z2298 45),Z5442,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u124 Z3082 124),Z6238,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z900,(R (R Z4272 u20 20) u84 84),Z900,Z900⟩,⟨(R u93 Z1582 93),(R (R Z5078 u20 20) u84 84),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u104 (R u80 Z2479 80) 104),Z5602,(R u104 (R u80 Z2479 80) 104),(R u104 (R u80 Z2479 80) 104)⟩,⟨Z3352,Z6500,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3645,Z6819,(R u65 Z125 65)⟩,⟨Z1180,Z4494,Z1180,Z1180⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5247,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2713 113),Z5801,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z378 u16 16) u40 40),Z3857,(R Z7274 u44 44),(R (R Z378 u16 16) u40 40)⟩,⟨Z1349,Z4704,Z1349,Z1349⟩,⟨Z2175,(R (R Z5362 u20 20) u84 84),Z2175,Z2175⟩,⟨Z2953,Z6080,Z2953,Z2953⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4151,(R Z7777 u44 44),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1486 93),(R Z4826 u72 72),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2320 109),Z5493,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6288,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z959 u20 20),(R (R Z4308 u20 20) u84 84),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R Z1654 u128 128),Z5104,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2513 113),Z5636,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3433,Z6548,Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3493,(R Z6636 u44 44),(R u65 Z25 65)⟩,⟨Z1091,Z4366,Z1091,Z1091⟩,⟨Z1756,(R Z5144 u120 120),Z1756,Z1756⟩,⟨(R u113 Z2551 113),(R Z5698 u120 120),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z244,Z3722,Z6905,Z244⟩,⟨Z1211,Z4548,Z1211,Z1211⟩,⟨(R u104 Z1966 104),Z5278,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z2778,(R Z5871 u120 120),Z2778,Z2778⟩⟩,⟨⟨Z476,(R Z3990 u72 72),Z7390,Z476⟩,⟨Z1383,(R Z4761 u72 72),Z1383,Z1383⟩,⟨(R Z2213 u44 44),(R (R Z5388 u20 20) u84 84),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z2991,(R Z6144 u44 44),Z2991,Z2991⟩⟩,⟨⟨(R Z745 u16 16),Z4202,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1506 29),(R Z4858 u72 72),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2358 109),Z5535,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3259 u128 128),(R Z6424 u44 44),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3563,Z6682,(R u1 Z44 1)⟩,⟨Z1132,(R Z4407 u120 120),Z1132,Z1132⟩,⟨Z1821,Z5182,Z1821,Z1821⟩,⟨(R u49 Z2588 49),Z5736,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z291,Z3774,Z7056,Z291⟩,⟨(R u29 Z1255 29),Z4603,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2029 103),(R (R Z5318 u20 20) u84 84),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2828,(R Z6002 u44 44),Z2828,Z2828⟩⟩,⟨⟨(R u12 Z518 12),(R Z4022 u72 72),Z7643,(R u12 Z518 12)⟩,⟨Z1408,(R (R (R Z4788 u20 20) u72 72) u84 84),Z1408,Z1408⟩,⟨Z2239,(R (R Z5417 u20 20) u84 84),Z2239,Z2239⟩,⟨(R u124 Z3032 124),Z6190,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),(R Z4239 u120 120),(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u29 Z1554 29),(R (R Z4894 u72 72) u120 120),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2411 109),Z5571,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3318,Z6470,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3616,Z6746,(R u1 Z91 1)⟩,⟨Z1158,(R Z4455 u120 120),Z1158,Z1158⟩,⟨(R u104 Z1856 104),(R Z5218 u120 120),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R Z2649 u60 60),Z5773,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R Z326 u39 39),Z3830,(R Z7208 u44 44),(R Z326 u39 39)⟩,⟨Z1329,Z4671,Z1329,Z1329⟩,⟨Z2153,(R (R Z5343 u20 20) u84 84),Z2153,Z2153⟩,⟨(R u64 Z2858 64),Z6052,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4127 u20 20) u84 84),(R Z7714 u44 44),(R Z562 u76 76)⟩,⟨(R u29 Z1468 29),(R Z4808 u72 72),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2303 45),(R Z5460 u120 120),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u124 Z3092 124),Z6250,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z927,(R (R Z4276 u20 20) u84 84),Z927,Z927⟩,⟨(R u93 Z1592 93),(R (R Z5083 u20 20) u84 84),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2493 49),Z5608,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3373,Z6512,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3653,(R Z6832 u44 44),(R u65 Z129 65)⟩,⟨Z1187,Z4507,Z1187,Z1187⟩,⟨Z1931,(R Z5254 u120 120),Z1931,Z1931⟩,⟨Z2731,(R Z5812 u120 120),Z2731,Z2731⟩⟩,⟨⟨Z429,Z3874,Z7279,Z429⟩,⟨Z1355,(R Z4714 u120 120),Z1355,Z1355⟩,⟨Z2179,(R (R Z5367 u20 20) u84 84),Z2179,Z2179⟩,⟨(R Z2969 u60 60),Z6090,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4163,Z7789,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1490 93),(R Z4831 u72 72),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2324 109),(R Z5505 u120 120),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3158,Z6362,Z3158,Z3158⟩⟩,⟨⟨Z980,Z4313,Z980,Z980⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5114,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2517 113),(R Z5648 u120 120),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3439,Z6556,Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3500,(R Z6644 u44 44),(R u65 Z29 65)⟩,⟨Z1102,Z4378,Z1102,Z1102⟩,⟨Z1762,Z5150,Z1762,Z1762⟩,⟨(R u113 Z2555 113),Z5708,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z256,Z3737,Z6913,Z256⟩,⟨Z1221,Z4555,Z1221,Z1221⟩,⟨(R u104 (R u103 Z2006 103) 104),Z5284,(R u104 (R u103 Z2006 103) 104),(R u104 (R u103 Z2006 103) 104)⟩,⟨(R Z2782 u120 120),Z5960,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z495,(R Z3995 u72 72),(R Z7547 u44 44),Z495⟩,⟨Z1388,(R (R (R Z4768 u20 20) u72 72) u84 84),Z1388,Z1388⟩,⟨Z2220,(R (R (R Z5399 u20 20) u84 84) u120 120),Z2220,Z2220⟩,⟨Z3012,Z6152,Z3012,Z3012⟩⟩,⟨⟨(R u80 Z755 80),Z4210,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1510 29),(R (R Z4864 u72 72) u120 120),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2362 109),Z5541,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u64 Z3266 64),Z6432,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3572,Z6694,(R u65 Z64 65)⟩,⟨Z1137,Z4422,Z1137,Z1137⟩,⟨(R (R Z1840 u40 40) u44 44),(R (R Z5193 u20 20) u84 84),(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R u113 Z2602 113),Z5741,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z295 u72 72),Z3797,(R Z7100 u44 44),(R Z295 u72 72)⟩,⟨(R u93 Z1287 93),Z4616,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u104 Z2067 104),(R (R Z5325 u20 20) u84 84),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u103 Z2832 103),Z6008,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z525,(R Z4028 u72 72),Z7654,Z525⟩,⟨Z1412,(R (R (R Z4793 u20 20) u72 72) u84 84),Z1412,Z1412⟩,⟨(R u124 Z2271 124),Z5425,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3037,Z6198,Z3037,Z3037⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4251,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1564 29),(R Z4903 u72 72),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z5580,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3326,Z6478,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3620,Z6759,(R u1 Z101 1)⟩,⟨Z1169,Z4470,Z1169,Z1169⟩,⟨(R u104 Z1862 104),Z5230,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R (R Z2653 u20 20) u60 60),Z5781,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨(R u103 Z345 103),Z3847,(R Z7231 u44 44),(R u103 Z345 103)⟩,⟨Z1335,Z4686,Z1335,Z1335⟩,⟨(R Z2159 u44 44),(R (R Z5350 u20 20) u84 84),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u113 Z2927 113),Z6058,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u12 Z573 12),Z4134,(R Z7734 u44 44),(R u12 Z573 12)⟩,⟨(R u29 Z1473 29),(R Z4813 u72 72),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2312 45),Z5472,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R (R u124 Z3099 124) u128 128),(R Z6266 u44 44),(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨(R Z931 u84 84),(R (R Z4293 u20 20) u84 84),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1606,Z5089,Z1606,Z1606⟩,⟨(R u49 Z2505 49),Z5615,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3385,Z6524,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3672,(R Z6863 u44 44),(R u12 Z159 12)⟩,⟨Z1195,Z4518,Z1195,Z1195⟩,⟨Z1944,Z5259,Z1944,Z1944⟩,⟨Z2749,Z5842,Z2749,Z2749⟩⟩,⟨⟨(R u65 Z446 65),Z3879,Z7333,(R u65 Z446 65)⟩,⟨Z1359,(R Z4719 u120 120),Z1359,Z1359⟩,⟨Z2184,(R (R Z5372 u20 20) u84 84),Z2184,Z2184⟩,⟨(R u124 Z2975 124),Z6106,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R Z693 u16 16),(R Z4174 u120 120),(R Z7823 u44 44),(R Z693 u16 16)⟩,⟨(R u93 Z1494 93),(R Z4838 u72 72),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2329,Z5512,Z2329,Z2329⟩,⟨Z3201,Z6378,Z3201,Z3201⟩⟩,⟨⟨(R Z985 u84 84),Z4318,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5120,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2523 49),Z5657,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3455,(R Z6576 u44 44),Z3455,Z3455⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3463,Z6586,(R u1 Z18 1)⟩,⟨(R u29 Z1050 29),Z4336,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1735,Z5129,Z1735,Z1735⟩,⟨(R u49 Z2528 49),Z5671,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3708,Z6874,(R (R Z191 u76 76) u84 84)⟩,⟨Z1200,Z4531,Z1200,Z1200⟩,⟨(R Z1950 u40 40),Z5267,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2758,Z5855,Z2758,Z2758⟩⟩,⟨⟨(R u12 Z460 12),Z3889,(R Z7355 u44 44),(R u12 Z460 12)⟩,⟨Z1368,(R (R (R Z4752 u20 20) u72 72) u84 84),Z1368,Z1368⟩,⟨Z2189,(R (R (R Z5378 u20 20) u84 84) u120 120),Z2189,Z2189⟩,⟨(R u124 Z2984 124),Z6122,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R u80 Z709 80),Z4187,Z7833,(R u80 Z709 80)⟩,⟨(R u93 Z1499 93),(R Z4847 u72 72),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2334 45),Z5522,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3208 u128 128),Z6404,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3531,Z6660,(R u1 Z36 1)⟩,⟨Z1117,Z4386,Z1117,Z1117⟩,⟨Z1789,Z5163,Z1789,Z1789⟩,⟨Z2575,Z5718,Z2575,Z2575⟩⟩,⟨⟨Z268,Z3759,(R Z6994 u44 44),Z268⟩,⟨(R Z1227 u20 20),(R Z4576 u120 120),(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨(R u104 (R u103 Z2012 103) 104),(R Z5308 u120 120),(R u104 (R u103 Z2012 103) 104),(R u104 (R u103 Z2012 103) 104)⟩,⟨Z2787,Z5982,Z2787,Z2787⟩⟩,⟨⟨(R Z507 u76 76),(R Z4004 u72 72),Z7559,(R Z507 u76 76)⟩,⟨Z1400,(R Z4775 u72 72),Z1400,Z1400⟩,⟨Z2230,(R (R Z5406 u20 20) u84 84),Z2230,Z2230⟩,⟨(R Z3023 u60 60),Z6170,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R u80 Z806 80),Z4226,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u93 Z1531 93),(R (R Z4872 u72 72) u120 120),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2383 45),Z5550,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u64 Z3274 64),Z6452,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3585,Z6718,(R u65 Z69 65)⟩,⟨Z1145,Z4434,Z1145,Z1145⟩,⟨Z1846,(R (R Z5203 u20 20) u84 84),Z1846,Z1846⟩,⟨(R u113 Z2613 113),(R Z5748 u120 120),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z300,Z3813,Z7158,Z300⟩,⟨Z1315,Z4655,Z1315,Z1315⟩,⟨(R u109 Z2110 109),(R (R Z5331 u20 20) u84 84),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2844,Z6024,Z2844,Z2844⟩⟩,⟨⟨Z555,(R Z4042 u72 72),Z7673,Z555⟩,⟨(R u12 Z1425 12),(R Z4799 u72 72),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u124 Z2282 124),Z5436,(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨Z3051,Z6212,Z3051,Z3051⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4262 u20 20) u84 84),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1569 29),Z5072,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u104 (R u80 Z2470 80) 104),Z5598,(R u104 (R u80 Z2470 80) 104),(R u104 (R u80 Z2470 80) 104)⟩,⟨Z3337,Z6494,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3641,Z6801,(R u65 Z116 65)⟩,⟨Z1177,Z4479,Z1177,Z1177⟩,⟨(R u109 Z1905 109),Z5237,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2682 49),Z5796,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z359,Z3854,Z7253,Z359⟩,⟨Z1345,(R Z4696 u120 120),Z1345,Z1345⟩,⟨Z2170,(R (R Z5358 u20 20) u84 84),Z2170,Z2170⟩,⟨Z2942,(R Z6074 u44 44),Z2942,Z2942⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),Z4143,(R Z7752 u44 44),(R (R (R u12 Z590 12) u16 16) u44 44)⟩,⟨(R u29 Z1483 29),(R (R Z4822 u72 72) u120 120),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2317 109),Z5480,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R u124 Z3104 124) u128 128),Z6278,(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩,⟨⟨Z953,(R (R (R Z4300 u20 20) u84 84) u120 120),Z953,Z953⟩,⟨(R u80 Z1644 80),Z5096,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2510 113),Z5623,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3399,(R Z6542 u44 44),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3488,(R Z6630 u44 44),(R u65 Z22 65)⟩,⟨(R u93 Z1076 93),(R Z4355 u120 120),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1750,Z5139,Z1750,Z1750⟩,⟨(R u49 Z2532 49),Z5693,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3718,(R Z6894 u44 44),(R u65 Z221 65)⟩,⟨Z1205,(R Z4540 u120 120),Z1205,Z1205⟩,⟨(R u104 Z1962 104),(R Z5273 u120 120),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z2769,(R Z5864 u120 120),Z2769,Z2769⟩⟩,⟨⟨(R u12 Z471 12),(R Z3983 u72 72),(R Z7379 u44 44),(R u12 Z471 12)⟩,⟨Z1380,(R Z4757 u72 72),Z1380,Z1380⟩,⟨(R Z2210 u44 44),(R (R Z5384 u20 20) u84 84),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u124 Z2988 124),Z6134,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z714,Z4198,Z7846,Z714⟩,⟨(R u29 Z1503 29),(R Z4852 u72 72),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2338 45),Z5530,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u64 Z3217 64),Z6414,(R u64 Z3217 64),(R u64 Z3217 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3545,Z6668,(R u1 Z41 1)⟩,⟨Z1122,Z4400,Z1122,Z1122⟩,⟨(R u103 Z1809 103),Z5177,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2579 49),Z5724,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z282,Z3765,Z7041,Z282⟩,⟨(R (R (R Z1252 u72 72) u84 84) u120 120),Z4594,(R (R (R Z1252 u72 72) u84 84) u120 120),(R (R (R Z1252 u72 72) u84 84) u120 120)⟩,⟨(R u103 Z2019 103),(R (R Z5314 u20 20) u84 84),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R Z2810 u39 39),Z5994,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R Z511 u76 76),(R Z4014 u72 72),(R Z7616 u44 44),(R Z511 u76 76)⟩,⟨Z1404,(R (R (R Z4785 u20 20) u72 72) u84 84),Z1404,Z1404⟩,⟨Z2236,(R (R Z5411 u20 20) u84 84),Z2236,Z2236⟩,⟨(R u124 Z3029 124),Z6184,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),Z4234,(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u93 Z1535 93),(R (R Z4885 u72 72) u120 120),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2395 45),Z5566,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u64 Z3284 64),Z6460,(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩⟩,⟨⟨⟨Z88,Z3613,Z6735,Z88⟩,⟨Z1149,Z4447,Z1149,Z1149⟩,⟨(R u104 Z1851 104),Z5209,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u113 Z2617 113),Z5759,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z322 u39 39),Z3824,Z7182,(R Z322 u39 39)⟩,⟨Z1323,Z4667,Z1323,Z1323⟩,⟨(R u109 Z2122 109),(R (R Z5340 u20 20) u84 84),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u64 Z2851 64),Z6038,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R Z559 u76 76),Z4122,(R Z7690 u44 44),(R Z559 u76 76)⟩,⟨(R u124 Z1446 124),(R Z4803 u72 72),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u45 Z2299 45),Z5454,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 Z3086 124),Z6242,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R Z904 u20 20),(R (R Z4273 u20 20) u84 84),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u93 Z1583 93),(R (R Z5079 u20 20) u84 84),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2490 49),(R Z5604 u120 120),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3353,(R Z6506 u44 44),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3649,Z6820,(R u65 Z126 65)⟩,⟨Z1181,(R Z4498 u120 120),Z1181,Z1181⟩,⟨(R u109 Z1917 109),Z5248,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2714 113),Z5802,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R Z379 u16 16) u40 40),Z3861,(R Z7275 u44 44),(R (R Z379 u16 16) u40 40)⟩,⟨Z1350,Z4706,Z1350,Z1350⟩,⟨Z2176,(R (R Z5363 u20 20) u84 84),Z2176,Z2176⟩,⟨Z2964,Z6082,Z2964,Z2964⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4155,(R Z7778 u44 44),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1487 93),(R Z4827 u72 72),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2321 109),(R Z5495 u120 120),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6350,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z960 u20 20),(R (R Z4310 u20 20) u84 84),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5109,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2514 113),(R Z5639 u120 120),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3434,Z6550,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3495,(R Z6638 u44 44),(R u65 Z26 65)⟩,⟨Z1095,Z4370,Z1095,Z1095⟩,⟨Z1759,Z5146,Z1759,Z1759⟩,⟨(R u113 Z2552 113),Z5700,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z247,Z3724,Z6906,Z247⟩,⟨Z1215,Z4550,Z1215,Z1215⟩,⟨Z1969,Z5279,Z1969,Z1969⟩,⟨Z2779,Z5954,Z2779,Z2779⟩⟩,⟨⟨Z478,(R Z3991 u72 72),(R Z7505 u44 44),Z478⟩,⟨Z1384,(R (R Z4764 u72 72) u120 120),Z1384,Z1384⟩,⟨(R Z2214 u44 44),(R (R Z5389 u20 20) u84 84),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z2997,Z6146,Z2997,Z2997⟩⟩,⟨⟨(R Z746 u16 16),Z4203,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1507 29),(R Z4859 u72 72),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2359 109),Z5536,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R Z3260 u128 128),Z6426,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3564,Z6684,(R u1 Z45 1)⟩,⟨Z1133,Z4414,Z1133,Z1133⟩,⟨Z1822,(R Z5188 u120 120),Z1822,Z1822⟩,⟨(R u49 Z2589 49),Z5737,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z292,Z3793,Z7057,Z292⟩,⟨(R u29 Z1261 29),(R Z4605 u120 120),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u104 (R u103 Z2057 103) 104),(R (R Z5320 u20 20) u84 84),(R u104 (R u103 Z2057 103) 104),(R u104 (R u103 Z2057 103) 104)⟩,⟨(R u103 Z2829 103),(R Z6003 u44 44),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u12 Z519 12),(R Z4023 u72 72),(R Z7645 u44 44),(R u12 Z519 12)⟩,⟨Z1409,(R (R (R Z4789 u20 20) u72 72) u84 84),Z1409,Z1409⟩,⟨Z2240,Z5418,Z2240,Z2240⟩,⟨(R u124 Z3033 124),Z6191,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z4246,(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u29 Z1555 29),(R Z4896 u72 72),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z5573 u120 120),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3319,Z6472,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3617,Z6752,(R u1 Z92 1)⟩,⟨Z1160,Z4462,Z1160,Z1160⟩,⟨(R u104 Z1857 104),Z5220,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R (R Z2650 u20 20) u60 60),(R Z5775 u120 120),(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨(R u103 Z341 103),Z3842,Z7216,(R u103 Z341 103)⟩,⟨Z1330,Z4675,Z1330,Z1330⟩,⟨Z2156,(R (R Z5345 u20 20) u84 84),Z2156,Z2156⟩,⟨(R Z2863 u40 40),Z6054,(R Z2863 u40 40),(R Z2863 u40 40)⟩⟩,⟨⟨(R Z563 u76 76),Z4130,(R Z7715 u44 44),(R Z563 u76 76)⟩,⟨(R u29 Z1469 29),(R (R Z4809 u72 72) u120 120),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2304 45),Z5464,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u124 Z3093 124),Z6254,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z928,(R (R Z4278 u20 20) u84 84),Z928,Z928⟩,⟨(R u93 Z1593 93),(R (R (R Z5084 u20 20) u84 84) u120 120),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2496 49),Z5610,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3375,Z6518,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3654,(R Z6841 u44 44),(R u65 Z130 65)⟩,⟨Z1190,Z4510,Z1190,Z1190⟩,⟨Z1934,Z5256,Z1934,Z1934⟩,⟨Z2734,(R Z5813 u120 120),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z434 65),Z3875,Z7285,(R u65 Z434 65)⟩,⟨Z1356,(R Z4715 u120 120),Z1356,Z1356⟩,⟨Z2180,(R (R Z5368 u20 20) u84 84),Z2180,Z2180⟩,⟨(R Z2970 u60 60),Z6094,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4166,(R Z7818 u44 44),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1491 93),(R (R Z4834 u72 72) u120 120),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2325 109),Z5508,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u64 Z3169 64),Z6366,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨Z981,Z4314,Z981,Z981⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5116,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2519 113),(R Z5649 u120 120),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3451,Z6560,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3501,(R Z6646 u44 44),(R u65 Z31 65)⟩,⟨Z1107,Z4379,Z1107,Z1107⟩,⟨Z1763,Z5155,Z1763,Z1763⟩,⟨(R u113 Z2556 113),Z5710,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z261,Z3738,(R Z6925 u44 44),Z261⟩,⟨(R Z1222 u20 20),Z4562,(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨(R u104 (R u103 Z2007 103) 104),(R Z5294 u120 120),(R u104 (R u103 Z2007 103) 104),(R u104 (R u103 Z2007 103) 104)⟩,⟨(R Z2783 u120 120),Z5964,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z502,(R Z3998 u72 72),(R Z7548 u44 44),Z502⟩,⟨Z1389,(R Z4771 u72 72),Z1389,Z1389⟩,⟨Z2223,(R (R Z5401 u20 20) u84 84),Z2223,Z2223⟩,⟨Z3017,Z6154,Z3017,Z3017⟩⟩,⟨⟨(R u80 Z756 80),Z4211,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1527 93),(R Z4866 u72 72),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2363 109),Z5544,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u64 Z3267 64),Z6434,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3574,Z6696,(R u65 Z65 65)⟩,⟨Z1140,Z4426,Z1140,Z1140⟩,⟨(R Z1841 u40 40),(R (R Z5198 u20 20) u84 84),(R Z1841 u40 40),(R Z1841 u40 40)⟩,⟨(R u113 Z2603 113),Z5742,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3799,(R Z7111 u44 44),(R Z296 u72 72)⟩,⟨(R u93 Z1292 93),Z4618,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R u104 (R Z2082 u72 72) 104) u120 120),(R (R Z5326 u20 20) u84 84),(R (R u104 (R Z2082 u72 72) 104) u120 120),(R (R u104 (R Z2082 u72 72) 104) u120 120)⟩,⟨(R u103 Z2833 103),Z6012,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z531,(R Z4030 u72 72),(R Z7667 u44 44),Z531⟩,⟨Z1413,(R (R (R Z4794 u20 20) u72 72) u84 84),Z1413,Z1413⟩,⟨Z2273,(R Z5427 u120 120),Z2273,Z2273⟩,⟨Z3038,Z6200,Z3038,Z3038⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4254 u20 20) u84 84),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1565 29),Z5060,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z5582 u120 120),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3327,Z6480,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3632,Z6761,(R u1 Z102 1)⟩,⟨Z1170,Z4471,Z1170,Z1170⟩,⟨(R u104 Z1863 104),(R Z5231 u120 120),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R (R Z2654 u20 20) u60 60),Z5782,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨(R u103 Z346 103),Z3848,(R Z7241 u44 44),(R u103 Z346 103)⟩,⟨Z1337,Z4687,Z1337,Z1337⟩,⟨(R Z2160 u44 44),(R (R Z5351 u20 20) u84 84),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u113 Z2928 113),Z6062,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u12 Z579 12),Z4135,(R Z7748 u44 44),(R u12 Z579 12)⟩,⟨(R u29 Z1474 29),(R Z4814 u72 72),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2313 109),Z5474,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R u124 Z3100 124) u128 128),(R Z6267 u44 44),(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨(R Z932 u84 84),(R (R Z4294 u20 20) u84 84),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u64 Z1624 64),Z5090,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u113 Z2506 113),Z5616,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3392,Z6526,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3674,(R Z6864 u44 44),(R Z164 u20 20)⟩,⟨Z1196,Z4519,Z1196,Z1196⟩,⟨(R Z1945 u40 40),Z5261,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2750,(R Z5848 u120 120),Z2750,Z2750⟩⟩,⟨⟨(R u65 Z447 65),Z3880,(R Z7336 u44 44),(R u65 Z447 65)⟩,⟨Z1360,Z4730,Z1360,Z1360⟩,⟨Z2185,(R (R Z5373 u20 20) u84 84),Z2185,Z2185⟩,⟨(R u124 Z2976 124),Z6108,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R Z694 u16 16),(R Z4175 u120 120),(R Z7824 u44 44),(R Z694 u16 16)⟩,⟨(R u93 Z1495 93),(R Z4839 u72 72),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2330 45),Z5515,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3202,Z6382,Z3202,Z3202⟩⟩,⟨⟨(R Z986 u84 84),Z4322,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1712,Z5121,Z1712,Z1712⟩,⟨(R u49 Z2524 49),Z5658,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3456,Z6578,Z3456,Z3456⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3464,Z6588,(R u65 Z19 65)⟩,⟨(R u29 Z1056 29),Z4342,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1736,Z5131,Z1736,Z1736⟩,⟨(R u49 Z2529 49),Z5674,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z3710,Z6875,(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1201,Z4535,Z1201,Z1201⟩,⟨(R u104 Z1951 104),Z5268,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2759,(R Z5858 u120 120),Z2759,Z2759⟩⟩,⟨⟨Z465,(R Z3978 u72 72),(R Z7363 u44 44),Z465⟩,⟨Z1369,(R Z4754 u72 72),Z1369,Z1369⟩,⟨Z2203,(R (R Z5380 u20 20) u84 84),Z2203,Z2203⟩,⟨(R u124 Z2985 124),Z6124,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u80 Z710 80),(R (R Z4190 u20 20) u84 84),Z7834,(R u80 Z710 80)⟩,⟨Z1500,(R Z4848 u72 72),Z1500,Z1500⟩,⟨(R u45 Z2335 45),Z5526,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3209,Z6406,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3536,Z6662,(R u1 Z37 1)⟩,⟨Z1118,Z4387,Z1118,Z1118⟩,⟨(R u103 Z1796 103),Z5164,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2576 49),Z5719,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z269,Z3760,(R Z7017 u44 44),Z269⟩,⟨Z1229,Z4583,Z1229,Z1229⟩,⟨(R u104 (R u103 Z2013 103) 104),(R Z5309 u120 120),(R u104 (R u103 Z2013 103) 104),(R u104 (R u103 Z2013 103) 104)⟩,⟨Z2791,Z5984,Z2791,Z2791⟩⟩,⟨⟨(R Z508 u76 76),(R Z4006 u72 72),(R Z7571 u44 44),(R Z508 u76 76)⟩,⟨Z1401,(R Z4782 u72 72),Z1401,Z1401⟩,⟨Z2231,(R (R Z5407 u20 20) u84 84),Z2231,Z2231⟩,⟨(R Z3024 u60 60),Z6171,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨(R u80 Z807 80),Z4227,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u93 Z1532 93),(R Z4874 u72 72),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2385 45),Z5553,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u64 Z3278 64),Z6454,(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3589,(R Z6724 u44 44),(R u65 Z70 65)⟩,⟨Z1146,Z4435,Z1146,Z1146⟩,⟨Z1847,(R (R (R Z5204 u20 20) u84 84) u120 120),Z1847,Z1847⟩,⟨(R u113 Z2614 113),(R Z5749 u120 120),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z303,Z3816,Z7165,Z303⟩,⟨Z1316,(R Z4658 u120 120),Z1316,Z1316⟩,⟨(R u109 Z2115 109),(R (R Z5335 u20 20) u84 84),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u64 Z2845 64),Z6030,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨Z556,(R Z4043 u72 72),Z7674,Z556⟩,⟨(R (R Z1435 u20 20) u60 60),(R Z4800 u72 72),(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨(R u124 Z2285 124),(R Z5439 u120 120),(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u124 Z3080 124),Z6218,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4265 u20 20) u84 84),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1580 93),(R (R Z5073 u20 20) u84 84),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u104 Z2472 104),Z5599,(R u104 Z2472 104),(R u104 Z2472 104)⟩,⟨Z3339,Z6496,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3642,(R Z6811 u44 44),(R u65 Z117 65)⟩,⟨Z1178,Z4486,Z1178,Z1178⟩,⟨(R u109 Z1906 109),Z5241,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2687 49),(R Z5798 u120 120),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z365,Z3855,(R Z7272 u44 44),Z365⟩,⟨Z1347,Z4702,Z1347,Z1347⟩,⟨Z2171,(R (R (R Z5359 u20 20) u84 84) u120 120),Z2171,Z2171⟩,⟨Z2946,(R Z6076 u44 44),Z2946,Z2946⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),Z4146,Z7761,(R (R (R u12 Z591 12) u16 16) u44 44)⟩,⟨(R u93 Z1484 93),(R Z4824 u72 72),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2318 109),Z5488,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6280,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z954,(R (R Z4306 u20 20) u84 84),Z954,Z954⟩,⟨(R u80 Z1646 80),(R Z5098 u120 120),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u113 Z2511 113),Z5624,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3401,(R Z6544 u44 44),Z3401,Z3401⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3489,(R Z6632 u44 44),(R u65 Z23 65)⟩,⟨(R u93 Z1077 93),(R Z4356 u120 120),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1752,Z5141,Z1752,Z1752⟩,⟨(R u113 Z2549 113),(R Z5694 u120 120),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3719,Z6903,(R u65 Z226 65)⟩,⟨Z1209,Z4546,Z1209,Z1209⟩,⟨(R u104 Z1963 104),Z5275,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z2770,(R Z5865 u120 120),Z2770,Z2770⟩⟩,⟨⟨(R u12 Z472 12),(R (R (R Z3986 u20 20) u72 72) u84 84),(R Z7381 u44 44),(R u12 Z472 12)⟩,⟨Z1381,(R Z4758 u72 72),Z1381,Z1381⟩,⟨(R Z2211 u44 44),(R (R Z5385 u20 20) u84 84),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z2989,Z6136,Z2989,Z2989⟩⟩,⟨⟨Z722,Z4199,Z722,Z722⟩,⟨(R u29 Z1504 29),(R (R Z4855 u72 72) u120 120),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2339 45),Z5532,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3237,Z6416,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3546,Z6676,(R u1 Z42 1)⟩,⟨Z1124,Z4402,Z1124,Z1124⟩,⟨Z1815,Z5178,Z1815,Z1815⟩,⟨(R u49 Z2586 49),Z5732,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z283,Z3767,Z7042,Z283⟩,⟨(R (R (R Z1253 u72 72) u84 84) u120 120),Z4595,(R (R (R Z1253 u72 72) u84 84) u120 120),(R (R (R Z1253 u72 72) u84 84) u120 120)⟩,⟨(R u103 Z2021 103),(R (R Z5316 u20 20) u84 84),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R Z2813 u39 39),Z5996,(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨Z512,(R Z4015 u72 72),Z7618,Z512⟩,⟨Z1406,(R (R (R Z4786 u20 20) u72 72) u84 84),Z1406,Z1406⟩,⟨Z2237,(R (R (R Z5413 u20 20) u84 84) u120 120),Z2237,Z2237⟩,⟨(R u124 Z3030 124),Z6186,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),Z4235,(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u93 Z1536 93),(R Z4887 u72 72),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2398 45),(R Z5568 u120 120),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u64 (R Z3287 u60 60) 64),(R Z6466 u44 44),(R u64 (R Z3287 u60 60) 64),(R u64 (R Z3287 u60 60) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3614,(R Z6741 u44 44),(R u1 Z89 1)⟩,⟨Z1154,Z4450,Z1154,Z1154⟩,⟨Z1852,Z5213,Z1852,Z1852⟩,⟨Z2626,Z5760,Z2626,Z2626⟩⟩,⟨⟨(R Z323 u39 39),Z3825,Z7185,(R Z323 u39 39)⟩,⟨Z1327,Z4668,Z1327,Z1327⟩,⟨Z2133,(R (R Z5341 u20 20) u84 84),Z2133,Z2133⟩,⟨Z2853,Z6046,Z2853,Z2853⟩⟩,⟨⟨(R Z560 u76 76),Z4123,(R Z7698 u44 44),(R Z560 u76 76)⟩,⟨(R u124 Z1452 124),(R Z4804 u72 72),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 Z2300 45),Z5455,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u124 Z3087 124),Z6246,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R Z906 u20 20),(R (R Z4274 u20 20) u84 84),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u93 Z1590 93),(R (R Z5081 u20 20) u84 84),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2491 49),Z5606,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3357,(R Z6508 u44 44),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3651,(R Z6822 u44 44),(R u65 Z127 65)⟩,⟨Z1184,(R Z4499 u120 120),Z1184,Z1184⟩,⟨Z1924,Z5249,Z1924,Z1924⟩,⟨(R u113 Z2719 113),(R Z5803 u120 120),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z406,Z3866,(R Z7276 u44 44),Z406⟩,⟨Z1353,Z4707,Z1353,Z1353⟩,⟨Z2177,(R (R Z5364 u20 20) u84 84),Z2177,Z2177⟩,⟨Z2965,Z6086,Z2965,Z2965⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4156,(R Z7779 u44 44),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1488 93),(R Z4828 u72 72),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2322 109),Z5498,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6354,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z962,(R (R Z4311 u20 20) u84 84),Z962,Z962⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5111 u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2515 113),Z5642,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3436,Z6552,Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3496,(R Z6640 u44 44),(R u65 Z27 65)⟩,⟨Z1096,Z4374,Z1096,Z1096⟩,⟨Z1760,Z5147,Z1760,Z1760⟩,⟨(R u113 Z2553 113),Z5701,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z249,Z3733,(R Z6910 u44 44),Z249⟩,⟨Z1216,Z4551,Z1216,Z1216⟩,⟨Z1975,(R Z5281 u120 120),Z1975,Z1975⟩,⟨Z2780,Z5956,Z2780,Z2780⟩⟩,⟨⟨Z491,(R Z3992 u72 72),(R Z7524 u44 44),Z491⟩,⟨Z1385,(R Z4766 u72 72),Z1385,Z1385⟩,⟨Z2215,(R (R Z5397 u20 20) u84 84),Z2215,Z2215⟩,⟨Z2999,Z6148,Z2999,Z2999⟩⟩,⟨⟨(R Z747 u16 16),Z4206,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1508 29),(R Z4861 u72 72),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2360 109),(R Z5538 u120 120),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3261 u128 128),Z6428,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3566,Z6690,(R u65 Z62 65)⟩,⟨Z1134,Z4415,Z1134,Z1134⟩,⟨Z1828,(R Z5189 u120 120),Z1828,Z1828⟩,⟨(R u49 Z2590 49),Z5738,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z293,Z3794,(R Z7061 u44 44),Z293⟩,⟨(R u93 Z1281 93),(R Z4607 u120 120),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u104 (R u103 Z2058 103) 104),(R (R Z5322 u20 20) u84 84),(R u104 (R u103 Z2058 103) 104),(R u104 (R u103 Z2058 103) 104)⟩,⟨(R u103 Z2830 103),(R Z6004 u44 44),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u12 Z522 12),(R Z4026 u72 72),Z7646,(R u12 Z522 12)⟩,⟨Z1410,(R (R (R Z4790 u20 20) u72 72) u84 84),Z1410,Z1410⟩,⟨Z2241,Z5421,Z2241,Z2241⟩,⟨(R u124 Z3034 124),Z6192,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z4247,(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u29 Z1556 29),(R (R Z4899 u72 72) u120 120),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2420 109),Z5575,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3320,Z6474,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3618,Z6753,(R u1 Z99 1)⟩,⟨Z1161,Z4466,Z1161,Z1161⟩,⟨Z1858,Z5225,Z1858,Z1858⟩,⟨(R Z2651 u20 20),Z5778,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R u103 Z342 103),Z3843,(R Z7220 u44 44),(R u103 Z342 103)⟩,⟨Z1332,(R Z4678 u120 120),Z1332,Z1332⟩,⟨(R Z2157 u44 44),(R (R Z5347 u20 20) u84 84),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u49 Z2895 49),Z6055,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u12 Z567 12),Z4131,(R Z7716 u44 44),(R u12 Z567 12)⟩,⟨(R u29 Z1470 29),(R Z4811 u72 72),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2306 45),Z5466,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u124 Z3094 124),Z6258,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z929,(R (R Z4280 u20 20) u84 84),Z929,Z929⟩,⟨(R u93 Z1594 93),(R (R Z5086 u20 20) u84 84),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2498 49),Z5611,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3382,Z6520,Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z139,Z3656,Z6843,Z139⟩,⟨Z1192,Z4514,Z1192,Z1192⟩,⟨Z1941,Z5257,Z1941,Z1941⟩,⟨Z2742,Z5816,Z2742,Z2742⟩⟩,⟨⟨(R u65 Z440 65),Z3876,Z7290,(R u65 Z440 65)⟩,⟨Z1357,(R Z4716 u120 120),Z1357,Z1357⟩,⟨Z2182,(R (R (R Z5369 u20 20) u84 84) u120 120),Z2182,Z2182⟩,⟨(R Z2972 u60 60),Z6096,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨Z671,Z4167,(R Z7819 u44 44),Z671⟩,⟨(R u93 Z1492 93),(R Z4836 u72 72),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2326 109),Z5510,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u64 Z3173 64),Z6368,(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩,⟨⟨(R Z983 u84 84),Z4315,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5117,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2521 113),Z5652,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3452,Z6564,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3505,(R Z6648 u44 44),(R u65 Z32 65)⟩,⟨Z1108,Z4381,Z1108,Z1108⟩,⟨Z1765,Z5158,Z1765,Z1765⟩,⟨(R u113 Z2557 113),Z5711,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z262,Z3741,(R Z6952 u44 44),Z262⟩,⟨(R Z1223 u20 20),Z4567,(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨(R u104 (R u103 Z2008 103) 104),Z5298,(R u104 (R u103 Z2008 103) 104),(R u104 (R u103 Z2008 103) 104)⟩,⟨(R Z2784 u120 120),Z5968,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z503,(R Z3999 u72 72),(R Z7549 u44 44),Z503⟩,⟨Z1391,(R Z4772 u72 72),Z1391,Z1391⟩,⟨Z2224,(R (R Z5402 u20 20) u84 84),Z2224,Z2224⟩,⟨Z3018,Z6156,Z3018,Z3018⟩⟩,⟨⟨(R u80 Z757 80),Z4215,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u93 Z1528 93),(R Z4867 u72 72),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2364 109),Z5545,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u64 Z3268 64),Z6436,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3575,Z6704,(R u65 Z66 65)⟩,⟨Z1142,Z4427,Z1142,Z1142⟩,⟨(R (R Z1843 u40 40) u44 44),(R (R Z5199 u20 20) u84 84),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u113 Z2604 113),(R Z5743 u120 120),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z297 u72 72),Z3800,(R Z7121 u44 44),(R Z297 u72 72)⟩,⟨(R u93 Z1293 93),Z4619,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2083,(R (R Z5328 u20 20) u84 84),Z2083,Z2083⟩,⟨(R Z2835 u120 120),Z6014,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z550,(R Z4031 u72 72),(R Z7668 u44 44),Z550⟩,⟨Z1414,(R (R (R (R Z4795 u20 20) u72 72) u84 84) u120 120),Z1414,Z1414⟩,⟨(R u124 Z2274 124),Z5430,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3041,(R Z6206 u44 44),Z3041,Z3041⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4257 u20 20) u84 84),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 Z1566 29),Z5067,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2424 109),(R Z5583 u120 120),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3328,Z6482,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3633,Z6766,(R u1 Z103 1)⟩,⟨Z1172,Z4474,Z1172,Z1172⟩,⟨Z1868,Z5233,Z1868,Z1868⟩,⟨(R u124 Z2662 124),(R Z5784 u120 120),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R Z347 u72 72),Z3849,Z7246,(R Z347 u72 72)⟩,⟨Z1341,Z4691,Z1341,Z1341⟩,⟨(R Z2162 u44 44),(R (R Z5352 u20 20) u84 84),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u113 Z2933 113),Z6064,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4138,(R Z7749 u44 44),(R (R u12 Z586 12) u16 16)⟩,⟨(R u29 Z1476 29),(R Z4815 u72 72),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2314 109),Z5475,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R u124 Z3101 124) u128 128),(R Z6268 u44 44),(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩,⟨⟨(R Z933 u84 84),(R (R Z4295 u20 20) u84 84),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R Z1627 u16 16),Z5092,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2507 113),Z5618,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3393,Z6528,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3675,(R Z6865 u44 44),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1197,Z4526,Z1197,Z1197⟩,⟨(R Z1946 u40 40),Z5262,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2754,(R Z5849 u120 120),Z2754,Z2754⟩⟩,⟨⟨(R u65 Z452 65),Z3881,Z7337,(R u65 Z452 65)⟩,⟨Z1362,Z4731,Z1362,Z1362⟩,⟨Z2186,(R (R Z5375 u20 20) u84 84),Z2186,Z2186⟩,⟨Z2978,Z6114,Z2978,Z2978⟩⟩,⟨⟨(R Z695 u16 16),Z4182,(R Z7825 u44 44),(R Z695 u16 16)⟩,⟨(R u93 Z1496 93),(R Z4840 u72 72),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2331 45),(R Z5517 u120 120),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3205 u128 128),Z6386,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z988,Z4327,Z988,Z988⟩,⟨Z1723,(R Z5123 u120 120),Z1723,Z1723⟩,⟨(R u49 Z2525 49),(R Z5659 u120 120),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3458,Z6580,Z3458,Z3458⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31667 ok31667)
