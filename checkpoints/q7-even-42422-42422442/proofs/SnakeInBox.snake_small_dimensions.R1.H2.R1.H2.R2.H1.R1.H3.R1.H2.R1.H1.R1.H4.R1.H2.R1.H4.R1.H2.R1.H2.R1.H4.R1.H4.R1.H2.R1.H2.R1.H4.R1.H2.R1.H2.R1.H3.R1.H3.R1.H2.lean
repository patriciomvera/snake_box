import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1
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
private def s40651 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408175) (lf 1153029267752779812) (lf 57349)) (node (lf 97318390292645) (lf 954870335466537012) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436383245) (lf 1117015860944044062) (lf 5436383245) (lf 5436383245)) (node (lf 1957999) (lf 85221546852364) (lf 1957999) (lf 1957999))) (node (node (lf 11476787339) (lf 3375457) (lf 1062963868517138488) (lf 11476787339)) (node (lf 132503030800529) (lf 1144024264971190339) (lf 132503030800529) (lf 132503030800529)) (node (lf 1531287650685190164) (lf 9150395803058917769260) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 111830139851395719213236274) (lf 140753327317100) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 5704425477) (lf 864770297789153296) (lf 5704425477) (lf 5704425477)) (node (lf 66524279136309) (lf 8264916043329066860560) (lf 66524279136309) (lf 66524279136309)) (node (lf 2089183) (lf 9371909855430677545006) (lf 2089183) (lf 2089183)) (node (lf 66528440393833) (lf 8559928838321111941132) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 88858040197222780681601030) (lf 1080956280485314600) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1614019) (lf 1008898681950502942) (lf 1614019) (lf 1614019)) (node (lf 7986798663) (lf 9371846814931498893376) (lf 7986798663) (lf 7986798663)) (node (lf 9482770504547611443392) (lf 1107982274886811662) (lf 9482770504547611443392) (lf 9482770504547611443392)))) (node (node (node (lf 1597575) (lf 3277113) (lf 1107982276497424422) (lf 1597575)) (node (lf 8707709976289488486540) (lf 900819985864613942) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 16040681615) (lf 7895990182247599030312) (lf 16040681615) (lf 16040681615)) (node (lf 17114734831) (lf 129752774836246) (lf 17114734831) (lf 17114734831))) (node (node (lf 79174300680324) (lf 3359083) (lf 8707800059272789360708) (lf 79174300680324)) (node (lf 16308936883) (lf 1144031961552699459) (lf 16308936883) (lf 16308936883)) (node (lf 16577650887) (lf 7822320301741961707564) (lf 16577650887) (lf 16577650887)) (node (lf 16712114419) (lf 107756703105032) (lf 16712114419) (lf 16712114419))) (node (node (lf 19059408916) (lf 1116999919636250640) (lf 19059408916) (lf 19059408916)) (node (lf 1564861) (lf 7379508356586416799760) (lf 1564861) (lf 1564861)) (node (lf 827459) (lf 8265006135112823734324) (lf 827459) (lf 827459)) (node (lf 141303956283625) (lf 747674507715854348) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 8486322021408760414342) (lf 900827139401121836) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12027664485213765386246) (lf 819750793317302302) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 66528037642341) (lf 8265096218100487585864) (lf 66528037642341) (lf 66528037642341)) (node (lf 3260681) (lf 114354578456596) (lf 3260681) (lf 3260681)))) (node (node (node (lf 4630814725) (lf 3195205) (lf 127555160834104) (lf 4630814725)) (node (lf 131403519221927) (lf 900825489529700416) (lf 131403519221927) (lf 131403519221927)) (node (lf 7583965201) (lf 7822284270745919422504) (lf 7583965201) (lf 7583965201)) (node (lf 1657386792662171752) (lf 114361021718608) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 9731956875) (lf 3375481) (lf 9076843033735778336848) (lf 9731956875)) (node (lf 93091568025198314593222676) (lf 1144050653250650179) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 2040033) (lf 7084360467899201519662) (lf 2040033) (lf 2040033)) (node (lf 66528440377399) (lf 114361021104136) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 1368227) (lf 105557411520542) (lf 1368227) (lf 1368227)) (node (lf 499765) (lf 7896071233846752313360) (lf 499765) (lf 499765)) (node (lf 1925283) (lf 9371954894725486215220) (lf 1925283) (lf 1925283)) (node (lf 134156258083004) (lf 936825693676175372) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 10920940896786378424328) (lf 810743601377476654) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 57729259986953) (lf 1116991671687872542) (lf 57729259986953) (lf 57729259986953)) (node (lf 136904835899561) (lf 9371954912317672259668) (lf 136904835899561) (lf 136904835899561)) (node (lf 3277079) (lf 107756703383574) (lf 3277079) (lf 3277079)))) (node (node (node (lf 11208351879) (lf 3539277) (lf 140751448440912) (lf 11208351879)) (node (lf 97318524526737) (lf 1080969474624847936) (lf 97318524526737) (lf 97318524526737)) (node (lf 7718215763) (lf 6641611587432091074604) (lf 7718215763) (lf 7718215763)) (node (lf 132507057856689) (lf 1062957274601717828) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 9731956877) (lf 89619861585936) (lf 9731956877) (lf 9731956877)) (node (lf 65424633258007) (lf 6641584550441164013584) (lf 65424633258007) (lf 65424633258007)) (node (lf 1728667) (lf 7896071250339426730030) (lf 1728667) (lf 1728667)) (node (lf 140204444672183) (lf 936857579513495560) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 125905692598437) (lf 136352529055774) (lf 125905692598437) (lf 125905692598437)) (node (lf 175926223011896) (lf 8855401004873196158992) (lf 175926223011896) (lf 175926223011896)) (node (lf 15638241477) (lf 9371846809433940754486) (lf 15638241477) (lf 15638241477)) (node (lf 17249067257) (lf 1153055654421626892) (lf 17249067257) (lf 17249067257))) (node (node (lf 90068884478223274941366282) (lf 1008913530592428078) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 128107132035269) (lf 954873077803057182) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906726091) (lf 90170355646472) (lf 15906726091) (lf 15906726091)) (node (lf 3195173) (lf 1153012775078117412) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 548871) (lf 3277107) (lf 8707800041680603316260) (lf 548871)) (node (lf 130303739125925) (lf 1008905279020490804) (lf 130303739125925) (lf 130303739125925)) (node (lf 1495239061718728716) (lf 1144050653250650142) (lf 1495239061718728716) (lf 1495239061718728716)) (node (lf 62129856897071) (lf 140747891376140) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1140957195) (lf 3490145) (lf 1062977062656868408) (lf 1140957195)) (node (lf 8855234388183685070992) (lf 1008922871206674499) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 16443482325) (lf 7896026213243641315372) (lf 16443482325) (lf 16443482325)) (node (lf 16577880275) (lf 96766418583560) (lf 16577880275) (lf 16577880275))) (node (node (lf 47830836371475) (lf 963849490866135056) (lf 47830836371475) (lf 47830836371475)) (node (lf 35737953542185) (lf 6641611572038928285712) (lf 35737953542185) (lf 35737953542185)) (node (lf 23623114846) (lf 9150666020136072118318) (lf 23623114846) (lf 23623114846)) (node (lf 1693419988264583272) (lf 1098955282677137420) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 100617059377319) (lf 783720896249823267) (lf 100617059377319) (lf 100617059377319)) (node (lf 5704851525) (lf 783720896249823262) (lf 5704851525) (lf 5704851525)) (node (lf 16577798375) (lf 9150539929242110165056) (lf 16577798375) (lf 16577798375)) (node (lf 3219847) (lf 140747018272782) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1597587) (lf 3391803) (lf 140748628885542) (lf 1597587)) (node (lf 25841409253391) (lf 1008906378532012067) (lf 25841409253391) (lf 25841409253391)) (node (lf 1071978771065159878) (lf 9371729708147047514152) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 140203773485231) (lf 1044925283906158628) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 94567664820356) (lf 3375473) (lf 1153049061109858372) (lf 94567664820356)) (node (lf 8929043885775664726162) (lf 1080987063388209219) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16711868629) (lf 9371900847131911159852) (lf 16711868629) (lf 16711868629)) (node (lf 16712114405) (lf 96768029392904) (lf 16712114405) (lf 16712114405))) (node (node (lf 157236471259158) (lf 1144021517400522768) (lf 157236471259158) (lf 157236471259158)) (node (lf 1564851) (lf 8855247882485865283600) (lf 1564851) (lf 1564851)) (node (lf 106994141370981130044981282) (lf 7896107282434980642868) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1153058410315284712) (lf 96766418944012) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 22542605918217) (lf 1008900885470511148) (lf 22542605918217) (lf 22542605918217)) (node (lf 14430052551) (lf 963865983540641822) (lf 14430052551) (lf 14430052551)) (node (lf 62129453998121) (lf 8265105225299742343240) (lf 62129453998121) (lf 62129453998121)) (node (lf 3211535) (lf 1062963868517138452) (lf 3211535) (lf 3211535)))) (node (node (node (lf 107763146522757) (lf 3211591) (lf 135251742343224) (lf 107763146522757)) (node (lf 105015105872015) (lf 954868685058244672) (lf 105015105872015) (lf 105015105872015)) (node (lf 62128917192721) (lf 9150449844055423057960) (lf 62128917192721) (lf 62128917192721)) (node (lf 1657386792527921232) (lf 134152231018612) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 11745222795) (lf 3539321) (lf 9076897076931306881104) (lf 11745222795)) (node (lf 134153036538034) (lf 783705503086919696) (lf 134153036538034) (lf 134153036538034)) (node (lf 778315) (lf 8855247898978539700270) (lf 778315) (lf 778315)) (node (lf 66528440279095) (lf 135251742343176) (lf 66528440279095) (lf 66528440279095))) (node (node (lf 29140078370853) (lf 109964249595934) (lf 29140078370853) (lf 29140078370853)) (node (lf 1581245) (lf 7822320286348798918672) (lf 1581245) (lf 1581245)) (node (lf 8929278100447367282850) (lf 7379562420672666271798) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1720444884832141406) (lf 140746884055052) (lf 1720444884832141406) (lf 1720444884832141406))) (node (node (lf 128104984289445) (lf 864786790262095907) (lf 128104984289445) (lf 128104984289445)) (node (lf 57729796874249) (lf 963870381587218462) (lf 57729796874249) (lf 57729796874249)) (node (lf 132506789159081) (lf 9371954913417183887446) (lf 132506789159081) (lf 132506789159081)) (node (lf 3391773) (lf 936856480001851414) (lf 3391773) (lf 3391773)))) (node (node (node (lf 22541129293831) (lf 3490133) (lf 1108015262517346412) (lf 22541129293831)) (node (lf 132503030849705) (lf 1116998268757762112) (lf 132503030849705) (lf 132503030849705)) (node (lf 14295916691) (lf 7895990184446622285868) (lf 14295916691) (lf 14295916691)) (node (lf 141303419314353) (lf 1062958374113345606) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 114910844559503) (lf 878294295977984016) (lf 114910844559503) (lf 114910844559503)) (node (lf 11437512781245968695318) (lf 7895963147455695224848) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 1810645) (lf 9371810776238875213870) (lf 1810645) (lf 1810645)) (node (lf 140204310421687) (lf 1044949469739221000) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 125906229502117) (lf 774711505823563816) (lf 125906229502117) (lf 125906229502117)) (node (lf 21475369016) (lf 9150593946049359642640) (lf 21475369016) (lf 21475369016)) (node (lf 15906676901) (lf 8265105215404137693238) (lf 15906676901) (lf 15906676901)) (node (lf 141304358969569) (lf 738668407972724750) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 11745452171) (lf 1116988376039227438) (lf 11745452171) (lf 11745452171)) (node (lf 1663051) (lf 1117002666804314142) (lf 1663051) (lf 1663051)) (node (lf 7584194667) (lf 10402332680) (lf 7584194667) (lf 7584194667)) (node (lf 3211559) (lf 936845490522816548) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1106053) (lf 3506485) (lf 1153035864822644772) (lf 1106053)) (node (lf 130304007577765) (lf 1144013272338382900) (lf 130304007577765) (lf 130304007577765)) (node (lf 14027415751) (lf 7895981175048344272936) (lf 14027415751) (lf 14027415751)) (node (lf 13503521126143666995246) (lf 1044920335231418382) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 139277) (lf 3195235) (lf 140753326932024) (lf 139277)) (node (lf 1466419) (lf 1144030862041055299) (lf 1466419) (lf 1466419)) (node (lf 65426781003799) (lf 9371765739143089799212) (lf 65426781003799) (lf 65426781003799)) (node (lf 2007157) (lf 140746883694600) (lf 2007157) (lf 2007157))) (node (node (lf 47832446984199) (lf 1008895936393117712) (lf 47832446984199) (lf 47832446984199)) (node (lf 11511056563710617616424) (lf 7822203192758487072784) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 17248821469) (lf 7379517383576880857140) (lf 17248821469) (lf 17248821469)) (node (lf 1693419988264484920) (lf 792723703766220812) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 127005875314855) (lf 878300894926897196) (lf 127005875314855) (lf 127005875314855)) (node (lf 97926681115941660810297348) (lf 900814488306286622) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040911047) (lf 9150548936441364922432) (lf 16040911047) (lf 16040911047)) (node (lf 3326211) (lf 9076861011850404134926) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1409359877) (lf 3350935) (lf 8707800042780114944038) (lf 1409359877)) (node (lf 1360112928808026126) (lf 1080963973643681827) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 1071978771065127054) (lf 9371756729744811786280) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 16040911023) (lf 91269867438118) (lf 16040911023) (lf 16040911023))) (node (node (lf 17043571204103) (lf 3539313) (lf 8560226107782356140102) (lf 17043571204103)) (node (lf 31339638464533) (lf 1117015865977405536) (lf 31339638464533) (lf 31339638464533)) (node (lf 1761481) (lf 9371909854331165917228) (lf 1761481) (lf 1761481)) (node (lf 136905641074869) (lf 140748494503944) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1843393) (lf 107213926793246) (lf 1843393) (lf 1843393)) (node (lf 1466523) (lf 7379517363785671557136) (lf 1466523) (lf 1466523)) (node (lf 1876163) (lf 9371846808334429126708) (lf 1876163) (lf 1876163)) (node (lf 17248985325) (lf 1044931879969292300) (lf 17248985325) (lf 17248985325))) (node (node (lf 57727112241161) (lf 1080971124496269356) (lf 57727112241161) (lf 57727112241161)) (node (lf 15503777927) (lf 1144009971319816222) (lf 15503777927) (lf 15503777927)) (node (lf 108807751488355205487591464) (lf 9371954905720602493000) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3457297) (lf 140753326931988) (lf 3457297) (lf 3457297)))) (node (node (node (lf 2617319431) (lf 3342663) (lf 1044942877501489220) (lf 2617319431)) (node (lf 7010555477762724118670) (lf 963875884313002048) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 16175079633) (lf 9150485872852442087464) (lf 16175079633) (lf 16175079633)) (node (lf 132507192107185) (lf 108859906113592) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 9346855575561) (lf 3359103) (lf 1153052362060709992) (lf 9346855575561)) (node (lf 1499191) (lf 900799095143383056) (lf 1499191) (lf 1499191)) (node (lf 1827037) (lf 7822239238048180518958) (lf 1827037) (lf 1827037)) (node (lf 69826975031351) (lf 114354578456584) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 29140078338053) (lf 117660831105054) (lf 29140078338053) (lf 29140078338053)) (node (lf 12953575607) (lf 9150485859658302554128) (lf 12953575607) (lf 12953575607)) (node (lf 7047258149) (lf 8855301946572114755638) (lf 7047258149) (lf 7047258149)) (node (lf 141304358887647) (lf 8707800028486463782924) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 127555161366694) (lf 900827139535339566) (lf 127555161366694) (lf 127555161366694)) (node (lf 12101532530700077006856) (lf 1144014369366392862) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 8855486620552901755048) (lf 9372026976508780085344) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3522845) (lf 140751447654422) (lf 3522845) (lf 3522845)))) (node (node (node (lf 9740205138888510980100) (lf 3424599) (lf 140753998577782) (lf 9740205138888510980100)) (node (lf 106114751766697) (lf 1144019866924638272) (lf 106114751766697) (lf 106114751766697)) (node (lf 8929188018558074372242) (lf 9371729710346070769708) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9445818464107210014896) (lf 140751448268880) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 14027202705) (lf 783705503086960656) (lf 14027202705) (lf 14027202705)) (node (lf 135802505322663) (lf 9371702673355143708688) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510338079) (lf 9371846805035894243374) (lf 6510338079) (lf 6510338079)) (node (lf 140204310192311) (lf 1108013059601661960) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 8412526040113757855906) (lf 878297596123529256) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 17248559293) (lf 9372062961325334003728) (lf 17248559293) (lf 17248559293)) (node (lf 1892455) (lf 9371954895824997842998) (lf 1892455) (lf 1892455)) (node (lf 141304358772929) (lf 792724803412082702) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 1417261) (lf 1144021519413788718) (lf 1417261) (lf 1417261)) (node (lf 1663115) (lf 1080980466318344222) (lf 1663115) (lf 1663115)) (node (lf 16175177963) (lf 127553751547912) (lf 16175177963) (lf 16175177963)) (node (lf 3326247) (lf 1098975077108449316) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1597573) (lf 3424567) (lf 96768163774502) (lf 1597573)) (node (lf 130303739076749) (lf 864791194952532022) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027382927) (lf 6641611585233067819048) (lf 14027382927) (lf 14027382927)) (node (lf 132507192090799) (lf 11812429844) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 368653) (lf 3178857) (lf 7674737355146901635140) (lf 368653)) (node (lf 7717969971) (lf 1008923977362178134) (lf 7717969971) (lf 7717969971)) (node (lf 12617996332616565440534) (lf 8265006130714777223212) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 66528306044981) (lf 1044913185854963720) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 1269899) (lf 1080953530431176720) (lf 1269899) (lf 1269899)) (node (lf 499755) (lf 9150368766067990708240) (lf 499755) (lf 499755)) (node (lf 2105569) (lf 9371765743541136310324) (lf 2105569) (lf 2105569)) (node (lf 16712130805) (lf 7674584201973245181964) (lf 16712130805) (lf 16712130805))) (node (node (lf 127005875298439) (lf 864785690750451747) (lf 127005875298439) (lf 127005875298439)) (node (lf 8412670170696942895236) (lf 1080958476085461022) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15503777959) (lf 9371954901322555981888) (lf 15503777959) (lf 15503777959)) (node (lf 3547567) (lf 936838887815544852) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483134469) (lf 3473729) (lf 1153056755678101542) (lf 2483134469)) (node (lf 97318524510375) (lf 1144014371850010678) (lf 97318524510375) (lf 97318524510375)) (node (lf 7583965257) (lf 8264961092519480180776) (lf 7583965257) (lf 7583965257)) (node (lf 62129856946281) (lf 11812167736) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 25840603750407) (lf 3211639) (lf 1153049061244076102) (lf 25840603750407)) (node (lf 93089501971846011145191444) (lf 1144037463741677664) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1843413) (lf 9150666019036560490540) (lf 1843413) (lf 1843413)) (node (lf 9150688575524852891828) (lf 140748628738056) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 319523) (lf 98960543219742) (lf 319523) (lf 319523)) (node (lf 4362575925) (lf 9150404794865009737744) (lf 4362575925) (lf 4362575925)) (node (lf 1892547) (lf 9150548929844295155764) (lf 1892547) (lf 1892547)) (node (lf 140753864851676) (lf 1107982274752593932) (lf 140753864851676) (lf 140753864851676))) (node (node (lf 57728185999369) (lf 1144008871808172067) (lf 57728185999369) (lf 57728185999369)) (node (lf 57729259987013) (lf 954862082686615582) (lf 57729259987013) (lf 57729259987013)) (node (lf 136904835915945) (lf 8265105231896812109908) (lf 136904835915945) (lf 136904835915945)) (node (lf 3277077) (lf 11811618838) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4764852231) (lf 3375437) (lf 1044949474571255888) (lf 4764852231)) (node (lf 8781505959783715618958) (lf 1008911880586788928) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 132506252353681) (lf 8855446054063609479208) (lf 132506252353681) (lf 132506252353681)) (node (lf 141303419363505) (lf 129752774836280) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1224988445433233416) (lf 3473791) (lf 1153055660864077932) (lf 1224988445433233416)) (node (lf 65424767508519) (lf 1080943082922557456) (lf 65424767508519) (lf 65424767508519)) (node (lf 1827027) (lf 9150404811357684154414) (lf 1827027) (lf 1827027)) (node (lf 136905775538391) (lf 936856480001851400) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 88255274414891845003001860) (lf 123158389325854) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 17114325175) (lf 8855391997673941401616) (lf 17114325175) (lf 17114325175)) (node (lf 7852564517) (lf 7896107283534492270646) (lf 7852564517) (lf 7852564517)) (node (lf 1153061708850118846) (lf 1153035863212032012) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 3020251147) (lf 963877534318641198) (lf 3020251147) (lf 3020251147)) (node (lf 14027399367) (lf 1008911876090232862) (lf 14027399367) (lf 14027399367)) (node (lf 7449976939) (lf 11812429947) (lf 7449976939) (lf 7449976939)) (node (lf 3473695) (lf 747687701855387684) (lf 3473695) (lf 3473695)))) (node (node (node (lf 9740205152083120300036) (lf 3440987) (lf 140750642249784) (lf 9740205152083120300036)) (node (lf 132504104607917) (lf 1080973872671359048) (lf 132504104607917) (lf 132504104607917)) (node (lf 1531287650685304900) (lf 7822230229749414133804) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 9445818463007429755056) (lf 140753058881640) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 115460667555987) (lf 810737552788455440) (lf 115460667555987) (lf 115460667555987)) (node (lf 135252212596902) (lf 7084324422609508073488) (lf 135252212596902) (lf 135252212596902)) (node (lf 1843423) (lf 9371900848231422787630) (lf 1843423) (lf 1843423)) (node (lf 9372063017957968232630) (lf 140753461166088) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 1368103) (lf 1008898681950502947) (lf 1368103) (lf 1368103)) (node (lf 565315) (lf 819747494782369822) (lf 565315) (lf 565315)) (node (lf 7047274535) (lf 7896107289032050409536) (lf 7047274535) (lf 7047274535)) (node (lf 17248952545) (lf 936845489046421518) (lf 17248952545) (lf 17248952545))) (node (node (lf 11068316684945203691532) (lf 864790088998453300) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 7315480645) (lf 1080981565829988382) (lf 7315480645) (lf 7315480645)) (node (lf 132507057823917) (lf 698136016963354636) (lf 132507057823917) (lf 132507057823917)) (node (lf 3391789) (lf 1044925280483213348) (lf 3391789) (lf 3391789)))))) (node (node (node (node (node (lf 90117) (lf 3457327) (lf 7674737337554715590692) (lf 90117)) (node (lf 97318390292621) (lf 963869282075697204) (lf 97318390292621) (lf 97318390292621)) (node (lf 7315529741) (lf 1144037459110920222) (lf 7315529741) (lf 7315529741)) (node (lf 69826572574827) (lf 936833944040112140) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 13624270987) (lf 3408225) (lf 1098992666072973368) (lf 13624270987)) (node (lf 132504104607889) (lf 1144024269602144328) (lf 132504104607889) (lf 132504104607889)) (node (lf 14295916741) (lf 9371756731943835041836) (lf 14295916741) (lf 14295916741)) (node (lf 16577896691) (lf 140753998143606) (lf 16577896691) (lf 16577896691))) (node (node (lf 5704687637) (lf 900799095143686160) (lf 5704687637) (lf 5704687637)) (node (lf 35737953558569) (lf 8855211853688846254096) (lf 35737953558569) (lf 35737953558569)) (node (lf 1843297) (lf 8855446057362144362542) (lf 1843297) (lf 1843297)) (node (lf 66528440393785) (lf 96766418649100) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 88859811084653856798556166) (lf 1080971124227833896) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1630403) (lf 1080956277062172702) (lf 1630403) (lf 1630403)) (node (lf 7986798631) (lf 7896161332227578953792) (lf 7986798631) (lf 7986798631)) (node (lf 3162371) (lf 140749300678670) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1204363) (lf 3309881) (lf 140749300875302) (lf 1204363)) (node (lf 8707709974640019669132) (lf 954863182198366262) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14966907023) (lf 8264925063722461151272) (lf 14966907023) (lf 14966907023)) (node (lf 140203907735727) (lf 747687708499165220) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 774698310208405636) (lf 3285391) (lf 9076734940747651481668) (lf 774698310208405636)) (node (lf 12282388627) (lf 1144031966183538774) (lf 12282388627) (lf 12282388627)) (node (lf 1108007568553951430) (lf 8265042159511796252716) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 136905641320629) (lf 114354578178056) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 19059408908) (lf 1143993478645309456) (lf 19059408908) (lf 19059408908)) (node (lf 1548467) (lf 7822230214356251344912) (lf 1548467) (lf 1548467)) (node (lf 843843) (lf 8855301945472603127860) (lf 843843) (lf 843843)) (node (lf 17249018101) (lf 7674593209172499939340) (lf 17249018101) (lf 17249018101))) (node (node (lf 8486322024707295297670) (lf 954857689941966892) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12027736542807803314182) (lf 864786790262095902) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 57731139051561) (lf 8855392028460266979400) (lf 57731139051561) (lf 57731139051561)) (node (lf 3293449) (lf 127550328602644) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11074117765) (lf 3260741) (lf 129754184122424) (lf 11074117765)) (node (lf 131403519221903) (lf 900825483422752832) (lf 131403519221903) (lf 131403519221903)) (node (lf 62128917192777) (lf 7896071247040891846696) (lf 62128917192777) (lf 62128917192777)) (node (lf 13577312605488510992464) (lf 127555161251944) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 96216999387271) (lf 3424633) (lf 1153049061915164752) (lf 96216999387271)) (node (lf 134702322573477) (lf 1144050657881211000) (lf 134702322573477) (lf 134702322573477)) (node (lf 2040009) (lf 7379508373079091216430) (lf 2040009) (lf 2040009)) (node (lf 69827109511255) (lf 127555160834056) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1400995) (lf 105557613084702) (lf 1400995) (lf 1400995)) (node (lf 499757) (lf 8855301925681393827856) (lf 499757) (lf 499757)) (node (lf 1990851) (lf 9150666023434607001652) (lf 1990851) (lf 1990851)) (node (lf 2089087) (lf 1044912086343680012) (lf 2089087) (lf 2089087))) (node (node (lf 97318121824421) (lf 878300895061114926) (lf 97318121824421) (lf 97318121824421)) (node (lf 57729796874309) (lf 1144013269854748702) (lf 57729796874309) (lf 57729796874309)) (node (lf 128108474212521) (lf 9372062998708729348180) (lf 128108474212521) (lf 128108474212521)) (node (lf 3293463) (lf 108856349229078) (lf 3293463) (lf 3293463)))) (node (node (node (lf 13355835527) (lf 3375445) (lf 1071984266475061352) (lf 13355835527)) (node (lf 132503030849709) (lf 1080969471201927232) (lf 132503030849709) (lf 132503030849709)) (node (lf 7718232147) (lf 6715398563727063498796) (lf 7718232147) (lf 7718232147)) (node (lf 141303419347121) (lf 140750642962500) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 97316511015053) (lf 79169333739536) (lf 97316511015053) (lf 97316511015053)) (node (lf 65424633159703) (lf 6715371526736136437776) (lf 65424633159703) (lf 65424633159703)) (node (lf 1663131) (lf 8265006131814288850990) (lf 1663131) (lf 1663131)) (node (lf 136905775440087) (lf 1044943972181000200) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 99517145063557) (lf 139646432731166) (lf 99517145063557) (lf 99517145063557)) (node (lf 175926223011896) (lf 9150548910053085855760) (lf 175926223011896) (lf 175926223011896)) (node (lf 15638241445) (lf 8265096208204882935862) (lf 15638241445) (lf 15638241445)) (node (lf 17249067249) (lf 1153056753933271052) (lf 17249067249) (lf 17249067249))) (node (node (lf 11745468587) (lf 1080959579020197934) (lf 11745468587) (lf 11745468587)) (node (lf 15638012101) (lf 963880277192015902) (lf 15638012101) (lf 15638012101)) (node (lf 16040943819) (lf 91269867290632) (lf 16040943819) (lf 16040943819)) (node (lf 3260709) (lf 96768029556772) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 286739) (lf 3375413) (lf 8781587017975575740452) (lf 286739)) (node (lf 130303739125901) (lf 1008913530995081268) (lf 130303739125901) (lf 130303739125901)) (node (lf 1495254455284219916) (lf 6641602578033813061672) (lf 1495254455284219916) (lf 1495254455284219916)) (node (lf 69826572574767) (lf 747682759824424974) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 3020005387) (lf 3514795) (lf 1071984262045827128) (lf 3020005387)) (node (lf 8855301943827497320592) (lf 1008922877850550356) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 16443416773) (lf 8264961094718503436332) (lf 16443416773) (lf 16443416773)) (node (lf 16577880243) (lf 76969572139016) (lf 16577880243) (lf 16577880243))) (node (node (lf 30238650327047) (lf 963859940119330832) (lf 30238650327047) (lf 30238650327047)) (node (lf 66524816023605) (lf 6715398548333900709904) (lf 66524816023605) (lf 66524816023605)) (node (lf 193520556818512) (lf 9372026949020989390894) (lf 193520556818512) (lf 193520556818512)) (node (lf 13872496543863466164280) (lf 140746883760140) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 96218610196615) (lf 783720904101576748) (lf 96218610196615) (lf 96218610196615)) (node (lf 6778691653) (lf 810742494416699422) (lf 6778691653) (lf 6778691653)) (node (lf 15638257863) (lf 9371900858127027437632) (lf 15638257863) (lf 15638257863)) (node (lf 3227907) (lf 9076680867865308987406) (lf 3227907) (lf 3227907)))) (node (node (node (lf 7158066364012550996100) (lf 3473723) (lf 8560172046994641551398) (lf 7158066364012550996100)) (node (lf 61026049810471) (lf 1008906383028650038) (lf 61026049810471) (lf 61026049810471)) (node (lf 999913480043151502) (lf 8264952085320225423400) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 16040943791) (lf 1062939682415673380) (lf 16040943791) (lf 16040943791))) (node (node (lf 1171471) (lf 3408241) (lf 9076861041537218084932) (lf 1171471)) (node (lf 1482805) (lf 1080987068958376032) (lf 1482805) (lf 1482805)) (node (lf 1761493) (lf 8265105209906579554348) (lf 1761493) (lf 1761493)) (node (lf 16712114389) (lf 90163711868936) (lf 16712114389) (lf 16712114389))) (node (node (lf 157236471259150) (lf 92369915805726) (lf 157236471259150) (lf 157236471259150)) (node (lf 1564843) (lf 9150395787665754980368) (lf 1564843) (lf 1564843)) (node (lf 1892581) (lf 8265042163909842763828) (lf 1892581) (lf 1892581)) (node (lf 1040507) (lf 882802293383659532) (lf 1040507) (lf 1040507))) (node (node (lf 57727112241189) (lf 1008900880973979692) (lf 57727112241189) (lf 57727112241189)) (node (lf 15503794375) (lf 1008901980485435422) (lf 15503794375) (lf 15503794375)) (node (lf 66527500509225) (lf 9371909869724328706120) (lf 66527500509225) (lf 66527500509225)) (node (lf 3244303) (lf 140751447654420) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1105927) (lf 3227975) (lf 17181311032) (lf 1105927)) (node (lf 131404458746023) (lf 954868679756505152) (lf 131404458746023) (lf 131404458746023)) (node (lf 15101206729) (lf 9371810772940340330536) (lf 15101206729) (lf 15101206729)) (node (lf 132507192107241) (lf 135251742646390) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 11745222791) (lf 3187075) (lf 1153055658985029712) (lf 11745222791)) (node (lf 134152566751396) (lf 810727101253795856) (lf 134152566751396) (lf 134152566751396)) (node (lf 1007711) (lf 9150395804158429397038) (lf 1007711) (lf 1007711)) (node (lf 66528440148023) (lf 17181310984) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 24741763391493) (lf 116553870237726) (lf 24741763391493) (lf 24741763391493)) (node (lf 12685058221) (lf 7896107262643771342864) (lf 12685058221) (lf 12685058221)) (node (lf 1876069) (lf 7822284278442500816950) (lf 1876069) (lf 1876069)) (node (lf 1720444884832075870) (lf 7674728317161321299980) (lf 1720444884832075870) (lf 1720444884832075870))) (node (node (lf 96768366002340) (lf 864786796906020910) (lf 96768366002340) (lf 96768366002340)) (node (lf 12101532530700077023300) (lf 1008906378532012062) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 136904835670185) (lf 9150666042126304673878) (lf 136904835670185) (lf 136904835670185)) (node (lf 3440925) (lf 1044942872669356054) (lf 3440925) (lf 3440925)))) (node (node (node (lf 22541129293829) (lf 3539285) (lf 140753327489132) (lf 22541129293829)) (node (lf 106114751783057) (lf 1116999922857476160) (lf 106114751783057) (lf 106114751783057)) (node (lf 16309215443) (lf 8264925065921484406828) (lf 16309215443) (lf 16309215443)) (node (lf 132506789224625) (lf 140750777180230) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 11879456909) (lf 774708755769425936) (lf 11879456909) (lf 11879456909)) (node (lf 11437512781245968597014) (lf 8264898028930557345808) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 1826911) (lf 7896107279136445759534) (lf 1826911) (lf 1826911)) (node (lf 135805995245751) (lf 1062963868517138440) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 125905692565637) (lf 878296496611885096) (lf 125905692565637) (lf 125905692565637)) (node (lf 12953575601) (lf 9371954874934276915216) (lf 12953575601) (lf 12953575601)) (node (lf 16443547845) (lf 8855401025763917086774) (lf 16443547845) (lf 16443547845)) (node (lf 141304358969537) (lf 7231862345302922264590) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 15772016811) (lf 1116999921649516590) (lf 15772016811) (lf 15772016811)) (node (lf 876619) (lf 1144024264971190302) (lf 876619) (lf 876619)) (node (lf 7584194661) (lf 107762541953032) (lf 7584194661) (lf 7584194661)) (node (lf 3227943) (lf 1044931881579905060) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1138821) (lf 3522869) (lf 1153049058962374692) (lf 1138821)) (node (lf 103915728511117) (lf 1144013269854871604) (lf 103915728511117) (lf 103915728511117)) (node (lf 16040730827) (lf 8264916056523206393896) (lf 16040730827) (lf 16040730827)) (node (lf 13503584176538450182190) (lf 1062934733740933134) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 3020038157) (lf 3228003) (lf 140753461166136) (lf 3020038157)) (node (lf 3691421747) (lf 1144030866671910996) (lf 3691421747) (lf 3691421747)) (node (lf 65427317907479) (lf 7379562415175108132908) (lf 65427317907479) (lf 65427317907479)) (node (lf 66528306159701) (lf 738668406630367240) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 10256632915856606773254) (lf 1008885487811190800) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 11511308765289750364200) (lf 7895990169053459496976) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 1843421) (lf 7896026217641687826484) (lf 1843421) (lf 1843421)) (node (lf 1693419988130267192) (lf 738667308461096972) (lf 1693419988130267192) (lf 1693419988130267192))) (node (node (lf 127004935774343) (lf 819749693805658147) (lf 127004935774343) (lf 127004935774343)) (node (lf 1026937276696404162) (lf 954857684640038942) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16040911015) (lf 9371909865326282195008) (lf 16040911015) (lf 16040911015)) (node (lf 3449251) (lf 1153056754067488782) (lf 3449251) (lf 3449251)))) (node (node (node (lf 2483101701) (lf 3375425) (lf 1153035864956862502) (lf 2483101701)) (node (lf 1360147563759878182) (lf 1080971125167358006) (lf 1360147563759878182) (lf 1360147563759878182)) (node (lf 1071978770662473870) (lf 7084369471799921393704) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 17114718383) (lf 1044926383417786406) (lf 17114718383) (lf 17114718383))) (node (node (lf 25839664226311) (lf 3391859) (lf 8707800060372300988486) (lf 25839664226311)) (node (lf 64325255864357) (lf 1144037459110920227) (lf 64325255864357) (lf 64325255864357)) (node (lf 2040023) (lf 8855446056262632734764) (lf 2040023) (lf 2040023)) (node (lf 16443547861) (lf 96768163627016) (lf 16443547861) (lf 16443547861))) (node (node (lf 15101075601) (lf 95668450738206) (lf 15101075601) (lf 15101075601)) (node (lf 1400987) (lf 7896026197850478526480) (lf 1400987) (lf 1400987)) (node (lf 1876131) (lf 8265096207105371308084) (lf 1876131) (lf 1876131)) (node (lf 17248985309) (lf 1062946278478807052) (lf 17248985309) (lf 17248985309))) (node (node (lf 31338833158153) (lf 1116987273641295907) (lf 31338833158153) (lf 31338833158153)) (node (lf 8486466154191170060422) (lf 819754091852234782) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136905372803303) (lf 9150666034429723279432) (lf 136905372803303) (lf 136905372803303)) (node (lf 3522833) (lf 96768029392918) (lf 3522833) (lf 3522833)))) (node (node (node (lf 4764803079) (lf 3375433) (lf 140750643134532) (lf 4764803079)) (node (lf 8781505959783715651750) (lf 963875879145463872) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 15101206673) (lf 9371846801737359360040) (lf 15101206673) (lf 15101206673)) (node (lf 141303419363561) (lf 114359611818040) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 44531361898509) (lf 3383707) (lf 1153056760107286632) (lf 44531361898509)) (node (lf 31339772796967) (lf 954842291477135376) (lf 31339772796967) (lf 31339772796967)) (node (lf 1810643) (lf 7896026214343152943150) (lf 1810643) (lf 1810643)) (node (lf 113039213253971786519593014) (lf 127550328602632) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 55528894341157) (lf 123151745048606) (lf 55528894341157) (lf 55528894341157)) (node (lf 12953575599) (lf 9371846788543219826704) (lf 12953575599) (lf 12953575599)) (node (lf 7315693637) (lf 9150449851752004452406) (lf 7315693637) (lf 7315693637)) (node (lf 141304358887615) (lf 8781587004781436207116) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 127555161366692) (lf 954858789453594670) (lf 127555161366692) (lf 127555161366692)) (node (lf 114912455614661) (lf 900825483422728222) (lf 114912455614661) (lf 114912455614661)) (node (lf 9150634525732254580904) (lf 9372063005305799114848) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3359007) (lf 140753058463766) (lf 3359007) (lf 3359007)))) (node (node (node (lf 79791760605864921497911300) (lf 3539287) (lf 891820483057057848) (lf 79791760605864921497911300)) (node (lf 97318390276241) (lf 1144021520621748288) (lf 97318390276241) (lf 97318390276241)) (node (lf 1744981) (lf 6715425585324827770924) (lf 1744981) (lf 1744981)) (node (lf 8892402629997261095088) (lf 140751448006736) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 936845489248256140) (lf 783715955024183312) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 104465887019174) (lf 6420241635954756255760) (lf 104465887019174) (lf 104465887019174)) (node (lf 8523604055) (lf 7896161322331974303790) (lf 8523604055) (lf 8523604055)) (node (lf 135805189939383) (lf 140753058463752) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 8412490009117514285188) (lf 864783498371137576) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 17248559281) (lf 774711497837576222) (lf 17248559281) (lf 17248559281)) (node (lf 7449944167) (lf 9150666024534118629430) (lf 7449944167) (lf 7449944167)) (node (lf 17249018097) (lf 747675607227482126) (lf 17249018097) (lf 17249018097))) (node (node (lf 24741897609229) (lf 819754099167117364) (lf 24741897609229) (lf 24741897609229)) (node (lf 15772246155) (lf 1117009263874179102) (lf 15772246155) (lf 15772246155)) (node (lf 132507057873069) (lf 129752774836232) (lf 132507057873069) (lf 132507057873069)) (node (lf 3457321) (lf 1107982276363206692) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 1138823) (lf 3473719) (lf 936845490657034278) (lf 1138823)) (node (lf 6936768500368374268044) (lf 864791188510081078) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 16040730767) (lf 6715398561528040243240) (lf 16040730767) (lf 16040730767)) (node (lf 140203907735783) (lf 10402332692) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 95117487743115) (lf 3211625) (lf 8560181070686570725444) (lf 95117487743115)) (node (lf 92487031301390908245950482) (lf 1080981571400237142) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12618104422856248672278) (lf 8855301941074556616748) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 66528305913909) (lf 140747017928712) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 4093812749) (lf 1080943082922860560) (lf 4093812749) (lf 4093812749)) (node (lf 1007677) (lf 9371729694952907980816) (lf 1007677) (lf 1007677)) (node (lf 17248821457) (lf 7379562419573154644020) (lf 17248821457) (lf 17248821457)) (node (lf 141303956300009) (lf 9076536751577721241612) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 6715398561535624495238) (lf 864785697394393132) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1026937276495052932) (lf 1116987273641295902) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 9076870068535266164902) (lf 9150666030031676768320) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3383707) (lf 91263223513108) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4630618117) (lf 3506497) (lf 107763951239224) (lf 4630618117)) (node (lf 131403519221931) (lf 1144014369366499382) (lf 131403519221931) (lf 131403519221931)) (node (lf 5436416017) (lf 9150404808059149271080) (lf 5436416017) (lf 5436416017)) (node (lf 62129856946257) (lf 107763951951940) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 9961376916589078724614) (lf 3252619) (lf 9076861042636729712710) (lf 9961376916589078724614)) (node (lf 93091568025198314593337380) (lf 1117024662070427760) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1745097) (lf 9372026947921477763116) (lf 1745097) (lf 1745097)) (node (lf 2023543) (lf 11811618824) (lf 2023543) (lf 2023543))) (node (node (lf 352291) (lf 100066497314846) (lf 352291) (lf 352291)) (node (lf 4362575917) (lf 9371765723749927010320) (lf 4362575917) (lf 4362575917)) (node (lf 1892515) (lf 9371909858729212428340) (lf 1892515) (lf 1892515)) (node (lf 140753864851644) (lf 140749300662284) (lf 140753864851644) (lf 140753864851644))) (node (node (lf 10920724715757726105608) (lf 1144008874291871788) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 40136939708425) (lf 963869282075574302) (lf 40136939708425) (lf 40136939708425)) (node (lf 128108608430249) (lf 8855401042256591503444) (lf 128108608430249) (lf 128108608430249)) (node (lf 3326229) (lf 114361021104150) (lf 3326229) (lf 3326229)))) (node (node (node (lf 2617434119) (lf 3391821) (lf 1062963873080770640) (lf 2617434119)) (node (lf 8781505959233624260750) (lf 1008911876090257472) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1080987069898621072) (lf 9150593959243499175976) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 132507191877809) (lf 134150821412920) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1225023080250851340) (lf 3506559) (lf 1153056760375722092) (lf 1225023080250851340)) (node (lf 65424767508503) (lf 1116971880478392336) (lf 65424767508503) (lf 65424767508503)) (node (lf 1827019) (lf 9371765740242601426990) (lf 1827019) (lf 1827019)) (node (lf 136905775538359) (lf 1044942872669356040) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 88255274414894044026257412) (lf 131948912074782) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 17114325167) (lf 9150539902853831098384) (lf 17114325167) (lf 17114325167)) (node (lf 6778560549) (lf 8265042165009354391606) (lf 6778560549) (lf 6778560549)) (node (lf 1153061708849987774) (lf 1153049057351761932) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 7181017131) (lf 1008901980485435427) (lf 7181017131) (lf 7181017131)) (node (lf 128107132035271) (lf 1080969471201902622) (lf 128107132035271) (lf 128107132035271)) (node (lf 7449960523) (lf 129752774959212) (lf 7449960523) (lf 7449960523)) (node (lf 3490079) (lf 7231871364596804927524) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1006739467) (lf 3490139) (lf 1044943972181000248) (lf 1006739467)) (node (lf 132503030833297) (lf 1080973869248479299) (lf 132503030833297) (lf 132503030833297)) (node (lf 1531270608053633044) (lf 7896017206044386557996) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1990771) (lf 1071986464089030764) (lf 1990771) (lf 1990771))) (node (node (lf 3556941843) (lf 819744752043212816) (lf 3556941843) (lf 3556941843)) (node (lf 135252682399910) (lf 7379472327789397770256) (lf 135252682399910) (lf 135252682399910)) (node (lf 17114603743) (lf 8265105211006091182126) (lf 17114603743) (lf 17114603743)) (node (lf 9150697582724241866934) (lf 140753998102536) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 30239724216359) (lf 1008898686447255592) (lf 30239724216359) (lf 30239724216359)) (node (lf 581699) (lf 864783491727163422) (lf 581699) (lf 581699)) (node (lf 7986864231) (lf 8265042170506912530496) (lf 7986864231) (lf 7986864231)) (node (lf 17248952513) (lf 1044931880103510030) (lf 17248952513) (lf 17248952513))) (node (node (lf 11068532857727317475340) (lf 878307492533633076) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 5033730061) (lf 1117010363385823262) (lf 5033730061) (lf 5033730061)) (node (lf 16175177901) (lf 738675560435449868) (lf 16175177901) (lf 16175177901)) (node (lf 3457325) (lf 140748494667812) (lf 3457325) (lf 3457325)))))) (node (node (node (node (node (lf 155653) (lf 3506479) (lf 1153030367264423972) (lf 155653)) (node (lf 130304007577771) (lf 1008905279020367907) (lf 130304007577771) (lf 130304007577771)) (node (lf 7315431437) (lf 1117024657037197342) (lf 7315431437) (lf 7315431437)) (node (lf 62129856929839) (lf 1044920335097200652) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 7453250302387237781643) (lf 3440993) (lf 1107999865461932088) (lf 7453250302387237781643)) (node (lf 7084346957107568115856) (lf 963886874261880899) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 16443416787) (lf 7084369473998944649260) (lf 16443416787) (lf 16443416787)) (node (lf 16443662547) (lf 738667307118723080) (lf 16443662547) (lf 16443662547))) (node (node (lf 10182981059645083369476) (lf 900827137522073616) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 66524816023607) (lf 9150359758868735950864) (lf 66524816023607) (lf 66524816023607)) (node (lf 193520556818512) (lf 9150593962542034059310) (lf 193520556818512) (lf 193520556818512)) (node (lf 66528440295481) (lf 76969572204556) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 88859811120682653817520134) (lf 1144006675268616232) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1663171) (lf 1116985074618007582) (lf 1663171) (lf 1663171)) (node (lf 6912794663) (lf 8265096213702441074752) (lf 6912794663) (lf 6912794663)) (node (lf 3187075) (lf 936826793187803150) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1335435) (lf 3326265) (lf 936839987327336486) (lf 1335435)) (node (lf 8707709976289488437388) (lf 963870381587324982) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16040648847) (lf 8855220874082240544808) (lf 16040648847) (lf 16040648847)) (node (lf 16175194287) (lf 96768030367780) (lf 16175194287) (lf 16175194287))) (node (node (lf 94567664820362) (lf 3309935) (lf 1153035866970128452) (lf 94567664820362)) (node (lf 16308953267) (lf 1080987063388209187) (lf 16308953267) (lf 16308953267)) (node (lf 15101255893) (lf 9371846803936382615596) (lf 15101255893) (lf 15101255893)) (node (lf 16443662549) (lf 127550328324104) (lf 16443662549) (lf 16443662549))) (node (node (lf 156134677839884) (lf 1144003925214478352) (lf 156134677839884) (lf 156134677839884)) (node (lf 1548459) (lf 7896017190651223769104) (lf 1548459) (lf 1548459)) (node (lf 843811) (lf 9150449850652492824628) (lf 843811) (lf 843811)) (node (lf 16712114409) (lf 8560036924712169029644) (lf 16712114409) (lf 16712114409))) (node (node (lf 1384489) (lf 954870334929666092) (lf 1384489) (lf 1384489)) (node (lf 98531217821732469624815622) (lf 900815587817930782) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66528037642313) (lf 9150539933640156676168) (lf 66528037642313) (lf 66528037642313)) (node (lf 3326217) (lf 936856480001851412) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13221601413) (lf 3342661) (lf 130853695766584) (lf 13221601413)) (node (lf 96218744414351) (lf 900827140743299136) (lf 96218744414351) (lf 96218744414351)) (node (lf 53331750363153) (lf 8265006128515753967656) (lf 53331750363153) (lf 53331750363153)) (node (lf 1657386792662171728) (lf 129754184507500) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 9731956871) (lf 3449251) (lf 9076861048134287851600) (lf 9731956871)) (node (lf 103366241173668) (lf 756683904920043536) (lf 103366241173668) (lf 103366241173668)) (node (lf 1117015867253227720) (lf 7896017207143898185774) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 69827109511223) (lf 130853695766536) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1466531) (lf 107215269134366) (lf 1466531) (lf 1466531)) (node (lf 12953559221) (lf 9150449830861283524624) (lf 12953559221) (lf 12953559221)) (node (lf 1990819) (lf 9372026952319524274228) (lf 1990819) (lf 1990819)) (node (lf 14093884496544902529118) (lf 1071933684510556172) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 128104447402149) (lf 819750793317302307) (lf 128104447402149) (lf 128104447402149)) (node (lf 44535120437257) (lf 864791188308672542) (lf 44535120437257) (lf 44535120437257)) (node (lf 136905372803273) (lf 8855446079352376918102) (lf 136905372803273) (lf 136905372803273)) (node (lf 3326231) (lf 114354578456598) (lf 3326231) (lf 3326231)))) (node (node (node (lf 13356032135) (lf 3391829) (lf 1108013063494090856) (lf 13356032135)) (node (lf 106114751783081) (lf 1080971125838446656) (lf 106114751783081) (lf 106114751783081)) (node (lf 14430150867) (lf 7084333445201925619756) (lf 14430150867) (lf 14430150867)) (node (lf 132507057660081) (lf 140750642700356) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 11879456911) (lf 107212047630352) (lf 11879456911) (lf 11879456911)) (node (lf 11437233557518980268054) (lf 7379454313390888255504) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 999920077649821850) (lf 8855301942174068244526) (lf 999920077649821850) (lf 999920077649821850)) (node (lf 136905775440055) (lf 1107994367903711240) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 125906229469349) (lf 139646432993310) (lf 125906229469349) (lf 125906229469349)) (node (lf 175926223011896) (lf 9371909838938003128336) (lf 175926223011896) (lf 175926223011896)) (node (lf 16443613413) (lf 8855392018564662329398) (lf 16443613413) (lf 16443613413)) (node (lf 17249067233) (lf 96766552866830) (lf 17249067233) (lf 17249067233))) (node (node (lf 11611234443) (lf 1080971124630487086) (lf 11611234443) (lf 11611234443)) (node (lf 15638077641) (lf 1008916274136809502) (lf 15638077641) (lf 15638077641)) (node (lf 1071986469458493610) (lf 11812429832) (lf 1071986469458493610) (lf 1071986469458493610)) (node (lf 3309861) (lf 882802294994272292) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 548883) (lf 3391797) (lf 9002947946860493013028) (lf 548883)) (node (lf 103915728511141) (lf 1080971125033140276) (lf 103915728511141) (lf 103915728511141)) (node (lf 1495254454881517580) (lf 6715389554328785485864) (lf 1495254454881517580) (lf 1495254454881517580)) (node (lf 69826438324271) (lf 96767426281486) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 106507) (lf 3539297) (lf 140753058463800) (lf 106507)) (node (lf 8855301943827497287824) (lf 1080980471888609364) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 1098999269653364932) (lf 8855256905078282829868) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16309182643) (lf 891789696731021320) (lf 16309182643) (lf 16309182643))) (node (node (lf 47830836371463) (lf 963849490866397200) (lf 47830836371463) (lf 47830836371463)) (node (lf 66524279119913) (lf 7084333429808762830864) (lf 66524279119913) (lf 66524279119913)) (node (lf 23623114832) (lf 9372062977818008420398) (lf 23623114832) (lf 23623114832)) (node (lf 1693419988264583224) (lf 96766418665484) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 127005338443943) (lf 878297596391964716) (lf 127005338443943) (lf 127005338443943)) (node (lf 5704818693) (lf 819749693805658142) (lf 5704818693) (lf 5704818693)) (node (lf 15638257831) (lf 8265105220901695832128) (lf 15638257831) (lf 15638257831)) (node (lf 3260675) (lf 1153035863346249742) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1089541) (lf 3506491) (lf 1153029267886997542) (lf 1089541)) (node (lf 61026049810447) (lf 1008906378532118582) (lf 61026049810447) (lf 61026049810447)) (node (lf 1071971074081079438) (lf 8855247895680004816936) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 17114718439) (lf 140748495216676) (lf 17114718439) (lf 17114718439))) (node (node (lf 17043571204107) (lf 3457393) (lf 1153051260133146692) (lf 17043571204107)) (node (lf 31339638579237) (lf 1117015860944044067) (lf 31339638579237) (lf 31339638579237)) (node (lf 16711950551) (lf 8855401020266358947884) (lf 16711950551) (lf 16711950551)) (node (lf 16712114357) (lf 936838887815544840) (lf 16712114357) (lf 16712114357))) (node (node (lf 1581201) (lf 107213658325022) (lf 1581201) (lf 1581201)) (node (lf 1564827) (lf 9371756716550672252944) (lf 1564827) (lf 1564827)) (node (lf 1925349) (lf 8855337974269622157364) (lf 1925349) (lf 1925349)) (node (lf 1007731) (lf 891809492638416908) (lf 1007731) (lf 1007731))) (node (node (lf 31338833174537) (lf 1008913530458210348) (lf 31338833174537) (lf 31338833174537)) (node (lf 15503909063) (lf 1080959575597105182) (lf 15503909063) (lf 15503909063)) (node (lf 108807456308923179341512744) (lf 8855446071655795523656) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3375377) (lf 140753058463764) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1006706695) (lf 3260743) (lf 891820490170613828) (lf 1006706695)) (node (lf 131403384938639) (lf 954870336271843392) (lf 131403384938639) (lf 131403384938639)) (node (lf 16174948553) (lf 7896107275837910876200) (lf 16174948553) (lf 16174948553)) (node (lf 141303419363565) (lf 17181311131) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 783705509597364358) (lf 3219847) (lf 1153056758496673872) (lf 783705509597364358)) (node (lf 1098981675319574692) (lf 819734300642754576) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 680011) (lf 9371756733043346669614) (lf 680011) (lf 680011)) (node (lf 69826975260759) (lf 107756703383560) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 29139809902597) (lf 116561319460894) (lf 29139809902597) (lf 29139809902597)) (node (lf 1548469) (lf 8265042144118633463824) (lf 1548469) (lf 1548469)) (node (lf 7852597349) (lf 7896071254737473241142) (lf 7852597349) (lf 7852597349)) (node (lf 141304358953199) (lf 1153029266142167052) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1044931881915957412) (lf 864786790463569966) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 12101532526851584983048) (lf 1080963973643681822) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 9150666052579048063176) (lf 9372026971011221946454) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3473693) (lf 140750642249750) (lf 3473693) (lf 3473693)))) (node (node (node (lf 40134926016521) (lf 3359063) (lf 1108016362028974190) (lf 40134926016521)) (node (lf 132504104607919) (lf 1144019866924613667) (lf 132504104607919) (lf 132504104607919)) (node (lf 14430134419) (lf 8855220876281263800364) (lf 14430134419) (lf 14430134419)) (node (lf 141303419117745) (lf 140750776918086) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 14026940557) (lf 774698305241579536) (lf 14026940557) (lf 14026940557)) (node (lf 11437512780695877238806) (lf 8855193839290336739344) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6510338135) (lf 8265042160611307880494) (lf 6510338135) (lf 6510338135)) (node (lf 140204310323415) (lf 1107999865461932040) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 125906229436549) (lf 783718697226534947) (lf 125906229436549) (lf 125906229436549)) (node (lf 17248559295) (lf 9150666003643397701648) (lf 17248559295) (lf 17248559295)) (node (lf 16443547813) (lf 8855446061760190873654) (lf 16443547813) (lf 16443547813)) (node (lf 141304358904033) (lf 7674584203072756809742) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 15771984011) (lf 1144009973803499566) (lf 15771984011) (lf 15771984011)) (node (lf 614411) (lf 963886874261880862) (lf 614411) (lf 614411)) (node (lf 7584194605) (lf 108862053597192) (lf 7584194605) (lf 7584194605)) (node (lf 3260711) (lf 1062946280089419812) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1204357) (lf 3359031) (lf 9076861023945032040484) (lf 1204357)) (node (lf 130304007577741) (lf 1144021519816441908) (lf 130304007577741) (lf 130304007577741)) (node (lf 14966988999) (lf 9150359772062875484200) (lf 14966988999) (lf 14966988999)) (node (lf 140203907735787) (lf 140747891392526) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 3020005381) (lf 3309923) (lf 140753863868472) (lf 3020005381)) (node (lf 3557187603) (lf 1008923970718318627) (lf 3557187603) (lf 3557187603)) (node (lf 65426780905495) (lf 7822284272944942678060) (lf 65426780905495) (lf 65426780905495)) (node (lf 66528306159669) (lf 96766552817672) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 10256777044238822162438) (lf 1008913528579162128) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 11511308769138242404392) (lf 8264925050528321617936) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 17248821457) (lf 8264961099116549947444) (lf 17248821457) (lf 17248821457)) (node (lf 141303956300021) (lf 7231862344203410636812) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 100617059360903) (lf 819749701120606252) (lf 100617059360903) (lf 100617059360903)) (node (lf 954873085387358340) (lf 963864884028997662) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16577781959) (lf 8855446067257749012544) (lf 16577781959) (lf 16577781959)) (node (lf 3482023) (lf 96768029392916) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630585349) (lf 3408193) (lf 1153049059096592422) (lf 4630585349)) (node (lf 1360147563759878158) (lf 1116992771199516707) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 1712209) (lf 7379517376979811090472) (lf 1712209) (lf 1712209)) (node (lf 9372026984762366017710) (lf 1062940781927301158) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 25840603766799) (lf 3424627) (lf 9076734941847163109446) (lf 25840603766799)) (node (lf 64325255864341) (lf 1144037461594194016) (lf 64325255864341) (lf 64325255864341)) (node (lf 15101239497) (lf 9150593961442522431532) (lf 15101239497) (lf 15101239497)) (node (lf 16443547829) (lf 91263223513096) (lf 16443547829) (lf 16443547829))) (node (node (lf 15033958544) (lf 107214061027358) (lf 15033958544) (lf 15033958544)) (node (lf 855787295240175770) (lf 8264961079325340647440) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1925351) (lf 8265105214304626065460) (lf 1925351) (lf 1925351)) (node (lf 17248919773) (lf 1071953477733564428) (lf 17248919773) (lf 17248919773))) (node (node (lf 57728185999397) (lf 1116987276527599660) (lf 57728185999397) (lf 57728185999397)) (node (lf 1646665) (lf 864790088797028382) (lf 1646665) (lf 1646665)) (node (lf 132506789404873) (lf 9372026963314640552008) (lf 132506789404873) (lf 132506789404873)) (node (lf 3178773) (lf 936838887815544854) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1543626759) (lf 3424585) (lf 936857585956028486) (lf 1543626759)) (node (lf 8781442908838841073806) (lf 963877535526600768) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16174948497) (lf 8265096200508301541416) (lf 16174948497) (lf 16174948497)) (node (lf 132507192074449) (lf 127553751547960) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 44531361898505) (lf 3408255) (lf 9076870070726705397868) (lf 44531361898505)) (node (lf 31339772796951) (lf 963849490866094096) (lf 31339772796951) (lf 31339772796951)) (node (lf 1810635) (lf 8264961095818015064110) (lf 1810635) (lf 1810635)) (node (lf 113038991888536552793096246) (lf 17180327944) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 88253503491431971867082756) (lf 123156241842206) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 17114341567) (lf 7896161305839299887120) (lf 17114341567) (lf 17114341567)) (node (lf 7315693605) (lf 9371810780636921724982) (lf 7315693605) (lf 7315693605)) (node (lf 140204310388927) (lf 9002947933666353479692) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1400875) (lf 954870335063883822) (lf 1400875) (lf 1400875)) (node (lf 13490512069) (lf 954868679756480542) (lf 13490512069) (lf 13490512069)) (node (lf 9150666052579047833768) (lf 9372063014101892137072) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3408159) (lf 1108015258624950294) (lf 3408159) (lf 3408159)))) (node (node (node (lf 9740205152082650513412) (lf 3359067) (lf 936856480001851448) (lf 9740205152082650513412)) (node (lf 132503030833321) (lf 1008916274136809539) (lf 132503030833321) (lf 132503030833321)) (node (lf 46734814781461) (lf 7084360466799689891884) (lf 46734814781461) (lf 46734814781461)) (node (lf 9445818464107209818288) (lf 1062977065811017832) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1543675923) (lf 878297594512916496) (lf 1543675923) (lf 1543675923)) (node (lf 1107989974220161190) (lf 6641602564839673528336) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 6376054815) (lf 8265096203806836424750) (lf 6376054815) (lf 6376054815)) (node (lf 9372063017957968363734) (lf 1108015258624950280) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 8412526037914533249156) (lf 900812295390167080) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1153027620231151792) (lf 783718697226534942) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 7986815079) (lf 9372026953419035902006) (lf 7986815079) (lf 7986815079)) (node (lf 17249018081) (lf 96766553161742) (lf 17249018081) (lf 17249018081))) (node (node (lf 33538124849165) (lf 864790088797028387) (lf 33538124849165) (lf 33538124849165)) (node (lf 5436432453) (lf 1144030862041055262) (lf 5436432453) (lf 5436432453)) (node (lf 15906726061) (lf 17181138952) (lf 15906726061) (lf 15906726061)) (node (lf 3244331) (lf 140749300858916) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1204359) (lf 3178809) (lf 1044931881714122790) (lf 1204359)) (node (lf 8707709976289488486564) (lf 878307492667850806) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16040681671) (lf 7084333443002902364200) (lf 16040681671) (lf 16040681671)) (node (lf 16175194343) (lf 129752774836244) (lf 16175194343) (lf 16175194343))) (node (node (lf 95117487743109) (lf 3309929) (lf 1153030369411907652) (lf 95117487743109)) (node (lf 12282405043) (lf 1117010363385823299) (lf 12282405043) (lf 12282405043)) (node (lf 14430134471) (lf 9150449846254446313516) (lf 14430134471) (lf 14430134471)) (node (lf 64328208916533) (lf 11811340296) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 156134677839884) (lf 1080971122617221136) (lf 156134677839884) (lf 156134677839884)) (node (lf 417835) (lf 6715425569931664982032) (lf 417835) (lf 417835)) (node (lf 843877) (lf 7822284277342989189172) (lf 843877) (lf 843877)) (node (lf 17249018103) (lf 1153011673955860492) (lf 17249018103) (lf 17249018103))) (node (node (lf 8486322024707362447522) (lf 878307491996762156) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1630279) (lf 1144008871808172062) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 9372026958916594040896) (lf 1908841) (lf 1908841)) (node (lf 3178761) (lf 11811618836) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2483200005) (lf 3522881) (lf 108863462883384) (lf 2483200005)) (node (lf 105015240155303) (lf 1144021519950659638) (lf 105015240155303) (lf 105015240155303)) (node (lf 7584096337) (lf 9371765736944066543656) (lf 7584096337) (lf 7584096337)) (node (lf 62129856913489) (lf 108863463579718) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 9961448974183116652550) (lf 3309943) (lf 1153051260267364422) (lf 9961448974183116652550)) (node (lf 93091568025198314593337364) (lf 1144046255204073539) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 2040021) (lf 9372062976718496792620) (lf 2040021) (lf 2040021)) (node (lf 69827109511283) (lf 107763951239176) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 417827) (lf 100060054863902) (lf 417827) (lf 417827)) (node (lf 532541) (lf 7379562399781945344016) (lf 532541) (lf 532541)) (node (lf 1990891) (lf 8855446060660679245876) (lf 1990891) (lf 1990891)) (node (lf 140753864720572) (lf 882782497342423052) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 10920940896786378440740) (lf 1144008871808360492) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 57729796874311) (lf 1008905279020367902) (lf 57729796874311) (lf 57729796874311)) (node (lf 136905372803301) (lf 8855446078252865290324) (lf 136905372803301) (lf 136905372803301)) (node (lf 3162391) (lf 127555160834070) (lf 3162391) (lf 3162391)))) (node (node (node (lf 4764917767) (lf 3440973) (lf 1098992670099800144) (lf 4764917767)) (node (lf 97318524526761) (lf 1008913531800387648) (lf 97318524526761) (lf 97318524526761)) (node (lf 1728595) (lf 9371954888128416448552) (lf 1728595) (lf 1728595)) (node (lf 141303419347177) (lf 17181139000) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1225023080250851336) (lf 3539327) (lf 1153056760509939822) (lf 1225023080250851336)) (node (lf 30239992635415) (lf 1143993478645268496) (lf 30239992635415) (lf 30239992635415)) (node (lf 1826971) (lf 7379562416274619760686) (lf 1826971) (lf 1826971)) (node (lf 140204444672231) (lf 1107993268392067080) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 99517413531813) (lf 131954482479134) (lf 99517413531813) (lf 99517413531813)) (node (lf 1144019871287656622) (lf 9371900831738748370960) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 15906709733) (lf 8855337975369133785142) (lf 15906709733) (lf 15906709733)) (node (lf 1153061708313116862) (lf 9076861010750892507148) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 3154468875) (lf 1008901984982138926) (lf 3154468875) (lf 3154468875)) (node (lf 15638012103) (lf 1116998268757737502) (lf 15638012103) (lf 15638012103)) (node (lf 109412288176133265261412394) (lf 85221546491912) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3522847) (lf 7674593222366639472676) (lf 3522847) (lf 3522847)))) (node (node (node (lf 5033287691) (lf 3539291) (lf 140750776483896) (lf 5033287691)) (node (lf 106114751733905) (lf 1080973874818842696) (lf 106114751733905) (lf 106114751733905)) (node (lf 1531287650685304852) (lf 8264952087519248678956) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 7986913395) (lf 1108015261108060268) (lf 7986913395) (lf 7986913395))) (node (node (lf 5704425491) (lf 878301992559493136) (lf 5704425491) (lf 5704425491)) (node (lf 35737953558581) (lf 7822194185559232315408) (lf 35737953558581) (lf 35737953558581)) (node (lf 1827031) (lf 8855401021365870575662) (lf 1827031) (lf 1827031)) (node (lf 9372063017957162926262) (lf 792711609138135052) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 30239724199943) (lf 1008898681950724136) (lf 30239724199943) (lf 30239724199943)) (node (lf 614467) (lf 900812289282998302) (lf 614467) (lf 614467)) (node (lf 7449927751) (lf 8855337980866691924032) (lf 7449927751) (lf 7449927751)) (node (lf 17248821441) (lf 1062946278613024782) (lf 17248821441) (lf 17248821441))) (node (node (lf 11068532865973856059404) (lf 900818886352986164) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 7315480589) (lf 1144031961552699422) (lf 7315480589) (lf 7315480589)) (node (lf 15906676909) (lf 96767426265100) (lf 15906676909) (lf 15906676909)) (node (lf 3506477) (lf 7674728330355460833316) (lf 3506477) (lf 3506477)))))) (node (node (node (node (node (lf 548869) (lf 3195187) (lf 8560226089090658467876) (lf 548869)) (node (lf 95119232770189) (lf 1008905283517022260) (lf 95119232770189) (lf 95119232770189)) (node (lf 1495254455284219972) (lf 1144046255204073502) (lf 1495254455284219972) (lf 1495254455284219972)) (node (lf 69826572574823) (lf 1062934733606715404) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1155085) (lf 3473761) (lf 140751447654456) (lf 1155085)) (node (lf 8855301943827497320616) (lf 1008922871206674467) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 14832804037) (lf 7822239236948668891180) (lf 14832804037) (lf 14832804037)) (node (lf 16443662515) (lf 747674506507681800) (lf 16443662515) (lf 16443662515))) (node (node (lf 30238650327059) (lf 954852740864573456) (lf 30238650327059) (lf 30238650327059)) (node (lf 66524279136297) (lf 9371720687753653223440) (lf 66524279136297) (lf 66524279136297)) (node (lf 193520556818512) (lf 9371954891426951331886) (lf 193520556818512) (lf 193520556818512)) (node (lf 66528306077753) (lf 936825693675880460) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 88859811120685952352403462) (lf 1144021519011135528) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1728707) (lf 1144006672784883742) (lf 1728707) (lf 1728707)) (node (lf 16040927463) (lf 8855392024062220468288) (lf 16040927463) (lf 16040927463)) (node (lf 3195139) (lf 1044913185855307790) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1597579) (lf 3359035) (lf 1044926379994841126) (lf 1597579)) (node (lf 1433647) (lf 963877534855512118) (lf 1433647) (lf 1433647)) (node (lf 16040845455) (lf 9150368779262130241576) (lf 16040845455) (lf 16040845455)) (node (lf 17114718443) (lf 90170355810340) (lf 17114718443) (lf 17114718443))) (node (node (lf 94567463469188) (lf 3342703) (lf 9076843027138708570180) (lf 94567463469188)) (node (lf 16308920467) (lf 1080987066810892384) (lf 16308920467) (lf 16308920467)) (node (lf 14430150857) (lf 8265096202707324796972) (lf 14430150857) (lf 14430150857)) (node (lf 16443662517) (lf 747687700647411720) (lf 16443662517) (lf 16443662517))) (node (node (lf 157232243326990) (lf 1143993478645571600) (lf 157232243326990) (lf 157232243326990)) (node (lf 1548443) (lf 8264952072126085890064) (lf 1548443) (lf 1548443)) (node (lf 942147) (lf 9371810779537410097204) (lf 942147) (lf 942147)) (node (lf 17249018089) (lf 1153012773467504652) (lf 17249018089) (lf 17249018089))) (node (node (lf 31338833174565) (lf 1008900880973791267) (lf 31338833174565) (lf 31338833174565)) (node (lf 12027736550504384708614) (lf 954858784151683102) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 66528037642281) (lf 9371900862525073948744) (lf 66528037642281) (lf 66528037642281)) (node (lf 3162383) (lf 140750642249748) (lf 3162383) (lf 3162383)))) (node (node (node (lf 13221798021) (lf 3162439) (lf 134152230699064) (lf 13221798021)) (node (lf 131403384971431) (lf 954868679756480547) (lf 131403384971431) (lf 131403384971431)) (node (lf 62127843385361) (lf 8855301938875533361192) (lf 62127843385361) (lf 62127843385361)) (node (lf 1657386792662138960) (lf 130853696135278) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 11745239183) (lf 3506553) (lf 1153051260938453072) (lf 11745239183)) (node (lf 1098981675319574692) (lf 774698303697960976) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 778323) (lf 8264952088618760306734) (lf 778323) (lf 778323)) (node (lf 66528440279127) (lf 134152230699016) (lf 66528440279127) (lf 66528440279127))) (node (node (lf 1351717) (lf 109955995164702) (lf 1351717) (lf 1351717)) (node (lf 12953559213) (lf 9371810759746200797200) (lf 12953559213) (lf 12953559213)) (node (lf 1597603) (lf 9372062981116543303732) (lf 1597603) (lf 1597603)) (node (lf 1720444884832141422) (lf 1107962482066391052) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 128104984289447) (lf 819750800632234030) (lf 128104984289447) (lf 128104984289447)) (node (lf 57729259970569) (lf 900819985864507422) (lf 57729259970569) (lf 57729259970569)) (node (lf 136905372803241) (lf 9150593984532266614870) (lf 136905372803241) (lf 136905372803241)) (node (lf 3375389) (lf 17180327958) (lf 3375389) (lf 3375389)))) (node (node (node (lf 108862792384647) (lf 3424597) (lf 140753059053672) (lf 108862792384647)) (node (lf 97318524493969) (lf 1116998271643877440) (lf 97318524493969) (lf 97318524493969)) (node (lf 16309199059) (lf 7822203208151649861676) (lf 16309199059) (lf 16309199059)) (node (lf 141303419314385) (lf 1044943975603830854) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 14026940559) (lf 756694357259911184) (lf 14026940559) (lf 14026940559)) (node (lf 11437512781245968695334) (lf 7822176171160722800656) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 1843421) (lf 9150449847353957941294) (lf 1843421) (lf 1843421)) (node (lf 140204310421719) (lf 140750776483848) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 99517413499013) (lf 139651063988254) (lf 99517413499013) (lf 99517413499013)) (node (lf 21475369020) (lf 8855446040869469945872) (lf 21475369020) (lf 21475369020)) (node (lf 15906676933) (lf 9150539923744552026166) (lf 15906676933) (lf 15906676933)) (node (lf 17249067201) (lf 792723703900438542) (lf 17249067201) (lf 17249067201))) (node (node (lf 15772000427) (lf 1116988373152940067) (lf 15772000427) (lf 15772000427)) (node (lf 1044949476249747652) (lf 1080973869248479262) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 1941613) (lf 11812167688) (lf 1941613) (lf 1941613)) (node (lf 3162407) (lf 891809494249029668) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424565) (lf 9076734923155465437220) (lf 77978150488493595035746308)) (node (lf 97318390243469) (lf 1116991674574110772) (lf 97318390243469) (lf 97318390243469)) (node (lf 1495254455284170764) (lf 7084324435803647606824) (lf 1495254455284170764) (lf 1495254455284170764)) (node (lf 69826438291503) (lf 936833944174329870) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 3020038157) (lf 3162467) (lf 1108015258624950328) (lf 3020038157)) (node (lf 8855301943827363070096) (lf 1117009263874179139) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 1761367) (lf 9150404810258172526636) (lf 1761367) (lf 1761367)) (node (lf 1108019665060905138) (lf 936825693675814920) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 47832447049751) (lf 1008885487810928656) (lf 47832447049751) (lf 47832447049751)) (node (lf 66524816023593) (lf 7379481334988652527632) (lf 66524816023593) (lf 66524816023593)) (node (lf 1843423) (lf 7084369478396991160372) (lf 1843423) (lf 1843423)) (node (lf 13872496543863466164280) (lf 6125057699778824273932) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 100616656707719) (lf 810742501865848876) (lf 100616656707719) (lf 100616656707719)) (node (lf 6778560517) (lf 864785690750451742) (lf 6778560517) (lf 6778560517)) (node (lf 16577847527) (lf 8855401031261475225664) (lf 16577847527) (lf 16577847527)) (node (lf 3293443) (lf 1153049057485979662) (lf 3293443) (lf 3293443)))) (node (node (node (lf 872488965) (lf 3522875) (lf 8560226090190170095654) (lf 872488965)) (node (lf 61026049777679) (lf 1008913531129298998) (lf 61026049777679) (lf 61026049777679)) (node (lf 1071978771065159822) (lf 9150395800859894513704) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 140203773452463) (lf 96768164585510) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 25839664226315) (lf 3482023) (lf 1153056757691367492) (lf 25839664226315)) (node (lf 31339638579221) (lf 1117015860944044099) (lf 31339638579221) (lf 31339638579221)) (node (lf 1843415) (lf 9150548925446248644652) (lf 1843415) (lf 1843415)) (node (lf 136905641205941) (lf 1044925280483049480) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1843345) (lf 94568939094046) (lf 1843345) (lf 1843345)) (node (lf 1466539) (lf 7084369458605781860368) (lf 1466539) (lf 1466539)) (node (lf 1990885) (lf 9150485879449511854132) (lf 1990885) (lf 1990885)) (node (lf 1007723) (lf 936845488912203788) (lf 1007723) (lf 1007723))) (node (node (lf 57728185999399) (lf 1080958479508570156) (lf 57728185999399) (lf 57728185999399)) (node (lf 14430036103) (lf 1116988373152940062) (lf 14430036103) (lf 14430036103)) (node (lf 108807751456828358694338600) (lf 9150593976835685220424) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3408145) (lf 1108015258624950292) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1543577607) (lf 3293511) (lf 936856486444400708) (lf 1543577607)) (node (lf 131404458745999) (lf 963875879145439267) (lf 131404458745999) (lf 131404458745999)) (node (lf 14027399313) (lf 8265042157312772997160) (lf 14027399313) (lf 14027399313)) (node (lf 132507192107217) (lf 107760394469432) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1187857) (lf 3416479) (lf 9076861061328427384936) (lf 1187857)) (node (lf 134153036538020) (lf 864770297587548176) (lf 134153036538020) (lf 134153036538020)) (node (lf 1558312547588390986) (lf 7084369475098456277038) (lf 1558312547588390986) (lf 1558312547588390986)) (node (lf 69826975162455) (lf 108856349229064) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 55528894308389) (lf 117653516083230) (lf 55528894308389) (lf 55528894308389)) (node (lf 1548461) (lf 8855337954478412857360) (lf 1548461) (lf 1548461)) (node (lf 7047258181) (lf 8265006136212335362102) (lf 7047258181) (lf 7047258181)) (node (lf 141304358953183) (lf 8560226075896518934540) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 127554691580068) (lf 878307492130979886) (lf 127554691580068) (lf 127554691580068)) (node (lf 12101532530700077023240) (lf 1116992771199516702) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 9150666052579048063144) (lf 9150666047623862812768) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3490077) (lf 1044949469739221014) (lf 3490077) (lf 3490077)))) (node (node (node (lf 9740061023700435124228) (lf 3408215) (lf 140753461706862) (lf 9740061023700435124228)) (node (lf 132503030849681) (lf 1144019869408149568) (lf 132503030849681) (lf 132503030849681)) (node (lf 16309182611) (lf 9150368781461153497132) (lf 16309182611) (lf 16309182611)) (node (lf 9445818464107210014928) (lf 1062963871671484496) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 114910844559501) (lf 878296495001272336) (lf 114910844559501) (lf 114910844559501)) (node (lf 135801968418983) (lf 9150341744470226436112) (lf 135801968418983) (lf 135801968418983)) (node (lf 8523620447) (lf 9150485876150976970798) (lf 8523620447) (lf 8523620447)) (node (lf 140204310323383) (lf 140751447654408) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 6641602578041397330052) (lf 783718705078321192) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12953559217) (lf 9372026932528314974224) (lf 12953559217) (lf 12953559217)) (node (lf 15369543845) (lf 9150593966940080570422) (lf 15369543845) (lf 15369543845)) (node (lf 141304358904001) (lf 8560027918612425900046) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 8633859947400709554314) (lf 1144009971319988270) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1925323) (lf 1008922871206674462) (lf 1925323) (lf 1925323)) (node (lf 7315693613) (lf 114359611817992) (lf 7315693613) (lf 7315693613)) (node (lf 3309863) (lf 1071953479344177188) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1335429) (lf 3408183) (lf 1153051257985663012) (lf 1335429)) (node (lf 130304812884133) (lf 864791188308672547) (lf 130304812884133) (lf 130304812884133)) (node (lf 16040730823) (lf 9371720700947792756776) (lf 16040730823) (lf 16040730823)) (node (lf 16175194347) (lf 90170355646484) (lf 16175194347) (lf 16175194347))) (node (node (lf 106501) (lf 3342691) (lf 140753998102584) (lf 106501)) (node (lf 7717953587) (lf 1008923970718318659) (lf 7717953587) (lf 7717953587)) (node (lf 12618104422856248672326) (lf 7896071249239915102252) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 66528306045013) (lf 78069083783176) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 1269907) (lf 1080943082922598416) (lf 1269907) (lf 1269907)) (node (lf 499763) (lf 8855220860888101011472) (lf 499763) (lf 499763)) (node (lf 1843409) (lf 8855256909476329340980) (lf 1843409) (lf 1843409)) (node (lf 136905775554793) (lf 7305649320498383061004) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 127005875364007) (lf 878301994438541356) (lf 127005875364007) (lf 127005875364007)) (node (lf 1026930679425286276) (lf 1008900880973791262) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16577781927) (lf 9150593972437638709312) (lf 16577781927) (lf 16577781927)) (node (lf 3514795) (lf 90163711868948) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1409392645) (lf 3440961) (lf 9076861025044543668262) (lf 1409392645)) (node (lf 1360147563759845390) (lf 1116999922186387510) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 6510223433) (lf 7822239234749645635624) (lf 6510223433) (lf 6510223433)) (node (lf 1974385) (lf 11812429880) (lf 1974385) (lf 1974385))) (node (node (lf 25840603750411) (lf 3195253) (lf 1153035867104346182) (lf 25840603750411)) (node (lf 64324987297813) (lf 1144037459110920259) (lf 64324987297813) (lf 64324987297813)) (node (lf 16711950549) (lf 9371954890327439704108) (lf 16711950549) (lf 16711950549)) (node (lf 16443416757) (lf 1044926379994693640) (lf 16443416757) (lf 16443416757))) (node (node (lf 303139) (lf 98966985670686) (lf 303139) (lf 303139)) (node (lf 1548349) (lf 8855256889685120040976) (lf 1548349) (lf 1548349)) (node (lf 1990887) (lf 8855401024664405458996) (lf 1990887) (lf 1990887)) (node (lf 16443613405) (lf 1098975075497836556) (lf 16443613405) (lf 16443613405))) (node (node (lf 57727112224777) (lf 1116999921515298860) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535120453701) (lf 900818886352863262) (lf 44535120453701) (lf 44535120453701)) (node (lf 132506789404841) (lf 9372062992111659581512) (lf 132506789404841) (lf 132506789404841)) (node (lf 3195157) (lf 96768163627030) (lf 3195157) (lf 3195157)))) (node (node (node (lf 2617368583) (lf 3457353) (lf 1044943977013116998) (lf 2617368583)) (node (lf 8781505959783715651726) (lf 1008911876090232867) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 132505178546321) (lf 8265105207707556298792) (lf 132505178546321) (lf 132505178546321)) (node (lf 132507192074417) (lf 127551604064312) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 44531361882121) (lf 3441023) (lf 9076897092324469669996) (lf 44531361882121)) (node (lf 31339772698647) (lf 1008885487810887696) (lf 31339772698647) (lf 31339772698647)) (node (lf 1810587) (lf 8855256906177794457646) (lf 1810587) (lf 1810587)) (node (lf 140204444672243) (lf 891820483057057800) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 88255274378863047984037892) (lf 123151745310750) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12819292335) (lf 8265096187314162008080) (lf 12819292335) (lf 12819292335)) (node (lf 7852564549) (lf 7822320307239519846454) (lf 7852564549) (lf 7852564549)) (node (lf 1153061708850118878) (lf 9076734909961325903884) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 3154485291) (lf 963865983540641827) (lf 3154485291) (lf 3154485291)) (node (lf 128106595147973) (lf 963875879145439262) (lf 128106595147973) (lf 128106595147973)) (node (lf 9150666052578913616040) (lf 10402881556) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3440927) (lf 792724804888477732) (lf 3440927) (lf 3440927)))) (node (node (node (lf 9740205152083120300038) (lf 3391835) (lf 1044942872669356088) (lf 9740205152083120300038)) (node (lf 106114751766673) (lf 1008916280780783688) (lf 106114751766673) (lf 106114751766673)) (node (lf 64327135043605) (lf 7379508371979579588652) (lf 64327135043605) (lf 64327135043605)) (node (lf 9445818464106941382832) (lf 1071984265065775208) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 3422740499) (lf 810727101253836816) (lf 3422740499) (lf 3422740499)) (node (lf 135252682399922) (lf 6715389541134645952528) (lf 135252682399922) (lf 135252682399922)) (node (lf 8523603999) (lf 9150539919346505515054) (lf 8523603999) (lf 8523603999)) (node (lf 9372063017957968363702) (lf 140753326931976) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 8412526040113556504708) (lf 900827139132686376) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1597507) (lf 810740295393411102) (lf 1597507) (lf 1597507)) (node (lf 7047274567) (lf 7822320312737077985344) (lf 7047274567) (lf 7047274567)) (node (lf 17249018049) (lf 882802293517877262) (lf 17249018049) (lf 17249018049))) (node (node (lf 59926403915789) (lf 864790095440904244) (lf 59926403915789) (lf 59926403915789)) (node (lf 5436432397) (lf 1008923970718318622) (lf 5436432397) (lf 5436432397)) (node (lf 16175177957) (lf 17180876808) (lf 16175177957) (lf 16175177957)) (node (lf 3375405) (lf 936838887815708708) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1335431) (lf 3211577) (lf 1098975077242667046) (lf 1335431)) (node (lf 8707655931444491223180) (lf 900819985864507427) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 13624729743) (lf 7379481348182792060968) (lf 13624729743) (lf 13624729743)) (node (lf 132507192058031) (lf 11812429846) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 774698310208405636) (lf 3342697) (lf 8560226106682844512324) (lf 774698310208405636)) (node (lf 12148170899) (lf 1117010368419266646) (lf 12148170899) (lf 12148170899)) (node (lf 14967038151) (lf 9371810775139363586092) (lf 14967038151) (lf 14967038151)) (node (lf 13724918087124272316468) (lf 3758276616) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 19059081228) (lf 1116982327450206224) (lf 19059081228) (lf 19059081228)) (node (lf 1414197357230571562) (lf 7084360451406527102992) (lf 1414197357230571562) (lf 1414197357230571562)) (node (lf 942181) (lf 7896071253637961613364) (lf 942181) (lf 942181)) (node (lf 16712130793) (lf 792724803277864972) (lf 16712130793) (lf 16712130793))) (node (node (lf 8486285992611741450374) (lf 900814488306475052) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 56630687899719) (lf 810743593928343582) (lf 56630687899719) (lf 56630687899719)) (node (lf 66528037642343) (lf 9372062987713613070400) (lf 66528037642343) (lf 66528037642343)) (node (lf 3211529) (lf 17181310996) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630683653) (lf 3547567) (lf 114361021104184) (lf 4630683653)) (node (lf 97318524477583) (lf 900825483422728227) (lf 97318524477583) (lf 97318524477583)) (node (lf 6510223377) (lf 7379562412976084877352) (lf 6510223377) (lf 6510223377)) (node (lf 13577312605488510992464) (lf 108863463317574) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 96216999387275) (lf 3342711) (lf 8707908152260916215888) (lf 96216999387275)) (node (lf 93091568025196665124454420) (lf 1144046259834699888) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1843401) (lf 6715425586424339398702) (lf 1843401) (lf 1843401)) (node (lf 66528440377431) (lf 108863462883336) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 1351843) (lf 107214597963806) (lf 1351843) (lf 1351843)) (node (lf 4094074925) (lf 7822284257551779889168) (lf 4094074925) (lf 4094074925)) (node (lf 1925315) (lf 9150593965840568942644) (lf 1925315) (lf 1925315)) (node (lf 140753327849660) (lf 891789696731381772) (lf 140753327849660) (lf 140753327849660))) (node (node (lf 10920940896786378440712) (lf 1144021519279570988) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 44535120453641) (lf 1080962874132037662) (lf 44535120453641) (lf 44535120453641)) (node (lf 132506789388457) (lf 9150593983432754987092) (lf 132506789388457) (lf 132506789388457)) (node (lf 3211543) (lf 135251742343190) (lf 3211543) (lf 3211543)))) (node (node (node (lf 4765048839) (lf 3457357) (lf 1107999869354557520) (lf 4765048839)) (node (lf 106114751783085) (lf 1080969471201902627) (lf 106114751783085) (lf 106114751783085)) (node (lf 5839167571) (lf 9372026945722454507560) (lf 5839167571) (lf 5839167571)) (node (lf 132507057856721) (lf 17180876856) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1225023080250834952) (lf 123158389325859) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 65424633258023) (lf 6420223621556246741008) (lf 65424633258023) (lf 65424633258023)) (node (lf 1728715) (lf 7822284274044454305838) (lf 1728715) (lf 1728715)) (node (lf 140204444672215) (lf 140750642249736) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 95119098552453) (lf 136347495456798) (lf 95119098552453) (lf 95119098552453)) (node (lf 1581121) (lf 8265105194513416765456) (lf 1581121) (lf 1581121)) (node (lf 16443580645) (lf 9150485880549023481910) (lf 16443580645) (lf 16443580645)) (node (lf 1148553160883421374) (lf 1153051256375050252) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 7181033515) (lf 1008901980485607470) (lf 7181033515) (lf 7181033515)) (node (lf 14027399365) (lf 1144019866924613662) (lf 14027399365) (lf 14027399365)) (node (lf 16040960235) (lf 85221680726024) (lf 16040960235) (lf 16040960235)) (node (lf 3178789) (lf 8560036937906308562980) (lf 3178789) (lf 3178789)))) (node (node (node (lf 9597722763) (lf 3318163) (lf 1044949469739221048) (lf 9597722763)) (node (lf 132504104607913) (lf 1117002666804314147) (lf 132504104607913) (lf 132504104607913)) (node (lf 12544308434414017740820) (lf 8855247897879028072492) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 7986896947) (lf 1108015258960576620) (lf 7986896947) (lf 7986896947))) (node (node (lf 3556941829) (lf 864780748316999696) (lf 3556941829) (lf 3556941829)) (node (lf 31339772813353) (lf 7895981161854204739600) (lf 31339772813353) (lf 31339772813353)) (node (lf 17114587351) (lf 9150548926545760272430) (lf 17114587351) (lf 17114587351)) (node (lf 2039929) (lf 639588116658765836) (lf 2039929) (lf 2039929))) (node (node (lf 56628540203047) (lf 1008913530189774888) (lf 56628540203047) (lf 56628540203047)) (node (lf 680003) (lf 963862685005709342) (lf 680003) (lf 680003)) (node (lf 7449927719) (lf 9150485886046581620800) (lf 7449927719) (lf 7449927719)) (node (lf 141303956250817) (lf 1098975075632054286) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 11068532865973856010252) (lf 954862082686738484) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 7315529797) (lf 1080987063388209182) (lf 7315529797) (lf 7315529797)) (node (lf 1080994218402152620) (lf 96766419492876) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3359023) (lf 8781532974780047196196) (lf 3359023) (lf 3359023)))))))
set_option maxRecDepth 524288 in
private def p40651 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd41c8525ba01a0ad47cc524f8b9e197480843a1a00e493c1d052598f921f52928c1eb0669493e7da804f00ee49263ce88cb0f7a162c1c183dd076612848078fb524920b6c7fb52498b160e0c1ee83b31f6a013c247811501ea3e621d0d003200e014c92680730f4621fc3f7924905a2495c7ee858d249e1bfc3d2883110a20dec7da921f201e49442be900b20221d3432992590312173c29783a0a4b30dec31a853d07430e8424786f4a4af04e42c28184a493014c92680730f4a20c4428924923a23f7292ad22f2015493e926924f201e494e2c091c0a49f493c7ee8053249a01cc3d1887f10461c7c92482d11fee0c541af92510afa402c80885190e9a194c3c05251a49a4702924c58d02824922927c053249a492c039524d80623e628e4c13905ae472403b43a586f604e42c28185074a0b4424786faa4971e94418885123a1492691a81a0a48f09048b7524585ae1c1c15a881d2385490e00880210ad6122c1cc5241a46601d2109c8cb0f3a01d2101c21304060cd291fc841109148f643f87eea477163c3a691df247314f431a52378b5e473c8d88898a46b071c7f452338f4a20c442891cea4630ad4082522f8e9a4042916c37b074148ae2ba81b90daa0c4c33d82ab0d7148a6341856b0a91213690f884d022900160278115000a01d2913c03500e9489617191c2a4470ed41ea85af0a9e3ff2910c033005e3c62426d20f1099487e2c084950749487603a82fb90fe1e8a17cc2f906520bea90ac55f0e4a174a8d5c1372355470e09c92148b6304e416c81af030a470c2d8521b8fd6486645d87aaa42f04e40d68183238e01d290ac57900b60612909c13901ea0b5c0c29211822a1fb4907c8a30f810b3e0b182cb859e0c8c165520da1fa04a289dc0652275482e28086210ead450e1ad9142a4130f842b085cca40f1344902c3590eb5480e370917a82df04fc021816ea40313c48d247fb915e1fea8ffc4310852020c06651fd83ae08d28fdc56f02ed3d460498f50a3f30d5c17951f78a8a00aa8fac52b23e714b431a51f19062227a8f7c8cb108e473a0abc137007207dc0ab51ed8d06477a8f5c07f019947a603f80a2a3cf449c19a868b05511bf634186b88df31be429b86fc834705042cb81a2a3330d4c8cc51e591ba20be18f883f105d478e17491e191ae20664628818a3bf163c3a686f6a3bb087411281e50141476e03f80a0a3b30464050446788ce1a3a45bc8cd116d417682e9058a3af050c0f2802aa383014c8e051d585b206128e9c01f0a9147462c291cf86f60e8a8e6c29d0669472e0a085930a9147260c291c7a2161e728e2c0730fc31f84466879ea387442c44c51c186f60e8c03991bf908e232c3ce48d191a2234c43151bd83c60942433c8c510cd417682e870120bd46ee31980cd085546e62a4868909c946de2c385cea36b0c7c41988d3104d46ce441850891870cf41b247938f26230a8d8c8cb108d46be09b8156a35b0f1c57251ab8562154401e8158903b0c4c3f388cb103902060f18081019946a635b873c814b029400980a8a34f10fc06d51a5a33a14228d1c4ff0de21d6a8d0c6b30d4a15228cfc50b233b0d9c8cdc889111620ea3b8c35509f61dc43ad858f0692139c39f85df2319465627d9194a333078c12f8256a32f13a43558740a32b1dc48c9c3550eb9126e24d9191a26a1f5a8c7c3ef0a02189c3ae832b0bc9463639e873f0d0615942a4518b8f3e1e2600787890f0d462636b875b09b21a3a8c3c50b0e96461687d8880a3070d6c3af51818ac20e4a8bfc563038a17428bec55102ad45ee1ac8758a2f30dcc336828ca2ef16548ab51758cd60f6c2ea517389420eca8b8c503026945be0a0858d038e067a122c081048a033228fc6d50a3e16ba8b6c2a5066945ae14e82f4a2d3456440f516783e20a2a410c8a31041127624e84e4a2cb0e0409f80470055458e2b38392a2c323343db515f868a04d28aec56f008e0e5a8adc51b0269456646687e0a2af1a0c37d4085823202128aac0cf026908f611e82390669454e2c8859904a5451e0af802a8fa7451c3e951518c02095a3cdc7d30f36453e440850aa29b05040d1514b8d1615228a4c8830a19451e4698880a28b390420c8e3ca2871404319875ca28305042cc81a28f731ee4082513f8a9e154c324481391461ee23ccc799102544f6273834d0e7d21064668840a27716640d05139910221b6469886ca26f1f2444147f9919e1fe289ac79310e144ce1328374a2630d1c892512f901e23143e5512d915a19122ebc1e304a517562ea852b0bad44ae2f39124a253163c37b48ad91a2234c45447958f2a22b2893c143028a0cd2892c1e30441448e2d38646a2431e543d880daa23f20d43e4c8cf0f9144760ae834b0435446e41a880d919e203288cc385070e139288bc45f08f9445622f849aa2270a74888c1e306960cd2887c29305d144363ef910b91961f9a884d0f506d1441e46e888f86c620f63cc883c8f0b1e144478528900722bc40147ff91a61ffa882c367220704ac880c83321ff234c3e950fd91b61f6e44587daa1f7234c46850f98696087287bc36721eb23444698832a1e70cf41b3808f21e320ec09187978f2e1f3a877c08f21db048c875c0db21d31f2446787aea1cf02640488b04a1cb0cf409050e389e204a2870c5e50666139286fc3ef0851) (ReplayFast.packedGroup 6 0x229c2c1848f0942403c7da8ff70e0a0b6c002851f8aea147a3d1c139045e060a1c8c3790721160e2c186391d59160e7fb858324ee3ab22c1cead0b0618e60278fb4830b04e40c245838f4621fc3f787a51062227c453838300163ed431c8c3b1fba01942cc85830766403c2ba9222987704e42bc92728b07229c2ca8fb50c721e8c43f88230f4a20c444f83831fd2002c03283b3244615cc805824122820b441898583200e496a31cc7a310fe1fbc3d28831113e0e0c00587070e0a403480790110b2a30ec8c182d12016470c2b98fdd00ca0ecc1ea8ffd0a9e16b431c87312011461e1a68334914f229c801518380161bfc383900d200f40443418f6d8e9a1bd2453cead00a6229c41887a524953c6606880729877002c37f87070df61a0c80648a790a2002c448c577239d147e44f88bf0a3d001641887a50f8a0012438c0c9005520767fb838300163ed43d583b30b2a166480782f90e0a0b6c61d47ab801601949218fdd248a4032309c497099e21c446288788b071c7480844238f4a47c42d643998c66460a044c7f10a5220c444b406988461392001c00300dd002e80391d500163f747fb8ead00a20224803858300c601a42af900d0732403c2188f988733401c2ae90090a5e3fdc7da800b1fba0b5c7b681ad00a202242c584a10dea1d0c92a81390afe08bc2ec81850732184a034cff71d5a02242c18fb500163f7416b80631eda06b40288139200e162c03483b50ba617340e586370cae198480590090afe08bc2ec83a30309160e0058fdd1fee3ab480380890b160e0c03483b50766123c92487ab201a160c8b9900e8b0706b402885830e06499a3d5c08900d20ed4803858b0016157c2e985cd0f56072a3f3c4ef230d002e3f38ead200e02240328ff70b1601a41da83830766123c8b9900f1f6a0b6c0278fe9249e071c92392630baa48548058ffd0cc240341bc90090cfa1c0c2bd800a8f6f0d4417b4431856a1c0c3db40898fce0222216c42d09b610c23f3d1d5200d1ede0d6807785b2207403b47a7817a1e1e46587a68c23014c07a82e3092a484492b408981123ab21d1c61107331fc441888a68113400c4488fdd1f6a401c03483bb1ffa15841c08ff7035a493402f813906f60ed493f87e90fce233446587870f6e1e741d1806f073201147cc8f1901ea02228e4c50122312246803858d00d20ed47f481c70ba615847fe83bb1d59209e4698827063d002e2ec86d5117222fc466883111221f14294800b02291f063e088a30f411eee16d848b074640343dd867d0e0620c445f86d4874711cc2458f99201a03d49184069a00e01a41d180651fba018c7b68ead0096004400d8ff7239206b4926871f00ea403c3d1923d00ed47267ee8ff71f6a3fa48e485830afe403c8058657244148be2c5925ea443162c1ee84a10b9a14bc91786f4a39306b416b8fe90272162c8e48185019e03443f38f1911961e7403a80351ffa158493183d70b9a09d404f43a380d20e8c803484d81d6088a421c5350b9d1ef634186f48f731ef493843a39d5a400c7da83a31fee012c92683e3098612c425d8ffd250249347fb837b009616347cc80f50f72403c24a82db10991ee67cc8ff725064884421900d11460ad423b87b8a5073e64910900d0aae11dc1c852218abe1a0c35c86fb053a0d3416243a39f6a3ab480183a31fee012c926922125033f740d68075238e49fa910cff70b1a48548068fe91f320b2c15a92210e3e12cc80784951a510e8e0d28fb51d5a3fdc025924d00ea1e8c43f87ef074649fe16b925680d301a4756513b828244ea933c0770cfa1b5493387f090970e041cc47bd817a486442543a191961ef2034d00700d20e82927c58b0a96071c9359263249d49ce16b8184a4c30e040228396a49f40242a98ffc80d347540344077827201da925c05324ed492616b8fb4815323343c380898112003a034c0a900d24982452c0f5022901a60548069034a3fa445283dd24412296923900b0b1a05040d2819f044e400c92792730afa229480440a98152014402692491fb948863d585d4815349340549221200549267f482131ed948869248074842708fc8b740a9819e492c109802d24423fa410a80a8a4fb14e429d802aa497014c925900f201249f47ee8fb524f70dec171921f24ae213e91e884e8427492c8078053042649ea93ed24b201e16040298fe922de491c11392732016229642785d910fe229430986110e8618dc80883730a321e0293dc581239d49e61c1855d008a0f5c1cb524ba49649e292fc56124bd49d627e84e4a49749d47ee8051249649da423d1d10427084c4235275a4ea49e68019173870616241ee9172a4eb014c93a9277a49a01d293ac0530f4a20c44288fe924e7491c80592718afa473a937c6d70a9149b6280875ea4d7071c33085cea46b0bbc1788334874748d47ee43a1a00e0e8c1d0526987ae1742933c831117d499646688910a51493e2ae81a5249d06860a081a0874747541d152638b160f5c2b085d287470e8c0d283dd0baa1eac7f452619fba06b47fb4003800602f28eac72720210e8e1d18ff68f5719a480843a3a006014c1bd81a5035a3f747f481410b1a067c923823f044e402c7b6857d0746211c42588cb11761e743d580bd000601c203cc13900a201de2c191d4800301dc0008078a4bf0f5c2e6525d86f2)) (q (ReplayFast.packedGroup 6 0xe3d390d51dea01442bf92811f22035411781830fd61fbc90c82fb00054a0686a857f1dea014484787a725024a0c94390bb07ae42ac01a929180ea4a3e3ce928da216016c7ea52878f4e213c7ea528382f2423c7ea82f905ae30d2940cef5076a0f141df90ab217601142b0884b2506018c93dc4a9115d49de2b090aaa4eb15fc02880d524d708bc03991c70305403680690da8f4f3bd49359275219e49dc3d38f5d008649ea93bc011002a004c77a9069250242ac1e292770cd64312940cef522ca49ea93bc3b5034a3bd41dd90bb0b1617448478563036640523d3d06924ea433c01680111dea1e9c940516f88323e423d3cef5042645bc7c88227009a01ec06880710f4e1e7293ad2871de949ae86a8ef524ea3d74935928924ee40541da81a51dea39f484781ad20d240dc9258f6d00ca19ac85d83bf218949de93b8ef4a5073bd4931917521560f14862526b9dea00bc93590bb25063e4402680d100e21e743c392891dea034403d804d251a40540d4903720d20194218916ea51b162c0d28563251642ac20090c507b617443359068a5170f5c1cb52839dea4a2c94190cea517018c0d28ef5036240dc834823f250b16640cf526b9dea49ac7c892852513433c943c1b9211d4a1677a9283a0d2084c940d03724ff06b4847526b805e034493551bfa37e473a93acef524ea49ee80a92778366423a926cef5076a0eec926526b809a49aa93ad08f24e7069477a81b920d2433c938c20f24a949ae80191bfa37e01c2933c03f0562056202dc05b05ae061292fc56d02e9496e14e835705ed495e1a59124a4ab158c0b9524f88ca49d2926d0ab0ac20e5a808c5872021492e2c68563249306840cf81750f8a05ca922c56f02e9490e1958220a47b15bc0b9523786e6436a918c65921b548ae40987e2a4530ed41ea83d92156431431e8ffca44715e40d88182a44309342c9914c916b093445a521f88de1a2c07c411381ea044a90dc3730269485e4408508a4271f44091521186a20dd28fdc7fb100d47c628488091105475631e8feea3a30a741624467854a119a8e1c1eb0a9146ae26c84df085d468e26e84e3085546562bb854f246d460e2c3855d0c96173a8c0c55d0b9d45fe32b91b6a2fb089c14451798abe162438b85cea2c70d6419a515d89ce1ce28a0c7c921c9444e08487888c731a0c38a8638a1df153438385ae8aaf155c1c8478b8f1602f2806c7272019213e16b884ea023194c2e6500f8b121c5c3de478ba4321e2a2d8c7050b61403633485d4a017483c0075009a0120c1c17f8bc0a0132f3c1868bb29ffb153c2d648d38b220eca427cfe9109e3ff23d5c7ab1fd1233e2e0871f0e4a233634785489197136426f842a918b0fc40154851817a486c0c147ab90a21eac0c148bb848222d62c9819e9143134445048b38b320eca457c58b0765228e05b87889143135421543a580be0e922d8c5790b61225e0289216912b0d0c87748938aba49aa445c3812451222602f927a90ff0dec90f487d826e45f23b8c771232921ee078917882b704dc0ad4155826e05520acc13702b120fe17e910e830f04e40c34181827206020c1c13903051d1e39587468e931cac3a447458e561d121d3c37b074d1d2e395874a8fbb20fc3ee47d1907e1f423d9c83f0f6520a6445882890d3222c4444831911621a23c8c8310f21209641888248f4b20c43d2478f90fe1e3a3e1c87f0f85217e457885e90af22bc42b47f3915e1fca3d8c8af0f611a06462868090ab231442a480f918a203a43cc8cf10f1202646788088feb233c3fa485b919e216a2eec8d30bb920ae469882a902b234c40a478d91461e320f0c8bb03c10a6e466829a8f07232c3c14681916a1a0243cc8b30d01177645085dc8a53225c2944877912a14a243ac8930a51133e43e84ce905b21e4267482b90ea133a414c87b099d202643b84ce863f20b418f480790560c7a3fac829063d0a6e403829a8f1b202414d41e18fea0782007c78d001d1e2e3c5800e8f071e0c007478f8f1e003a3c8c791001d400e02c92709ffb017c92b4ff7827e47ea0abc55502ad3fa602f91d09fbb06d48d54fb58702458a7ccc38123013db62c6917e848b018412240f9822e03e20f7c14303dd067e0a0819e833b05040ce4177827e05da0bac13f02e905c609f817082e704fc0b9419b8282066a1cac38107290e6e1c0839a87670e0c1d942a9828a0aa2238c38708e10e5e1c0839687270e041c943998a020e62109c06104253ab61ac91a2987701948a04c378702457245fc32f06560bd2112c02b0a72067a10fc21f064a0892411c4d5085d207631286728fe301ec05e47cf8ace49823e2c35722251eee3e7831f111620b23d5c8310fe11b560d78c3a8c73163c7b644938b1e177c2a4400b89be128a002c00b1d5a00140dc8ff68863089c05e40059d5a18e47fb8ead1f3200c400283b500160f1c7fe83c120063fa47da80f50862123c250900f0aea0b6c3dd81150f8a1f0c418887f117e208c36a867d201a15ac8088723245510c600283b500163ab41e090031fee3e641e38ffd1f6a1eac1c0859d076615c42ca8599201e0be47ee81cf05b610c4909881d0922124c26084bd187230dc283900788f2220c432c8cf10c93fa61c0800b0e0e1c14806900f248612842ca83b2914f03940664583a23e0d82002cead0016) (q (ReplayFast.packedGroup 6 0xc1ed807501a23d7492690daa51339f481b8ef5035a3e4402680030306161486d52878006196c83452779f5e3bd48478e7d206e06b40188f91009a000c06a806f05f6227493b863720d2195c8678579079216b293bd06924ee433c77a8faf006239f481b908f035a3e4402680d500de1e74885879f22b24a04113818105ae3f52940c28d051607240f891af202949de77a8faf006239f481b908f035a3e4402680d500de0bec44e879d22161e7c8ac85791fba0f249118185202a41a42d78227051a0a2c180830502ba2c7a2b7c3df08b5127e2b7849ea4e700440ba5247838a05d2914c19f0f8a06828b7c045072939f673e9068a22715bc023839aa1ab00bc8e04e7d80063e4477a8e7d21aa195c94450d5800609042c981a5033e01940088ef5251242ec1bd8fd5034a3bd4026916f211e06cc80a92731eba00bc03d80d10a4b01c43cf879d23621e1c8e7922d017614948894e7d8006164c7c88e7d219e491c0e3865700ca42ec8b790d50f3e456493b9229098646da914cef50a96158c2af9229202949de0018593038e195c77a8f6d0ba240542a5855f245300cc9478158a2df3bd41da83bb24ee174273ec0031f223bd473e90d507920f0486290db882e42ea86acef5009a1fb47ae90d5202a00cc03a50d59dea070c107804302e615bc91390aa9cfb000c12085931dea3e44026879d2362435480a81c31cf943563cf9159211e3f747d74f198a7a14b435c4e7d833e019485d83c11121000e0018fd481d308fc07447ed805e013478c47a781ca0dcc146443181220002001ce7d1dea4a047ae802f0f4e013c03a90db202a3bd40278e7d25023d7486a8003219e15cc3d382fb113a10c486287ed0846100485d854b0a9a42ac86b80472452122c4254431886241a2801c48b093f011c42544318f3a1e1c8d8910b21b6405477a804f1cfa4a047ae87a721aa45bc7c8900300f603448ba90bb206e127c2cc81c30862067a8b7c79d236239f486a8003219e15cc20c91cf2175436e77a804f1cfa4a047ae90d50006433c2b987a70aa2108c86290db217648cc3d38e7d1dea4a047ae804f005e01d2211c02f0ae6035c31e842300e5436e77a92811eba45bc00190cf0aa23bd40278e7d25023d7401790d50ae61e9c039879f0f3a0bec8ac8787113a21f42d681f120d218dc86d84191f2201ec05e822701e20dcc1454e7d8006433c7ea9287202a154473e52879dea0ed400190cf078e30dc8554e7da5023d7400190cf1dea0f2486283c121764a1c01787a7009e01bc77a8003219e0f1c85583c121760f2486283b525023d7401787a71cfa1e7c3ce91592216056424f928d2522104424e5291890e0e4c2b5928f9f5e0adc86b449f8006433c86a8ef500ca018c24f528d9dea000c86783c121760f2486283b521aa22cc20c849fa06e4a3c7c8449d893e1272943cef522df03448b752818006433c3d38ef525020ed41e483c1078e431485d90ab008a498461b83950a9615ac80a847321ae00cc7d78fd5056e03d4915d22b02b14a0677a9281009e3f52940c003219e4a0480a8551250e1e9c77a80750f3e45640ac908f05623eba940d2870f4e3bd49408f91009a01d49408f91251a41a2940c0e100864a02946cef5009a010c00190cf21aa1e7417d910b113a4a3481b928f845e488a930c3d324c14a3686a8003219e15cc3d3820f038605cc2a5856d211e16bc38390d6a50f3bd4941c0311f5d4a068f4820f20d1000e0019068a4f7156c8d781f123d147be8f787dea4e315841f09260a4970714925526b8ac24a2a034c41f00d14036159900ca483157c39085cc87b701bc77a40038f4e43540018f5d07b607240e39015211e40dc2bf8ef5005e4a047d79241251e01ba920c2b1251a3bd401787df011e05528bac57f005e0344935500d8ab205621edc3db201919ae1dd91ce87b70f6c1da8ef500063d743d390d5080245d485543dba18a19ac77a80031eba00bc94087a721aa0f6c85d857d248145d61eb90bb22d315f43f6c02f01ae4702335c3b520190c4e14e82f681d303a414440039dea49ec001802d006649c480a4003800649ec33580ef25021e9c86a8ef5062640dc2bf91690f3a01d41da924d2176162c20c85d11f22158c11790150fda060a8b4d0d50afe000c94087a7221646c40c1822f1f22106485d924d239d0c4e847800324f619ac94087a721aa3bd42c682131f2245a403a879d0f4246c4410900321760f6c8ba913b1eda174437f82d1202a157c18982b321ad45a62c683b5249a17547b685d121761bfc80a854b0abe44ec86b82d1056605648b48312a5033bd4028804d206e084c7c8522ba456041293dd0d5038e40dc2bf8ef500a2072480a8033000619ac07787a70fda060c1178f91083242ec92688468fdb3bd401987ef05f601d41da87eca49b3bd492683bb008a42aa3f6c51708b5000e3d390d51dea431400181c9038e40548479037006615fc93d83b5078a42ac022856110963ebc2398fd501ea0ac402d810510261fb293dd0d50006071c81b857f1dea01440e490150066423c3d39290a2cf459c0aa4003a18a3bd4001903704263e4406a927b1dea084c7c8804d0b1a1e9c86a9281215600d4039879d2362400c85d83dd20194a06022856107c6212c25e85d2a4f73bd41da83c5077e42ac85d80450ac2212c931806524f5) (ReplayFast.packedGroup 6 0x128417b41f7864e0ccc1108e451bfa459471281f7022e046420184051c8238ec1c0802b028214cc717839707c237940e681a912d145966fe8e45022e04648b284051c754de61dd91c085bf0b7c11951a989d20d348d453778132048a9bac18903a14dce172937186ca4dbe40c88368bc7178c272536d89de4dae3958808a6d307a412b53678bee17c42a453658d4e1ad42a4536389de4d8697691850a114d7e36086930e194d7629b852b0d714d6e9a39359a26e14229abd34726ab44dc28553538f6622329a8c06d01bd4d3e09581ff8fa614220fdc1ff063207ea9a6d0fb21fe4c340958601269702ac219534989fa002c21953478686023c091509f89de13c45ef4ee9a13e3ba41dd90b0a68b0f141e18ef2a687429476f83c921514d0606283af08594cfe294838d0f214cf62ce81cca5cb0a04972533b86764baa99cc56d02ed4cde0c581caa66b063c0e553338c66095212cc6df09fe1d6a12ac25906560952998c0c70c4a09bc12b532f8dbe0e62996c18905f14cae311931ea6531aec17a53278de20bda688d3271a5e0c14688532786160bf46af532583124c8e45f8252a643158c0bb531f86b61d7297fc4e725fd4c76300817906a6094a98dc59703394c6623680f8a62f052418685a71ff14c561a4873ea62701840cd5311a27610b2987c60b261b13dc3a5530b8b4e419a984c2ad104d4c1e34d85a70e254c1627f9192a6070cfc0a4830d058102161f88084a60315a40b952ff8efa1cfa91cc53724711a2639586c5052647943a444718d1211c28a8c0ab22a14bf635682c6a5f7201411a52f98a02464a97bc56902e14bd6370875a900b1f6c40252f38c161d1a978c7fd0f2e0492977c1710ada15a43a052ed89de40da975c1d703f94ba60c5802aa5cf115431280c7085d4b962e381d2a5c71dd4970c6ad0e794b7e300874aa5bb131c23e52db87e2030404252d982f24ac296bc19523f14b563c78876a5a717e42f98548a5a313cc94a52cf8b4e4b2a966c4410c894b2e168817b060e409c951908aa34f44b432284c9234e22aa463c50510d2231a964c15d053e0b12468c45f0d8611f44688748a53f139c1a784fb0eca0d6439f875b0eba17d494f4779869e1de295fc09d257d4b1e0f18261018e18cc1ad8256a58b0a74961c15d05894b06305874aa57f026c01552bd8aba087295dc273257305740e552b7853a0b2295ac5a720810fd61fa8478a567159c4254799857a1e6443552b18d760be2957c4f7206d4ab6273873ca557169c38852a989ea043c3659114a54f05e417352a590321f5a3bcc4e70ef14a8e2c9819ca5431d9439f50ab8d8a1d24855870aa53f163c8c6529da1f61d2a94dc147218911a623480f8a53306a480e52978fa221aa464c83d11911de63bc9222a52b1b0c3a45293843615a40ba52918b4e1922947c15d25124a36398821ca513057416352878f2a191a941c3ad0a914a0634882c8a4ff05ec173527786520b22934c307208149362d3870aa46f01840155231846e200c40d52238bf61cfa910c8690a0944b6896874aa34f216c2055187900608ca8b3c74921fa04aa86dc58f0de9372e36286d11b95435e197821ca19f0cac10e50c5810e087a85dc4c9081542ae3c988d6a11f20a446d4faf81323eba242c48509c941a63688748a06f1b143a44faf8712400c7d7840ea02b3ebc2045003867e02647eac10302493ebe42f87cc9f2315b40b84f5d8d760bda77ac18904a139f62b18170912f024c05a812b234e1f863d887d88adf158493443dba4ce1f8400040039dea4a0c00183db084a42ec77a841b218a0efc2b748478d720a748c3456fa0d239f41ed8213206e225c2b780031dea109442390ba912f000c1ed88971de939f61ed80031dea39f444bc053112d39f61ed8003112e3bd49418ef5219e0f042bb92331cf939fe03092209cfb15bc03a8ef4916b1544019879f0f3a4564885887d02b2488c19f81d7100f15e40289223100e0612451c8010469201e14982351006201a44bc4252175155e23b85568adf0f6c00181a50daa15bc81b46d580c222d22b7d27f1de90f6e73e90371dea3e440268faf0062423c0d683db019e01bc1d08fd48a3b010c0b943a18f3a0e84885879f0272016c16b80f50a460604451811287b70f6c91b906887b73ebc77a908f1cfa40dc0d680311f2201342b7851d07b6431406a806f0f3e1e748ac910b030641a41138e7f051607c444b86d5202939fe9188002912f3bd47d780311cfa40dc84781ad1f22013406a806f0f3a46c41078f5d080242ac61b83b51fd20f5485d43db8ade148428e8faf1dea423c73e9037035a00c409c8f91009a39fc943906907b601d444b879f0f3a089c114915922160a34145818503e20b4c36a9015041e05747ae807b01a21e2408d80fb104e2c7c41983668dab0ac40aa43dba0d23ebc943856f0a963bd48478e7d206e06b40188f9100060ed436a90cf0b0e0f6c2e8879f0f3a07248ac910b202a4a24158822722cd1b561da854b0a9e15442a690ab202a400c86b456f9f5e3bd48478e7d206e06b40188f91009a49dc862928721b6433c36a8075078e42ac28b856e8dab39f481b90db219e3bd48478f91009a1e7488586d51fa9436e93b90c520d23ebc9438ef5211e39f481b81ad00623e441ed879f0f3a45648859281044e4a221edcef5009a)))) (q (q (ReplayFast.packedGroup 6 0x137405291d903e208740088df301aa0f140268213034a06a471a8423917610ba109c55b008247148d740e3830a38ac09b8e070232391407180a503e2108c0318213019a39841138243047e01042ad8e7b1c6a15fc6f981a900a237b48d74423826e381c72280e3030a38ac21a84231be6018471a81a91cd237cc1df8e21109e3962211c4e309ba046406682430851084e09b8e07008a0e0472280e3014a061471581170232018c066802b0c22090c11f826304ba39ec71a856f1cea06ac31e8980830b04dc7038185041e39120c2c0430232029a000c1b9000104de09b84011cc230dc25d9112826f37cc01780d7030a376c71582131cea0f240db8551026e38d40288423116a01ca09bc1851c26021c08c8061026e08fc45343d7847e018445d8e0e84270614709808707ae38d4109806100710f5e71584011cc221441998087064e088c6f981a907ad21462b083811be6138c26b808709ba0cc427083b5077e48bc1cb8f991cd2438400880170b1645cc24588cc87af37cc0288561005e035c0c28e13010e01cc3ce91b107ae0e5c8fb801101ca04da1ebc3d71fd239a2292c1a900e506166f980ab086a138c04384dd030a149401c806508551496055843509c613742178e59030a00bc069807b010e48bc29281a50386071c3f68e2b1cea1e7c8ac8fdd1c391496120804d1bbe39a4710837b0a49061671a8185035a39620c2ce35009a034c03d808710a239ec91787ed238e0612917c3b5077e0f241e28e691cea39842b0928b1f32004409b88d30cae12a4917418580f6013471a8e21027200bc3f6879f27120614291878901ea38729c4c2d71cb12146117857f10a14a1627b812a9c1f138c26e8ddf0851380e0d580049bf344041b24def9c860f0471e4ddf80ca4a126eecddf1bba03440698dee9bbb377406a8e029bbf377c6fc80d71c1d4e161af8134a7070314079534f88aa03ca467c55d003e008419884e10b0e233a44cc8991be102a62ae85d080b700e46fe805b1c1a03446f2405b8096018c0308de51c7a38bc70f858502720dec0178e191c6e03d40d6805b01521fa2959c383085549f61c18428a4131d8439e51f781322bea6f5cdeb0b99459e350868ea21b13dc8b3443187be10c2877c58b086537ee19384d70baa1c949a74deda21a060a6f5c32709ae49f26ecc033005e37ea44ccded077237aa33dc79f00dd10c6245839283ef177c8e541f39c7605662b383968077177c3ae403983ee390c01c88071bc900e60fb8e430072153c01d802d1bfa07cc1da8de5078e0f241e08e3b1c8238f40238e2507264e440ac87e505f64e120f9c1f71c8600e46fe81371bca10c40f98e368a9f153c2a88e3b008e38922b8c167043507ce17d889d0f3e45640f98e3b080239042b885730aee391c20b8e3c8ae343bc33d8e4883e7011c7128fdd1c3100ee01c81370ace15a40244039807207dc721813703e638ec08c81170ae200ac6f28dfd0cf6392401d8807837238da01dc3831c7a0ee46f2803b1c3248242ab457183ee37f41998327027e086c721813f1c4a050471781ab039a02644b441f5822e04642a191f683e7159c1ef8396807307dc7218dd91bfa04dc08b81191c824e0c015813f0282389471780390aa215e40d5857127124e3c2d6889b113222748ac910b05f646bc0ac81f503e64e4495983d51bca38f48b487ed100d4e462458e19056e39229c7c3c91bc94e2609b81f71c86046408b9383005614cc193813f1c4a15c47208611066239343988e4927120ed41de85a5109638f41d98e19059a12a415b8a0ea7133904721863d027e38940a08e2f035637f401c8dd91bca073406b805111ce01cc07980ab116915c672085711bf94e0e7208dfd070215c62008e3a83ef37f408b81190ae207dc01583811c764e242b88611026e197c19384d707ca4e3493ed37b269d07de1938333027e086c2a081370aba07dc2ff4611822e046493e45719bca15c43088e3b1bfa04dc9c481a50aba197c1f285d126f338dc2c681ad1c5d482642287a5086119ee3988e4c8ae3184471d802d1bfa0ccc19692090ae2161c2c6858b04a638f46f2867b26f148263088e3b026e37f4904938307ca4e262008e40a41338643088e3b005a04dc2ae8dfd1c8e4e246f29387271a390406b83c522d238f41ee85d324120714717538d8aba197c9c5c3e50b994e260248611826e15740238e251bca15541f1861103ee4e1c2e65383802e00642ae833109c2233e32585df0b9a233c2e8534f8e4e1cf2904c051115e45cc70f848f1c9603d49be82e30f820452308ce191bca16342c585891c5e184471e467b8232033c06880cd1c1907de32e8e4c826f07dc9c18e3b008e38946f281370aab06cc71b413783ee39146fe93831c76011c01681370aaa390c71281570fca0bec6f293851c7a0f049a74137808e38947228dfd02ae1f9417d8e191bca00b400b80190cf64e1409b8e3d0b1a162471786119c96184470f467b9bfa39142aac4031c8104de2b08e251c8a055c3f282fb0fbe155409b93851c7a19ec32a9209270f1c9c726467b86f6391427184dd09ae13848708e470a9217642be867aa70b106470f8e0d01a24df29a7d34f02ad4e0e6fe84051c894e060278e1ea6ff024457d537d809e01ba9bdc55f0e4a17329a7c7e505f610c233dc67b0f094596278934e87c3) (q (ReplayFast.packedGroup 6 0x38ba2b9c3d30306138c26e84290152060c71e80e301d207cc1e98e4100020f8c71d80350ab615cc72585810aa2470406780d51c1a09348f545738ae6392a2adce4b0ab6035470680610ae738bc4448e1e8ab7494c725455180020f8c71d83d31c8210046fe454f8b0e39341edc4e309ba15e4065842a87a700041f280e30306000432f84e309ba145c22d80ed01ce00e4467843283e70ed41dd81f283070f6c1da83d300c638341c180e910a238bc02880010152038c4678e47030608bc3f592190a9e016c3f88dfc8a9f0ed41c18851023249e471d83c51c82197c6fd80a70432072a1edc3d300c638341c180e910a238bc02880010152038c1ee88cf1c8e45d40c18dfd0fde201c17d8073019e47621e9c38301d2214471780510002162c05480e3022e046401c802b100e49e409f8e3b1c4a156c1e980750f3e456442791ae87a715741da83c51c82197c6f540e98002038c0088039008a38ec07483bb078a38f4720858b270e4e32074c011007238640218e25008a38ec01680a91c6e4e04074921d0fc9084e2c287aa81d3156c933400181c6000407483b50f9e1fb2074c0e91c85073609f8043005503a600083d301d207340718e3b1c82159c93041cd800202a40718119039a004402591d9014e033c0f882190425073607483d30a9e0f6c07483d3070600040548333065a094c7178e411c8e01442a88043039a0f6420c85f3183d154605481170232476401580a7019e04fc0f88213842638921edc3d3000203a41ed854f882e39021edc38310a2010c199832d07b6095c0e98dde87b70e748a240e980020f4c2a880e9008a15cc02180a91c4a38ec2a78e1907b638da2b9c0a9019e035471d8e0d084a391c2b9863d1ffa226c8ac8dd9014903a61e9838310a2154400080a90232029c8ec81f1019e03a443e87e505f601cc028804d01c2382a074c0e3023203a22a8c001100e038a1e9c00101c60f4c2ef80a901c6046471e80530aee22d440380730f3e0bec4209159113a376405380450a9e38ec70c85ad0aae18dc72487310aa1376605480e303e2086443e8e24900f046440348b580a6046406788b5005a028245ac0cf0232028406788b487a700041e980cf1c7a014c8ec802d116b15dc05480431c4a02940f891ef10f9213e0f880a687a7000405480e302320f4c403c02d100d210e71e814100c2470408b8119005a00d401583811c75201e01980e99c4a0864053400181d238f401c804b00b602a472183c10aee43542bb83c12466000470045798bbe1d34326863487a737bc71e8e431c8e15cc8e041598de2128a074c0e9007201942bc8063002202a4071841702b2201c717415987a60562403ce471bb200e4025805b03061fbc17d80730fdb390c1e38e3a830715fc0c185f3845e38322bcc03900c6019402580a901d2105c2bc8e471c7638bc7068e431bfa0f1c8ba457987a630da074c32d0072018c199806504a2007c05480e31c5e38347218dfd1c3e39042bc802f079249d43f68e470f3a0bec2ef85912216227420092251c76392c4458e490a9a16b431b86350e9a3932054c0e301d237940548555900e390a054c1a5064e135c054855523061c6c38b873c8aab391c0d285551086379401c85f300ca38f4054884f0b1215741da88a78e3e174a427c57d034a15544218de51bfa00bc01c804b00b646fa054cde526f202a22f9ce2f035a38da054c555034a210c01c801124aa157401084e309ba02a48c185d3271a0f7421440a9827e157419884e10e4a1a3c2a485f3098602a2421c043109d15566f285551c49108e9b282c881d303a407143d780c2229a0b8c215014903a60d28327066203a445a8569042205c41648843119a0f5c21148438cc215bc3928842919b37b46f88de3035e37a2211c4e301d222d40d284310022137421148b581d2069427184dd1bc20f5c4668de91bb622d46f848cd81d206946f083d709c6137446688b51c25233607481a51bc20f5c27184dd119a22d645a83dd085537867108de11bc6069c6f443e19c1e37cc6f840e981e203a428b813506e637d2074c665034a38742b484310422010c0088171034a0a24113828f064e0cc41648e231bda03a445d83e106e639721f0c1b91c0a384473b80d100f601341f083b507b21ee473343e189c613741f084329bdb37b47034e2387ca1c942ea4e1d834a38741f288b51c4338840d981ad1c45388671881a91c4d38764668e139caa06dc71348cd83722332707ce0f1c6606a47144e0f836206dc7114e079caa06c47184df39bc606ac6f043e1834a0cb419881b9035a38cc2cc913b00ca0f841d94ded837206b47194ddb836a06e46f048cd9be206cc71448b58cc2163405448a7823208fc066484f8ad208640b9456f8cc215742ff4551864e135c2ff85650e7910c61089300826f156415b922a81c739140718e6f01e204da1d0c56b086106161998327023202840528043043904de28b813506e63a02071ce590aa20e0409b8e07008a213c4288e351be615bc0718e13009a03540c28e2b0066388470e83a100dd214608b81190282019401545518aa2213e07184dd09c610d42154551830a38ac730855b0aa2033c6f983c50ade38741ed8e588adf069407181851c5610d427184dd0352391471a80650845154621a84e31cc2038c70981851c5604dc7038333064e) (ReplayFast.packedGroup 6 0x182c97d5407972e4cec63544758e56358c5e5847507f213dc267540581b206b4118540390660da2a00cd05267630029cdcca7194602449cd53ffa68e2e5a9fec34d256d4fee2fd87730aad4fe641a93f78f9204829fac7470e0a191a9f9cf3b01a23e0a9f8d25926754bce36292f2845708ac3a353ef86d220d43e493ed867a048a9f5cdf1059549861489260a7d318043a253e7a4564cea9f2c33b06cd4f8e3b09142a7c318bc3149030a7bf0a749eec6ad069a0b229edc3590dc20bda01dc2cb059215a4194803b0bfd1abe35793d982ca0b2a9ebc62d0a914f560f59144a6a310ec9a84579888215e29e9c31904614f463008236a79f1aec3af53cd87de189c2f253cb816a3e0a7f4d0ff016a3fa4265812aa793341460092551b8d4f1e399911926c94f1688c918ca7871d04348870aa4c349840fc53c182c60b129dfc73105914ef69a38c8aa7774d1c65953b98e620b2a9dbc7310696088c9dac32f05894ece3109288a7631d8c8a153af860a37a619e8de8a75b0cf471a8366a757167438553a986d220d49d3c7c9274b0cf42a753a3a55e2e029d0cced016a2f929cfcc23016a2e029cec3a908594de69bc8c8aa73710ec9ccc389081d2226194832f11114e5e7ae85aca72b171c338539383f24e460a382caa1ab051486a538f987222745c05151a61a4544942538d880a41d29c4c5e724ad4e1e19482c4a703079c19a4fe9a1fe1ffc7f48826a6f332d49578b96a67713dc7375327896632aa447c89d111d4c0637091d2a5ff16740e8528b900608da90cd2191a0545a60b49168a51314043ae5121a2421f6293ec10f09ea49ee1b09101025148f640a87ff02f60c0c91e52798522209a115c31d04560b9a438c0cb10e149d608b829f22210bb6118831d05d949be0b382caa4cf3dd49899018a4c3051c1625255816a38ea929d33b248f1fec3e65233a48e48cc62d5247861e0c0c6b7523da4fe0c74118523782ce476a919c305187148be88f8366a45744041b352258b9209a49ba521d8bbe087290cc0b517fd48160ae82caa3df075419a51d38a021d6a8e3c305179547161978325058d470e73d91c1865e0c9416451bf85421a3a8cac9a9135a15228bacaa715561522351c2a10d4646228b4c6af059545161f785e4a1ab0a7c0155069945e0c0c4bf5031869644448938ffd854215227fbc66f0cea17241424fe984620b740934e418dde390273dc2531cf6095a7eec32f053e096c031802a9deb449c8e183349d03010c92a4e7b80c2068273bc4ab1b1939d615083349cdf02d40954e69821e049a733cd05016a3002709c52f0a561bea166ce130599398619a912703ce152272cc38524f939560b4821e9c07380c8184e4d82f6408a724c31d0465391e0b3821e9c8b18bc2a44e418dd2152271ec6e1073138ee27a812a9c6f0d9471ac8351c671f242a74e2f907a0d9a715c27502ba38a63cd82c49c47079c2f24e21821e13d40944e1f853a376270ec19705e9386614e872c9c270cbc1114e11828e07ea372c6db0dca1522707c6170c3a1522705c15d03a5381e27e842e8c3f078c10e46198c32187c2a447e78e561f9a3dcc0590f71381602b91749bfb0ee48ca466b80a619aa6fdc359264d1cbe018937c8e5b0d2c94445dd8e5e1772340c72d0d0121e639688788f1b04f43c6429b827a0a6a0f0c13b03c11eae1a193768b5b13dc3a44557869a1eaa0b8c5010b5903be0778170807f00fc2ab4df38ac6491a449c58d112521fe02e887e87a715a41e94851870621426f8c047247937be1a492fe916701944594ded808e3fda249c3552326124c3ad4deb887a142a6f4c365223e4dda3e7cc370f9e086a6f1c51b08b5376e1a686b7059137660c491f8919f13cc83448b589f64812453c33b06c1227627b90ff21f604a416d8748913713bc2844889853e18f243ec76f2325213e27685088937126c094484386560c84139821c900f0c0c1b447e182561f8406e47f189e21cac28587e71102180487f9199015604aa3f7c5090fdb46143a447eb86ae3bd23d5c6ad0e751e6e197832302ba087231ec25304ae01fc91b46118696435c16345f38696057486b92888b5b18b436e87568b0b110406d457d812215e606d87ad0f5e43fc42d90bb025515ce03081a28ab7189c2a445518f3604aa2a7c0910245138e1ad86230eb10f6e36e926e87a7010c10c8176874b15940fb424d8b12229a0e6c11702320732109c4a10df107d68a68267034107ce355873c800300046f24183822e04644b78971005503a603080cc80e700848e9400181d2000405480e3030638f40f983d31c8207d40398e47042600e42a7855a842703a40c183d309c613748ec80e1085501ce07181f500e60f4c72080e9030638f40f98053015204642be91692382473c6fe80cf01aa21243e7809f1c1a456471d821924f638920fac02f100e37f2039c3d31c82038c07481831c7a07cc00080a907c638ec01a80730b12156c308407387a6060c27184dd0ae601cc214801f0042038c19384d70bbe0f6c8c64073800215cc38f855107c638ec01a83d301c603a40c18e3d03e6014c05484e309ba07d410980730f3a442c8d883a51c5e10ac07480a90306038c71e81f307a6084c1268e470afa210a126c119049a038406642139c8238f402984e309ba033c06a8e0d23d610a4113824d0426))) (q (ReplayFast.packedGroup 6 0x42ac6f248cd8bae46dc466457d8d5a155c2f386430816167426494290e51080e2c9863481d30d2c07483550ece0dd413c8ab5040625fc4bd939f170215f462c420381d21d9c55a8355040628ac4aa895905da2f2a515c0e906aa1d9c1a5837504f22ad41018ec5287a38c405a8a2b053a3ab45538aab0b4e02448314aab9eee4f22553caa715560bb2515c767156a0d2c1aa8a2f145635b42bec4410afa179c39d93150d4e13443ae918f27ad38c64ee89e119aa0bb6280875d0eb6189c720420381d21d9c55a834b06aa0dd413c820317562ffca1f8ec5287a4b3c600420385a2506455a8ec5287a3c0405a817b05da373c1018307052248c2176c17b05da0c1c2d3902685db02d417684410122043c06d8dc70f5a13fc3ff93d10eb9080e6e7830701223c8471882029e030d2c4ee89e11a06341418385a701223d0c10a85010e76463c3ae8e018c5a4d9255ac34b0d6a17f439d40e981d20dcc0748279286a03a4780836b04f23b1455a8c0117fe2f2c04885a7053a43ba55ac34b1e0203a413c836b23de02d47628e01156a35c455c8dd1053a1104048857d01b6179c3d6873b262a43fc26b9255270237249b286f305ed380605a933b0faa1f643e487b1100650dc14e834b235202442a780d9063208c416282c9035a05a4100820f0d4e380442351ef99aa340c762829d012234142d390efa83e418c855c58d288d418e7ad8e7904053df62c685ce9e0303a41b98f0101d209e47628c0317562ffc3058b8105a23004183909325464f3a780c0e906e603a413c943505a203a4831819d2626066c2c6801b002209e40678f7d1d8a02846838dd11ba6024405a85a71e01418e07490631a0e09e41688ec5279d418e0748f7d84f23df405a933b02f61f543ec87c910064f4c2a74f7d89ee0d2c68180911d8a4a2c2d3830721563d2434882150e753b16356855708eb084416540e9869603a44aa89591756300c5c0847517fe182c7628bcb053a0d441ba87771802169ca0f945d28620b22762cb8117560d2c168817b1d8a40641838c010eee0dd419480911ef93b160ce92a30b1a3b1482281b920c53df61a590191e3e0c1c60086ad0aae3dc610c82c688eb2e041a580cf0ef617ec1ba832b06a208741108bcb02ce02847b8801b033503a6877847501d250cc61140e9a1de11d41a58f7d0eee0db4a1b829d01d2341c55a8ab91ba6374405a85a7283e51740cf943100c20b1ca13945681d30a741a580cf283e05e4a1d80b5267603a43ec880323dd50ee0a0829d0696033c4f08d031a0a169ca2e819f2862006c00882c7014205a404885cf1e6150c635a834b26ca173c72193809efb0dd41a88cd51ae2505c6b64f7781223d96220912088eb0d2c067877b0bf646a41ba832b06a208741108cd51ae2059c88980b52676476c7b287dd1efa11d47bb50ef819e50c46118c5d267613dc3ed88db286a25ec4bf834b0ef617ec9fd83750e764c5462d832b0d4e1ad426884d50d8a0874110874502ce18048ed90eea8630b44a18817918760674951931b26261634a2c80b5287551f63bd85fb0ce150c61688f7128fa51fc94583070d8a412488692190b4e41042c494310ded51fe683944b1ba54a2e6e78d0502f64a2aa3ec34b0d5a1ddc93b8374a8d7024408f4f7185a20d2c067877b0bf64fec39f83750e76134426a832b0d4e1ad410e8221027e059c05091db004e3dc4682830721de44a4a359048a1df19c42f290ef0a913dc6168817b1ee151ee300930c9d93412476481b920c94e1e1a59386a8f30eac2165471a5a651368a285489ee33dc4a26901928e201b40dc93a10b8a4072a3bc63304b5483627b920d261951d66b786c31ad149a65ff8bcb1802169c934547389563702770c3b91dc151b6008801b069605a4a36547182f63aca9f9d3f31d9551be9d98c58a8db028410d546b8d8a341aa34d0fb119d519e14e945d033d519605a8bd8a8c740740dc8eb29d2b3a5477e80d71ef1518626884d5086547be8f78230a86750cc62c5447a88e173aa2fc6670ca610b2a23c34b288d515e74a94571ee937962aa8de4a8bb165c17b545b9d2a3a240698ec0a8b33a54933945783723deaa2ac5b70a91514e2c4875ea8a302048f58220a89f1b14886544da73e02d47338bcb289705ec1839018a8930ea4a07c4fd08513a66a078eb89d273a4c74b81b51d31511e0b4855f058d385670a8df501a23822a1dd34928755116300842ca88705ec814543d8b9e46dc2c4875885db140417653cfa87a40a41838dcf1802505c6e942ed824e1f643eb8803103208dc1768601279d510622385a50c8d50dea1b8cd4a87f180497c455b8a0205c42ad875ca87b05eca1b543b99aa33ec6838bab287313d4467810f241950de6b68bcb282e35c2a1acc2318b22e04a19d41718b950c629785cea85f079c8a2542da0523ae40d98fe0a85718043ae54298d761d12a13c1690b9d4a2e05a933b0c164a2c3ec52318a021d6c3ae86bb0c0248c493f5425819e1f14a11c00100b638362f3818481d304640748e0ca8430d44179541f853a0bcaa0ec1e304a2175c0558601282b5054942541b8156189412b5419a5464c6c3ac54178c164ceca0ad0fd26194f861ad93e0a82713cc960541186b24ecaa07ceb103563bcaa06c6f10ebd502e0bc8254a747316c9d18c38a813096c0e18256a5f7) (q (ReplayFast.packedGroup 6 0x21c4128808525d152066b68dd128ba2ffaa3fc18d04a951ee3688744a8cb18ac3188548a8b7516ca32545da1f651ec39590ff21f64a1417080ab28ba209aa36d0fb261951961a9834523d2516412b545d83aa095a170c4f70b5a0b84094545b80860b2aa2cc32f03d24f0404f545784ae09442c981a0a4130d3435692089d2b516c74a80d101aa3cba99ec1472679514e2f3873aa88f029479d543f8f924d1aa1dc6c51a9d50d60bc82f2a73717b49cd54018ad20b1a9e9c6bb0e114e6e0498578a72f04fc0a282c6a727024c2c25283885e10b41f792828a3b49e428e82c4a5f750046e952f5a1f64e5a96ec35925e949e6162856d0591498635d84a29c23216c4328409099a11e2169c2d3267537fe05a92fb26750b4e3ed831e80770d3416980e9019e00ec708926125ba0a2c9cd808f03ae4e4c16481d7011e0d0c06780a51bfe49e29cdc03b27a54b761a6876327a60d0c04781d727260b2414890f3104e1cac6cc52619c2200ec1a682d30e76179ca1893d29c234b7401dc34d05a638449cd803b0ece50d41a1808f03ae4e4c1648291104e1cac9308dd0a86b00ec708939b01d232cc3b38cb7282e2e5a867cf291e6e3cbc383845b07ca3cc201dc0e91c224e6c1a682d30e761cf42f384d1286232cc867803b196d433e04890cea7374e6c3b380e918d64e6c04783430eee0dcc5d58d071a0a0b4c07480cf014a153c7948f370f8e1c0ca19d0fb0b594e6e0748c6b011e0d34169873b2723179c9a387cd0ff64e440fd4e11869a0b4c3bd873b0e7a179c2688e1128624e6c9e4865110f950c61a1808f03ae4d1ca03d24703f94e6e169834d0ef61cf426a84d10e7617dc2f885e7235203a465b939b0faa501a9cdc0e9135226b442d939b0592113415085491c1e0eac2144e1185a60d343bd873d09a203a4635808f268e1f1c3e690ff0ff63844683862110f93846169834d0ef61cf439d85e701d231ac4f089dd09aa13442fb8bab09ee04ac05594311c220b1aa18c32905420dd47078665085d50ae0bc82f482fb05fc0be92d4845743ec40a822b104d509e047942583ae07e29ebc6bb0e8d4e4e1a187f727253fde2598cfa85a70b4c7fb93d3011e0d0c9d68ce31b2a49869a387cd0ff617b49754ff785a6498496e93d30686023c0eb93470f9a1fec0fe85e7275a1d8c07480cf14ba2964a328895086a10ec6bd8e011fed4b769d68ce2a4c30b4c07492dd27a6075c0478343069a4eb46cc872b268e1f1c3e688270ff649829e9c0e9275a326296ecce321e631aa714c7c70f9643ec43392dd0e9525562d2864885a738a49eb82d327a625544ac9404a7a71d9c1aa81d7016a4f4c7f4d0ff0ffe04ac11a84eb28550b4e71493d703ae1ad435386ad068a03a41698fe9053a0d44a128c0327fe2ffc3e3860b21f61ffc119874702f24ca2a12c0b503ae0d0c04794251ba24d1c44a87c70f9a1ffc3fd82350c7607f2a12d33b0faa1f24a0b93ba9fd33fa46008c0327fe2ffc5e587c721f64bca7f4c1d706863fa49e9c7c7268d0b4e3bd82d306ea09fc0eb8343011e4d1c3e387cd21fe1ffc3d887fb03fa07e42f3873f09a2135426b912727a625645c0935117ca509411881a901b150960558e0f089a10ba9e9c0b5267608c406c81a918b90b4e1a880cf014a075c1a1808f27a650949a387c70ffe08c47f48c0317961cac16988269fd343fc7f4933b1ae1509605a8e6718062f2c9ff872b060e1f1c9cf882704fe0b5478653d79c521ab44ee89e127ae50163b38e0125f14f5e9a387c721f634145d58d070b5a1aec3628cd50f6f0a743db53d386d63ca2714c0e9135a26a45cb8c6b016a38a46599417196e0d543b393d302561f543ec87c9100614043b383550eba180411a83190a9d4f4e2758e010eb938a607480cf0ef6029471490fd86aa4eca714c0e9068a1dec6358b970d5a32dc99d8e2904fe0dd41a890fca7a3165c37b4e298faa1f242a783190fb2200c3d8809101d231ac5cb80b5182608c4714817902f63ca4645836b283d4f3e14e8dfaa317462c03a53c986aa1dbc1ba50fd996e501c87e9378a70f3fa43e35299a48e07e2946c35525193ade2b2855f0cdd3ad60478cb69d4f3ad475381b51d6d4a363b793b29d2f1f343fd81fa81af035c74b528ba1fe4cea934c08f1df948c62c39452a3df165c39451a78d96126e22f84f5093543be0f1825d0439433e220860b234d38063138e00a1570574831c6ad059540c687480de9eef47ac00891da9e0344ec2194aa7954e3fac94c8ec2954f2a9c0d881b71fad3b162da86729d670cbc161821c9c63130c22d4e298a9e024418c940481d303a48aa4de5a7720872074c0e9069609c46f2837502ba4ee40ae834b1c5137960ae938695571dec2fd90cf06e92a9e75481ab1d6523361cd9113008a086a074c34b01d20d4c12f83750ece49d40f18aab119a25fc4bd8c5d1702507443882570b2618ac9b282c905960cc40b49030919b03a412f942501d2078c12f834b06a60dd455587670ef61ddc93a80cf119a2a9c0a282a11bca164c0d0801b004251b40fb80a124ad379612f81e306a6466473d853910e12aae1a58167251a49ba553c1e30bae2a9c5559269283a374c95a8dd095570d2c8db918302d20872553ca2b283a30041838bca9457374c1838d70919b078c1a583350002179c10e8169119a) (ReplayFast.packedGroup 6 0x4e4c6818349286e1d9c1aa89e113ba2eac04783430a021d743ad86010c5a189c35d918d09d24d1c67a87c70f9a1f2c2f6844102064e6c43687fb10be1e54407840b03fa190c20780b10992133418e82bd0d36399c6fe8259092e33eaa1bd393068650dc2a754db8d2a1a6429454d989ee43fc87d812925a216b43628114a86f0d0c3e387cb21fe43ec40794370af1535e08182bca86f2eac68387770b5a4bec35d86c30d8a33eca1b835105ee12ac1488cf52863040c34d82bca7af13dc095943f0fa94e4e9c9876706aa14043ae8601114648642f69430a72750fc3d793d71806374405a9392a7af075ca1f88010faa23541a1933b17fe182c1198179268e1cac3e3882705220a4c5e5835127ae0bd2878d0f106cd535619182f6a9a71aac39c48a383ae50fc45154d18f2e153aa67c4bb1af547ee15882af23f607e2a23c0cf288d52ee19f94baa99b162417c5247a5d6491c9bb54cb89d21ae2a0dd28528360c94a2c510186ce4404710532386ae062413294cb0fb6236c2d6930d0d76180499154cb84ca532694280ab298f53043f554c58956329a9c2c0cf27094c061ac9300a98738847fb54c1865e3762a5fc2a31bb152ee3e387cd104e1feca5d54bd85ea05e411954bb863a0ab40fc54b98ed6450a8f1c6d123c6233aa5bc0fb01fe1e42a5ac2a3066952ce0f19125043a010c2b1817488d30a8c23454aba90252aa0b7c1491e7605bc7fa54b198fa0c3465a54afa1fe43ec97a832f22a152b63059092a95712f46e054a389562fdaa4cc4ab17dd509ea409426a91b158c10f4f6f83663dbaa13c4bd19e94dc60a49426907f4dc441f548b89663632a40c34102060482a3fc4b31a69516e0ea8220a54b0c346b74579819e15e2922c04724890ba608784f505d24a94094545984da0d4c1ba511b86c2446c15d53ff82923fea9ead3d51a2a0c246a753d585fe0c0c69053bf8612412a9dec3532723097c1ba538fa25e0af29bcce1506694ba6110821d0086497a8f6c025002e02828f4c0430589470e8678dd30d963722867c6c50da2371a7eec08f19313e16a1988329e373d0476880d11f0939163148e449d6b10cc1d4845a8077033c01d81349d230d3400c84228af30294074c0911e9100ee01d80e907571d9c8a140e980760eac70f803b06a60d341d5826506ea1ddca5580e9019e15e42f3873100020b3c89393d91d223ad455c948b05913ad606780e900760d341d58353295609941ba87770af21cc416793d91d22179c00091270e6a3c6c197829f1d6a4ba278dc03b069a0eac1a994ab04ca0dd43bb93bf0af13ad64ac8a2f2872528a748c2650bce00041a9945b28b228ac8f48e7503ee09422bcc0e9019e15e46e88eb5196e02947484579812215e2515c0270032027a2bcc8b1034a0d3401d80e90556033c052805b224e28ac4d689ab134e2e5c6458cb526f2329c36288d5221a1f2405580b1015a51ac07e81010f1e1f940aa8579065e0a7c974825702c60b3c8f68f1a8af30d3406780e9014a016c893803b24a215e2515c0cf01d202945158f289e0351743e34a2b819e02945158e918bda3cca515cd6d17fe4eec2bec89d0f8d15e61a6803b01d226b45cb8c8b196a1b1488680ab059249e4353936528ca51fa1d5c0e900760d341a983ab0afa0a74a55857905921ad43988a2a9c1313dc0944a2b812217fc70492508af302442bc457d853a14722bcc0e9019e02942bc8f2906e63d222bcc0cf01d202941a683ab053a15e4a55803b06a615f41b9805b1d120cd40ea8a2b06864d1c3e387cd291a1fec0d981f8945700ec1a6829d00b6494489380e9019e26b46598cb5283e11040cb9365219d15f61a6829d06a60dd498a84d7047a507a1d5c3ab06e652ac01d83530afa1cc4074803b059615a42ff85350bbe470a2bec3ab06e615e4a55803b06a603a401d80cf014a02447998f290afa0d0c9a387c70bda5202458c34d0d6e1ece27487408afb322c609830719690eae2bc87b301d2033c0528091075631745158f48875703a404880cf014a15f41d585e71e924d1c3e387cd0ff607ec0d9938e875703a406780a5012215f401d8353069a0dd498a84d109aa135c7a480e90122033c0528343268e22c43e387cd21f61fec1d581d503f206cc9d143ab869a449c39d91a9066a0b0c35a86a700763a449ea8f010156032411f80db086a10a472c8fdd26ca01241d583929d2351944ac889d145d22c63d687af0f924ffc44e93bc8f6703a406780a501223a422becc8b182632d41838f488af352ac01d8353069a1ab43bb82c9065e0a742bc877729321ab4048857c8af303a42bc8cb71ba24d1c874949e8af31ab404885790afb4e442ab4579869a1ab439e84d509a2155c2f380e900762e5c65984410af2037c05587ad0f5e1ecc78090fb10b622c4300857ca95700eca54c3530ef60d341368374a94f11342da83ab07cd52961d49348a55f43ec95754a3953213f488c4f019e02096aa50c1af1d71527e220809301bd5276a1e949b8ac6157c165549981d2304c03684c31945525e30080ab04a94c4698882548a7b14f429a86faa25344a41295495a63e1d6427f94938b2e1bea8f7c5b323dd5246883874a810b07a4042548f82860504129548d98ba4bd45c0548b865e0a7c974548987de493aa43c4ff0ebd52160db8ebaa9070b1493c8172a5d3))))) (q (q (q (ReplayFast.packedGroup 6 0x1e549ba81cb0b3a057c31f91db225538d612e834706a64dda6ffc687299516be2d78c5d007630ac1a08b81273e227c94245af819e04d42d78d07180602d401d8d41068200d41a782711bfe02442a787cd0f961ec440785851ba217ec3bd93150e76484427486911ae20c546e0829329ad37fe601803b1a824e843e390ff29e1209619c925c8b5f16bc01a803b104a331c68283411bfe338c71a925c9bff00ec66383411a0a0d3c1388dff0bf61dec90893150e7633542a784e90d220a4c18087cb29ca33d26ffcbab0076331c1a08d05019e340c2a7809108821f1c3e690ff21f6217c942930d0b5a4b4405586010d7633ec9a484fd075233b422d842f07d212ac204838919e937f60c881d0904b16bc01a803b104a4cec87f88331bfe37f479a4e298f924e826ffd33b0fb6236c3ea87c909ee02d41a7803b019e09c46ff85fb0ef64c5439d921109d24e849ae8d3f1a2a34cc0ed86c50e8a2aac1ba860102be444c195947d044217248ed8d2b07123e2a6ffd33b0faa1f2401d854f06320d046ff8d3c904b033c09a803b177a0d042d78c01006a0d3c13888250bf61dec98a873b242213a43488bcb17de4e84149830125f5209601d8bbd068216bc2a78bff0c16300401d8bbd0f8e43ec4128bef0d36040c7144825a5a2528a2d7c035007616bc5de8cc7267643fc41988251e6b3484451c33d06cd209699d87d50f9200ec5038a0b069e09c43bb854f063237fc4128d3c8b5f00d41a085af1146338c91793a091472eac1a08035069e09c43bb92110a9e228c3e348258bf6171c555873b28fa058441248a399aa43fca6145af86823cd445193e71e6a0d0404885ae91470d044518bd89e6b0d041a782710eee48440f993a10f8e1f2c87f880f26762f2c5f78f350526040c55585fb028e53ce39d94378d220afa9d0c3410a9d3cd61a781f3068200ec0678bff17962fbc30582930122153c22081030f8e1f343e590fb0f62203c06d80ab28f62fdc27e8f350b963e6422d9437274151ee279947aa9e353c468354aba9563502a78d25529df12cc6e454ed919e2fbc2548bf6a9d74eb462254e9852608aaa73c7c70a9d539640794d69c6f0d0471b54e3a75a3482a70cd7b29bf0e2424054dda1f652f69688e76a2370a4c17e911aa8bb1f24a4054378712413a79ac34f286e07440e985f507a6080c79a54378e7e1cec26a8691057e051c0e78c3b1c6210aaa06c36727eb447ca4053d7a90236f29d1c15f03a54e6ea4084bd1b094e4ea4084bd1b7907ce27481f2a71f0c7414894bc92fb11344be53778eee0dd297dc103271d147e3e387cd21f61e549fa422b8e561b141154035819e147c01a92a7875604d201ac03522a949761858364806b00d465b803b18fa0d04609851f06920d4c132925d191638cc5cb8777196a1fa636287e8a4bb32dc9918b96a2670bf41828d3e9f5f0c2c6b74979a1fe43ec942930d015625e24bec5c90cf100d601a915492f3180412d47e986020a4c27b85ad221a1a2446b80ab03aa206495382508303179c0fe4035806a1ddc3b3818118ba1fa49d1943f11a91fa60c08b81006a1d9c62e83430a3e0d4c3f4854f295e1f1a420c8d525a11fa61b9803483fb1a443a04181819e147c01a80a504ca023c1a187770ece0d4c01d8f29030207f45de8d411a2a3c049bb41fd811e0d0c18a81fd0a9d06061328f290ece1dec0c08bbd264635020c0c1891e3e0b441138f0302060ad41588f371e221cc46f68f331e56154c744805103021fa4420925d07fe0ed422d8f2e862b35c41808dd283fb1f1c87d90ff0e5607f41808bcb22a20754a5d41fd980251746b741db8d061bda01ac51f0692516428f83491c6631645c08979007630ac4be808f06860d7c8a18c5d09ee153c2f684410f8e1f343e5889521f61ec43fd885f0f2a203c05680b1293e07f40fd840f006a0c740ed815322663ebc18a86490e0a1d22899c10325f644cc62a4faf869238cc1a182bd0d221cf42748c550d363ebc62d84c3189d4bee4bc897d020603ec62a87890d561efca6c8c5aa59b179c98a513389d21cf2719c3532265147e067851f18262e5c7198cb7259a04d41a492eb84fe4f22966c51f18d62e5c05a8cb3007631f487ec3410122153c22090ea9c6731ac01d8c7d1bfb0d04451d33b113f38cc3ea451f819e147c09a48258d42383a371c6a90e711b661ac940c8b5f43c45ec451f819e147c3bd80a501220d0c2d78c230a9e1f1c87f90fb04fe27844ee803b198e2eac3bd834927920dd47948d0706a213dc66a812906020b6c71092fb0e8a3ce467d85c70c021b8c36c93670ce116be1a1803b21fa16bc5de8d4127e24dda2d7c1d7287e1ebc3ea85af016a4cec45180db18ba180421a843b04fe19dc2e48db08b5f0d0c5c08c0304fe1cac9bb94bb1e51147e04783430076147c5de8d3d198e02d40eb8dff1a821d9c1aa8fe90bda1fdc975451f86864e4c6818dfd0a3e1d9c1aa85af0f9a153a2d7c5ed0f2a14043ae86012599147e1a1854f011e341c3958bab2976076c3e6879510be1fec3d887c721f64f5c05880ad13be276c1af85ed03f6054c0a88441293e103c18a85ad0e0a192218ac4f70f8e43fc09487cd0f2a43ec18a889f0b5e181c29485ad113a192436683c70a3d16be3e687950f8e43ec3a286430aea0f1c2d74315904a1e4408383149bfb) (q (ReplayFast.packedGroup 6 0xbfc7f48cd49edf00d40d2941900763e5c7b98f6e9f0f069469e8d151a7e4b3c6634f73a742040c3e38fe919e93dbe5de8bcb2a162fba7a1c2bf006a06940b786ef28a6097c9438f43019e3e1c01d8f6f1ccd378698a8de10bce02a48934e679ee6486473385a71ff23e8e81381a91da53e1e37786e9068e0d54a758f770a02464c3138f87044617f4a37807380e6009c0664f87865e0bca6f0cde127893d0e01a81a50076033c0cf801b002201840508f431edf3a4c733830d177a02d46634e939d2606e47b74f439ed2486473385a71e8603447694f699ed23e1c0db8e929f2f3e6c7d181ab1f2d3dce7b98f6903563e1aa29c0cf026a05bc1a382bf06aa00d40d2803b28a652c4a4f8211040205d498a873b002a135c35094bb85520cd2a4fc2bf06aa474c0b78347057e0d5401a81a52962097ca29941900761aec36b8de1224e527ca5d855aa93f0afc12c803b293e156aa5dca0b05fe28baa58c5fd295b1aa439d549f92b2282c51791e11531514e98082bea7770c8439e531f83523aea945c4ff263d4a1e1aa8349287a157c2ae873aa3f7058c0e551e38d160aa28f0c29305d140c6368947b23c249fa7eac3411fa939260bd83071c9249fa358c6b105913d960bd94ad254640a271bc10f23c50496a5d91fb02490afe01d94fd057e350462e8e37057e300c6e8803b1a820d041a48f650882153c04887cd0f62036c05a93bd1a0d3d9615f803b1a82544c65b4e379b32190e1848e36857f00ec0b782bf1a7a00ec32194e29e0b179ca59464380762ef41a380910c864ef46634643a67602d47b242bfa2aa05bc1a393bd006a4eec15f864300da3c146828ced0682153c3e390fb25a212c467d4f05888200d4305941718020d042a785a7250e1f322bcc0912062153a15fc16f068e4eec15f81f30c8600d42bc8f05036606b40dc928aa307460c8db855f0e754efe1a087e8a77705bc1a0854f0f8e43fc9dd81e306a6097c9f38bfea777340c99d8bfe8fc302d43f042bf868e00d40f9950d06ea0d4c3218341274215e43e387cd0f961ffc3ca880f1f3a0bfc0d981ad03720afc66a528b806a07cc321806d06824e842bc87c70f9a1f2c3ff8795101e0afc2618cec8c874e8404887cd0f62110406f42bf8c1608cc11b831d01aa0afca2986429e0b00d494580911e094a2e10782151f2e1cec0db87251f4515e69d081030f8e33d49458bee82df00ec0b7857921e631f27eec357295d15e60b794fd019e0d7c14793bf006905bea7e816f007634f463e85ed011e4d1c3e687fb03f61ec461585790366527a0b7cfdd29fa00ec067803502de53f4a888035007652c42bc4fdda9fa00ec0678035277605be1478c991fba05ba9ddd4fd2776544c1a481f3194e52043e687b10076543c01a80cf012215e4a7984410366037aa89d4fd2a2300d40a4803b0692543c067808f29e5543e7c892f70e7553ce0528f1ca77700d46ca8cb302924eeaa29c69128a54eee659808f007634f41a0834903e636f49dd81030f9a1f2c3fd880f03f607e42f3831d29e554361a4835126ed542e14994f0aa130d240f954fd834a00d2811c22f20454cf619c94fd2679541e19c82bcaa0b0b8c0945503875e019aa80c33906cd4e3e46a88010e8a1aec9c754ff83ae0cfc3fa542b815610b275ac4fd1d6a381a3ecc7d50fb21fd44018291285608c2a7ec17926df0a4c1b0936f05cd53ee1a786a10e79216642c94f9869e0cd241fc2fd107d51562df9454a67b0c2c1b388370f26446c99e870aa9ef171c0e84035806a4552a7ac1031f3d53c61a092fb290153ae012801f019953961ac85010b5e189c3af459f8c12167c32354c38d961c32a37c5f50bfa39029cfc6911e6b1aec3864185a41e045201ac185075606141aa803500761d9c3dd8c2b273e0d0404881230f9a1ec42c2946e8f770d1c13883748f670a4c3dd45af8a021524720862d0ebd0c563b58374830b45542d78035030a317412e803b1a820d040f18353068e4ddc6018e330ef6374479a8d71062a0a4c048854f08821f1c3e687cb21fe217c4078e211b9213f43d985e70e6a0004205833507d21394346c68d08da0aa23d9c34121de051c15c82bb02061a443d98dc09e6b033c1a38e330ef6374412e803b1a820d040f181890fd6433c3008f34830b06142d794eb170200d401d8c2b0682078c12f83532985535e2fd92e90e75532e3628f84830b06148aa4faf9f5e34848998d149f5f532c8998faea997365c1808d4ea8eb0a9417a537384ba06241ab941ca2570a4c15d482389a2208a867c25d03120d5c2eb472388de1a3a38ec71d0e4538d61498e348e471c8c3474f8ba19e51d271ac2fd26e5281e153833490b3150c01482a890a7008c00a80a0830b16bc01a8e35019e0d1c719835304ba078c01d8f8b0ef644ac5058bbd1a7e34f468a941d27ce1b14a1c885310b2443469a80ab09fa46640488441140e06148924a078bce17f439a81f70002102c23583e909c9061627e8a0714160d1c1a9825d03c643bc0c28161066a5194346868b095612c42518d331a560e742d28389079544ae12e81e3068244aca61d4e727cf43fc87d9150a2570d045e58c0105260c04362854f0f8e43ec40a874705ce18040bc85d69f17033c1a38e3306a609740f1803b03124c8c3f585d7177a18041a0877b17fe3cd6220854f0f9a) (ReplayFast.packedGroup 6 0xe6aa9ac06122c554ce3bd8134aa630cbc14e8e7aaa5f02840b390d723d154b621b8b5116a64d8c598552b8bf622c2a8bc437120949be3f7933f2a2d3ace1a5816724de3acc16255298dee128aa33c14304394b7e2f3800088db11b496f5163a8ce4c4a005c00b0ba6162c967424d898a458c27e9402801713148b184fd293610a4126800aaa4f30dc1c995258ad60b2a80dd03f1d8206b480d55238abe158c16355218d8a1b446c8551f81222d1aa8ec33d2349546e23c8831107554669a38b9ca7ab0d441a98c3a808f011c9ea5517a2ca2e1a759c34b1d65545600b80192a270d349b28740a59f13449674c11981a305c608943916e51fbe27787eeaa2304fc0a081ceaa0b1eac563519da33a1432952c13f254953f661b82ca8093058c02454f3a2ca24aaa78c883111a1f2441e836929c71eac5c744cb96e62dec2658b7496172c2c7108b1289130cf4900401380260044066448589121212730c34b1cc1534e4328478a71b45945bc933f1d76410481f83c916f942069c69080a93f1eac64e546386b2507aa29c33d21e150d66a98e211b2147ee8fd92b9014d500e0058428a54b05040e552878f921eaa8b1c41f093a13125bcd287254a2e141828b789ff30d6437494749fbf043c7ec47d38fa604a27ecc4f103fe04a27d1ce410ebd3abe14e91629d5732149ad8b2e9d4f3abc7d18eab035606dc7534fa39d5e06e40d78ea69d573aac0d88fd89d5f3abc7d181a703663a9a757cff91fbe06b475753d586960114166538f82d2157c308533fa63e518c80c531fa63e3b0c0d78ebaa63f06c40d69040a5bf0a7c07c52d98ad20b2a96acce11c42333a967c4d508514b362789104a54b0c3c1818bce89970cec0eb93e5099646926fccdf902554a1e5bd8bdd060e2f1292ccb8d060a2e6a265c8330996209a6f3cde7104d491e446883d06d1486609590ff280547ce26f8432a30721a4286515189da125a6fed0fb21fe078c130835722a116e62dc8dfca297134c3475107a902422692c8e2092ab10e44aa4e978f56447c9f24e57a20e4b42445c5430a621ae2416c4e90a02463c39c873f23420c84316875c903713a4a694817813217b474b87aa8e1f13dc87d87ff0e8a4b6411942e5813217b4923414d829a450c17285012326189c316812d006a2bac58a8b2706aa1d6c35d91930c021c3c59a82ff052605ec93f881710361f24401823303ae2c041a38915122252048188b568e1f00d45758b67122a244459383550eb61aec75692dd16be2da42d3830d22960d1c56b84f528de4a1c818873b2112395c5ab86911116117c38790770f260fe4416514b806a2d9c5758b690b4e2c9c1448b0102920d24a8792871fd50536096814ca12b4b7c988506789ae4b34054503189d2468439e469d832e18c412a41dd9f2242520a6c2e5006a2dac5938aeb15ae053417f830d166a2da4a8682e5006a2bac5b38b2703ba097c5808149069207cc5ab94810f9a1fec2f6809903f507761a884f7068200d45b3890f12260a2458a84b3068e182c5af81f316ae040ca40845f0f8e1f2c8a590ff21f6219c0ee81df250a04a43a280b902121b3c366847d08f61a7499f414d806a2c9c0a69183166a0a4c81883531ec940c601a8b3515d62d9c5b58b1520ce182c8189218a30705348dc4f6586920dd20a6c03515d62c9c0a69183006a2dac5b38b15166a3d94575414d806a2bac593814d2307097c58081490692543c7fd414d86a200d456b8aeb16ce2dac1448b15068e182c0a68b690b4e424c8c1908c829b2c5427b834115d6243c48984b316be07cc5ab810329021f1c3e587c9229643fc87d880f271e07740ef928502521d1415c80b902121b3c366814f029a4b52833c03516ce2dac58a860b15d62da42d3906f20ce474e8db858723e50b9609682e50a02464c3168627228600d45b38b15164e0d543ad891512221eec1a08b0103ae0d248c684e916ae02642f6940720050c7e34d94f085cb04b418f4127a1fe2054413812704520b9218fd1d3063e00d4593834915ae2cd49528b690602412a952cb3503e62d5ca4087c721fe388490cc4b316bd474e18f91b986924842417c189018e094218fc03504fa2dac56b84f704e22c041328b1503ae2d9c3058b27067e1cac8dc8b3505260c7c41787f50fb6237440087452a0a08ca8dcc27d04e2099401a8b2715ae2dac5808b1503ae2d9c305872b06a24c3446a88d929fe200c14894350465452e39587c70f924e3c41350098d7618043ab4f9786b24a22039d4eb00e615227c3c3ef08653dce0688f589edf4f5461c8c2b05fa311201ac0cf006a04d27a1d25f02ea15a439d4e67a0324c7c7f142bf868e0d541ba416f8ac650f201ac035057e0d540b7834706e9378627f875c8dfb008c00e80cc841b44648dc4035a8a605bc15f80cf006a0834108813500760d5498a873b09a213a42b686fd0eb500d6067803502692166184830d1b2d00d615f835523a60afc1aa816f006a097ca29803b1e8621646f0858f2511378615f81a506aa506494383471bc2464c3008f871cce0bfc9524de189a213fc8ab873c90b30afc0b7825f006a06941aa8f432832514c1a392870076033ca758501232618042c786271bc2135c7c38f6f0e7617f4102833510b2452a7b7c4e927421f1c0678f77015600d401d86910e6e088c0ea8f6f2012))) (q (ReplayFast.packedGroup 6 0xe2abcc95d016a2792abbc967016a27c2abac32b043546f61a991bcaae70d4c2eb45818712293202ec58100b955c6a408a1481cf039ca304a0188ee0adc50047d389e21f4a72cc4f91cb139aeab88383070a0e1c73885190a1e144c1db8e6b09c955c61c085190a1e144c73191189dc30f1c77053b582ba0d2c9da911c9daf0f2476b556f853a55b61a592c2aad704ec09e87f49ce3145c28c850f0a2639c488c556384e6057410f5015812240528a4c7c9229155460789052aa97552c284554f922a00ec505554b89da13c44a8553d887e2392a9dc621085154ce27d9118a09b14ac29a85fe80df034403747b980f603443dc4ebda09a3af2913c6b7256d46c68d88b830b4a2e128d8c5a90b5630126d6cdad18b6373c2d48dae9b5b36b462c85a5189d36b62d385ab1b5901e60d680788cd746c43354d119a22352468d83011afd28de1e39226944f28f451386c3146d54960818b4880bb017424a83a6846b0d9c18c8234aa2b182c3f3551189e2467a7d1c3571f454b8e1a684e725c5542618283608ab300f42ac815aa9e70cc419682f2a85b50b40d681a71d6114960198524a9e30e2423d502d85ae40b2a58c321064622cc17953f5a7ea0d82a47c4f10a1646142d6547d887e10dc5a7544d868a54f41ba47ed89de1fb2a1ac32b06e9500e1a4873a91130a84a328888a78f1ddc98a53978c8a4e363ca8886a69b0c2ca9b52cb8eee5422959c35b0eb14a762db8672a51f1dcc40d526f8a0210a28fdc3390616395a8f2c72b03ae47949605051868204827b4d55108593a4e7498f68a09b41441e383c12099458e13c947c8e470d3ca58408581920212153c2a70e450cce19980010bce0c9c1104ffd8066001231ed48f0c79381e27b934c91a313cc4684c4b844e4b2a608c34b251d281e21b850c8c9b045c50345999106213a213c4ef253a1422211c9691d2e25ca126c5950f7905b61a1812282c713bc2788b868017002c32c86170c3a194ca99824d018a0304213816d2a22074470581d31cfe058c14e842289970a74164832105ed108e053834d00724f1c164416d8016196412686d50ca64cfc21395330182031430b861d0c4a03841a680ab007253cc9e382cb0b320b2400c816d1ff909363b9800b0cb254cc22a80f30c2e18743128653049a54440e88e0b03a6058c053834d0036009c8a69365256d093600586592a66115432986250c3a185c096876308464cfc326834d01e6180412684fd0996519ca9d83852565132e28e8291099613c42848881110643ec3e4930d0f56305a211c34d02824a8c0cf829d0042108a126d5330016196422a864d0a0604b43b188b1069a03cc30b861d0ca613141269467013a553ca92424d8a3a0a7412648c5978a233c5ef459981560b2419490d522c6459499f892c80171dcc0054573898612cc1d9400baa6611543b1956b0016198c140826f04f615cc2cc80e5085a377c25082f88b3316642b94225828208922ccc8b10a06039421688231bbe551435395630dea0be22b9c0e50ae50936ab4824c8ae7208caa286b5085a0e0c45891ab069a140cab1944d290654541f790e11c0e13ac126c5091102220c44690ff21f61f2441e8573049a30449f28c4918964b446214573911a20f444187c9110243fca788369286a1eac1aecc9f26c63212126c24d100e0c3c74b8c8e849b2de4a1a830704931eac64240498b12500a005c5030ec60d34a9984550b32012414e9279058a0b2409f91130e621a9c339824909fa4d04258846d1cb24a0c06080e1005600e49e0800a8493131480794a70b920f7417c831328be0184124819e80931664a9985030ec655ac1a68455271a13f49a084b108da3964462835d009219cc2f387350e6217dc000939705920a8494180ab0182093401586bb0ae60b3c93740498962549c27e8e5908da4d04a4d91fb0182038401c91270016012401551fb896210b407995631c0e30ec2e983f123f5231622a84fd1cb2031c12a9311031a4b9c216814107de23149b282cea71b140c3b1834d2a66115426295690a1222143c9954b0b3a1974a4d85c907ba16d49c6946728be4b3c055954522ca1a443538b7928e21c4c4b0554b869a19cc398939705920b2c1509113294e0f9c1c19366a71b17241ee945f015645945bc94f08b3354ccab584551162376c35b84bb09d219740a2829d0542552ca7e838709b246ac9b38429015616640e8938caad704b4a99556989de13c42768bfcaacf223441e88a2aacb0f542625563885a51e41d684c4aac302d48b2555f89de13c456e51b389e246caaaec4f126b12c2e5858ac8aab7333c674943919c1556627e8432aaaf22cc216555589e24d6aa99c5032a6523161c18e07075e23128f9c4d923e51f4e3e9850aaaa73214a1c8c96a89b0514a2655519c0e0ecaa26c32f054251320f6c1ed0bc9553e1c1953ba6ca0d2ca338611059205a4a9d4ecf9d9a0ee47675051a0a20eec82b507ba0ee0eec83d4047808e0e52a38c54903ce51c2aa6c4ef2a7d552e26f84d529f93af67618ebd07723afaa7ed4fd0919552629583b2aa8f0d0c0905545869a1d02910d22111b51fb63f6850aaa870cf4aa0c367228220d294ed29d110154fe19e919eaa7b0ca419082c6aa770a84707553989de467aa9bd2470a19519e09f9466a46f0d2c10e9237044154961f391132a4a) (q (ReplayFast.packedGroup 6 0x1c3c261958727914b8629f853125c250441a785ff27221ce2a08c73d27231c6479e53718a7e14c41a98349262a4e442ff52e18a72150c37a8f3d8706142444090ff084e2afc79e843d216d3cf655f89671546438c21e84952199093e1a692e0848714e429f8635152618041c183850856090c063957d2232139c3879175049e28f638787e7147a2a0a127c5390a7e18d45498385070610ac06382432afa4464273870f22ea093c29883b5026a0d2474f83750eee1732549c51726e2116c29f85390c6a18045494485870a0e041c384851e792a4e21a870f147b143444187c9110243fc29c85430976130c25887e71526259c37a8aa32ae2388492d8a3ca7b70e0c1c28a831c0e25229b8c60126e14f263f38a82a73f128c262537188a610d4096870f0a1a223441e9371114629ca9b8c7e70e1d4bc69aa87aa85cb0d0c17252c58b4e3d6a549c7e715254ad6277922389e2259a4e8c3490ece0dd211ac88d107a22043ff823513a146f612f91bca2eb10f421f891ca19755e448e502d8a720084816914d258a067a816c94d14ba14e4298838307024aec2e78fcd24463a7c0788ebc9f9b0e0c1c0844f07cd3eae1c183870945280652e853f0a6217fc014894d1116150c1c082a9066a08141048fcd214a3eac8658a0100093f3629c894d14ba14c41c18381089e173475e922295370bf419c927c951b0d141ba4a3383de52ea506d355290125368ba84b3025a25344a8848914a925362618a5d22ea04b491184bd0a7200841c08a0d129a1d848588389228624fc7e69079229a40b2506c4ed096612f42619175025a28342218507110243fc7108443216254fc50e4a0d94ba2a6c5468a7d12ba13b421b85071102220c87f87c91c4252045198f151419488e53e8949148a472621e91bb867a54428cdc4f10aa145d62618a5d0a06116c88bc501070600841c28027237610a2858c7612601422e21e947c9d3f0e0c1c08e9f1dd20ee4839c3c11db13a7e1c1838121323b848584ab990be221a52ec76314ba1344995838300420e140138e9e94bb2ae43b1907314ba1cfa83dd19b06c941ce2f3866500024722834c76327653f0e94388829e8b1d8ca08415989fe0e0c1c381589d9f0c141b44e9f8c4210cc74280cc93231eac4c84e8588aa2ae61c183850a0254ea4c1c98712e224b447494171305225e48289a11292225c4e84ab18d36445a54cc34f0bf61cea545c34f2445297619093b2945f0c3c1b04a0ba9024a5c23e49e19d9e41ec7694915906a229a387c91514ba0cf43879540935b14c42a186b912ff13a44acc77b0bf64c5248aca2f13c22a2c505853f0a7214c42a18959153245d474287670eee2ae431a8ab10c162454138897f0b9e0c342d3908a922b28bc4f085430a6214e429f8a9922ea3a143b38ab90c161cac31a877712b22a2c5058341003226b40bb81d71d3e09f448a8a2b011e04947a24e9f9562150c29885390a7e45d44bf85cf262d3a1654c8a8b02992a664ac8a2f13c22a2c50583410e1e09fc141827912fe24544d69371011e4bc24acc349145e27845458a0b06821c3c4ac81210f8e43fc54c4959951605342a185310a7214fc8ba8a2f13c21d9c55c8959025a505c48a4a99a7922ae44ac933b2b0928be5178ab90ece28bc8a18ab8945f0d245178a8b28b2053230fc5fb0c3d28be5458a0b0a7e14e42988543145e25fc1b9877715620c343bd91750b9e4ad2517ca8b14160d043bb8a2f26462562517cab104ca0d4c5058a2f0fd22562545c2ab2b0529de3bd91a891bf0d1495b470f9d0a0e0c1c089590e1e12cc26184bd153229dc54581031416237c9ef8a2f021e3f0474f83bb1f85237e46f8a5c9e2b0a749ed48df8d5a0d3416582c9053a28bc8348e2102ba1f5494389ac8e1f2ac478a8e8514ba0cf44ac88df15620e0c1858305061e282c517897f069a4e7c14e8dd9098a0b144f08dfb02ba2ae44d681d706ce20cc87f90fb0e1e4a142d686011e2f02ac35d934891bf2ac478a8a771d0a297419e838307020e1c1b293ef106e1e4c46f8a8b09d2123434887131d9f3b3c1e083c720e5237e4ac8e8514ba0cf41b288370f2620cc87f803715623c5453b88df06ee03f478b8ab909ee4a14094805500f6402ca6c539f87020e1c35b8f3d89d2123278bc38307020e1c23984c509fe128c35d87110e1a3b3c1e0847720e53c567428a5d12b20cf425884bb15322a2c0818a0b069a3c541b28833106e43fc87d87931c424b445178ab9053a0d64164939f06253c561a68305061e28bc4bf829d058a057474b89ac9d271e0401a4e858a620064ac79593156204b4ac8954f12b22a2c15584bb095629dc54c8e9305d228bc1a88e8502ee05d43bd87ba9d0b2454aa7838307022aac4d68a2b1e7a023c1588f151d0a0eec78b4aab868e2aaa79ec91507060e044d68a2b011e3cf474583bb1e7d0ba614983010d960ba2749c959122a14e429880210032009c136827904fe2784066817712fe174c05a8e92ab2712f45459591825a040caa7558f825a245401a8777025a245401a85310a720e0c1c083732a9e040c54584bb14ee173475e558da14a10147ac558b853a50828a4d1490f55562604c89a0ab0f10f453e5585825a2452ac1c12d2a9d56061818360aaff10fc2855105867a4412abec0210032476401c513184be44c2abdc0f101da) (ReplayFast.packedGroup 6 0xcd4148875485a71cac1694755814610d432c870f0ef61d9c32d88ef123a557c49488f50686479232dc65b137e55dc44a465b89de142c440888321f61f249a389b125822632218c0a30862196c3bb86670a7214c49c541aba1f606aca5789308cb70d24719456fa7ce453a218c2650a6200642b78e33068a10c22b7c265025a028c21a86590e1e4dd42868881110643ec3e487670eee06ac9a3892912424d8c47e443182ee074a1dcc3550eb107260638254835726fc4db92ed132d05ce3b392f881471964387899d014604b432d40a3933a08d429c853107060e044d280a302e642cc85081ab0ba2174c3bf8755120a0eec77541ab934a05cc05181ab038e416a0d5c1ab070226940b990a1070642cc4ce81cb1dd609f41dd8904835726940b980a30392416a0b9c0a3133a196411a853f0a7214c41c180190a8617fc2b7865d069229740b985c724221bdc4c881ab02ee46a4262812d00e64d220d5c53f0a6217fc29c8349014615bc32e8173242200844c8914d039505ce4ce80a30a7e14c42ff865d069208d429c8383242a4b3c39e40a3933a14fc29880290042006401381730bfe222c13f828304da10c40518225000a3a7c4bb9589035505ce4d2899d07060e0485990a1217e0ee4482905b070642cc1c090a1077214c401480210032009c135827d044a05cc7018976920b268400c802701463d4448249a5933a08d42f389a51ce23a7c5004e718ef619ba4d2c5e7046a2694738877b0ce939c62f3899d046a14e429883830b9a4b3c9e349a58bce267429c85311ce217343bb89a49ce3179c4ce85390a6209fc33485d314fb1c94a014a01934217b453e49a580320e0401390c7014e56324cec53f0a6228042ff8235070626940968019004e028c4ce86590e1e0dcc28688830f9239c43d588ee9ce3267454fc0911e5d2a0e277935a94030e0c1c083e70ef6267429f8a010ade4182513c09111dd28063bd8235070626969679314933b04b41c18235085a02ac32c870f2a7a19648b2870e93230d24a2c488b846a1dec33b4755850619d23a8c3bd1dad196611a85171cb113ae2758a2715861b4454f42358cb21c3c28785130a3208d40108019004e1de488c80a7064e00e4328873e83573c8c0d58f4e8b03160452246598c02109c32c465b887e545a32cc23514ba1964539877b0ea208d452e865914e6196c3aa864b12ce222c474c0ab22c9222e1c188a126291d561c1838107cd1d4632d823514ba2a0c21b823507060e0474f8653214a42dc1dd8eee8cb308d432d87510ca6196452e838307021d541f38a828eab0e0c1c0843720b2413c1dc90548ea308d452e83810ea210fc21b892915063f34325865720d60ffc82947518cb641843a8823514ba142c446883d11061f2432d8029004200641c080270ca20da486387552b1a098c13a820f130e0894a164751846a2974911465b846a29741c183810caa196c3a8844d1d7a2a0a3aac7ab137d1d4e1a292108ea310d430087e68c7f0524788442b9dbe222c77342438c02109a11ac243222e08d43878501070a0e0c21a842b015610f4288d16512b908d62888755048608d427393c9064e1cfa11ac63f046a1c3c8a4899d237624c2288c7550c7e08d412187530e9a1d44474851109d21c3c4a6850d110622343e4883d140245244db89a5067a4394a848103132e0c4c4c84a018f562672474d11901c61d9438788e914ca17b44ce48e9a37625742f689308eab08d43aa488b87723bca31fc12d0c7d1d5629f85310bfd18fe11a853f0a6218fc2ff8dee8c7f090c11a870f0a1a220c44387c90f621eac47780910c66036c4c680b5126108d612186330469121604380f2846b12141218e710e1e253447493710c0214e42988383070a140421580ab046a173474f9165129108d6387894d0a0208d42868501070a0e0c2158fcd110e1e541c0859d0c7e1d9c070958c846b0e141c1842b0e1e14344438795046a3f342ce8646846b02ac29c85310b9a3a7c11a8a44890b23a422788e9025a23a49708e710e1e090c4a688e907060e1c1a785010c6612143aa902d098a222c25181590e9a280439d4e7191d2090c27d838300420e142298f3d085523a673881350c02090c9b8870f129a5044490850d110e1e54a3e912311d151f63b383550f75504612193710c661c3c4a68019004e50444f58767014202447ac845b07ca3d6c2d38f3b04e225c2a08c24306aa18049b8870f129a1d9c38787bb2822143444387950c8e169cab08960a823558449653c989ce54ca9cfc35b04be27429b8d11726e2090c31993918e1e25748659164a6e3445c38782430a024dc4227895d0e1e4e4413b91bb14c91d56121870f129a0e0c1c3832d0eaa12149cf539184861c3c4a685390a62173453e838307023af29b8c383070a10ac055919b12b94b86010957aa22f090c28b84fb070a0e0c2158021222e3cf607085132a66039401c4a938bce28f69cb850c8e3f461442744eb944e1b143658aa284872a4c300824309d613f427c8a3d25c21c3c21b8e9f0e3e1c9c79e52e18a72090c27c92e1147a0ed4549853107021e042e68e9f268b4d149a152e1947a0ed429f8539048613e438784d1152618d429893710eee173409691751d3d28f629f8539048613e438784fd09d6134431a8a930c024b84096917514794b8638792e10f02)))) (q (q (ReplayFast.packedGroup 6 0x2954539838307020834532954b128a1dcc440858121fe1fbc09484952139083600c8a450966039c260870f0eaa12f45268a5514e6110c2828881110643ec3e492c1119e273c50e8357003252044a289fb030f0a7497a40e781ce2534260870e81cf00645228225046a151c29f85390a620e0c1c28187095e13fc3878e8514ca17342218fab1d3e4b84073820c830f00645358a55030e131400c8a45044a061c3878e8514ca16944a2823507020e1c42784e91102221487f87931c4228741ac848d0d221c2435d926c86ef219c42e42258032061c09a419f8d761fba0c3c019097e39ac522417390660d92051c4492a6d0226923889a80e71124286405983c6098412b402789f61d5a010c3590eb9006609686590e1e00644cb917511ca028c010802700b203349cf87f11251016632c870f0032265c8ba891d014608d41c18385233210cc47a85012a2a24a200cc0a30032016412f87771319016632c870f0032253495a8997046a14fc29c85310706150c039808913ca1124285877725962204441946113aa43ec3e4824f29020162044c6590e1e265c8ba89970cb21c3c00c894d0112257495a90cb0aa1022632c870f256a1124044951512cd022632c870f016a04ac87f88810892142a00cc6590e1e00644cb80a315762584224888b15861fc4a8a89ea80b3270c50a802989de4b0200cc6ff014608d401486bb00b2466405583990112006486784eb09fa3eaa00cc6590e1e112411a80a30bae097c1a9834706ea00644c387f11259006629c8021132e14c437f85cf0032169c72192490861022632c870f132e144202cc0290d761bfc4cb86590e1e08d429f85390a6200842a1874f0b9e067c039817306e60ee44c189a5256a08d41c18377070211242d3850b21a242a485c8f8f206a4234443857f00b255dc09c822f060e1e540c386bd0c0644fc044417380521aec3a7889902e6089244cc5390042067c4cb85310dfe173c4f289710b4e4c7c80e474f80521aec05182350a7e14e42988383070a150c138807302e608944f886c32ab22762112c6590e1e265c29c853f0a8614c40398225219655dc2aac4492a29089632c870f132e14e428884491ef23dd438187051efe3dec1f2937a82e708d41aa926c80531bfc05185390052008400c80270e9e15548a6822506a209c43dd876702e6196438792b50a7214fc2a1853100e6265c11a8383070a10b4219843509fa142c37a888121f63e0486592c12aed15563a780a3068e08d41a9825f2332078c2aa90cf0f7622644ce8e4b0669267601480190a860aa48ed911c91331bfc29c85430ece1bda2aac2350146466405581e304be0d4c37f8997068e0dd44d687670a7200840d089970a62173c05183470cb21c3c11a8383070a150c1c086f5133a13f421484b1246a10d42868555110222649ed49ad8a7214c437f85cf073226744d6895d221a2afa4d6c5a720c926764c3910d12591d3e11a80a30bae267437f89970cb214fc29c8531070a150c039874f06e64be475a86f4934b265c32c93908e9f08d405185d702e61d3c4ce49a186aa27423a7c5390a7e150c29882350146175c03986ff07060e1449a874f2ab21bd23a7c23507060e143a78432926b3e0c811906e8baf0d4c12f85d682e7265c32c870f046a279449a8449291e05cc4f8499d8dfe265c05185390a622674138825f0b9e26844b889e50b4e0dcc86949a18a7214c4051899d04be08d429f854300e60dcc7c990dd045e40e24cec0a3046a14fc29c85310a8655cc03989a1133a3e024d0c5390a7e150c2988235014655cc03989970cb21c3c4f28935089241c47c0948f0ece55da4ced021045e41b24cbc0a304f20d1c11a85310032009c8b185fb0ef62a644ce89ad025a265a4cec279068e04b4a978990932f171c0ba91dc9323490c1ba498d81460d1c90882350a720d4c0f18e331cf525de277957e92d748849764931a8564592482c27f242123be3b39192912f1ddc2ab465b89fa128a0dbce99035206dc81a443186e63fac76181b3208106ae1b981d2814704b405184350cb21c3c0d588ef11ca13c497841ab886206aa0f7d43f110506ae32c870f014610d40f781ab0cb624c44ae808f268e1f3422687b126a22522218c1ab014610d432c870f09e2142c44187c90862225c52e8904912f4d1c4d84431814610d432c870f09e2142c44187c9110243fc0d581ef025a1d0c99d8431112e09b44bb489786a643fc94280ab046a14e401093e704aa0cbc97a81a08cb724b44b584f126a906ae32c870f014610d40d5888b120906ae0f786590e1e13bc05184350a16220c3e4896b110204b444b86370e86196c1a985390a62173c5159347136e06ac2d38373144e3d6a4b5d34712d525de4d88abf124313bc9ab4905937e259c2789356912f028c09688970cb238c247ec1b9036a3ac244bc6590eee0d2409680a328b214e429f85430a6201cc387894d046a0e0c1c084b309861d5444b94610e7a1cfc39286651d7910c647a9347131907be0f7827f025a10c405184350cb21c3c32d888b846a05ca3aac4ef09da2a8a0f7c0210a7210c40f78351229a04b432c870f06aa0c8405184350cb61dec29c853f0a8614c403982350706518439f865f03a1196e32d88f51252545448e437186924dda0f7c021025a28ac01c84311eca009c29f81ef06e2) (q (ReplayFast.packedGroup 6 0xdac488827f070a25ea524c36b20ce449a50cca1913ee0c0c4f94a41807228e68aa86f58a2e14649d6813101221bd453080cf23da11047ac46f58262033c8f68e4b01224eb426085330a8a299c4fb86f50d722924081869b1e111bd651c8321275a146406791ed09820244533853b0a8a11449d984b5094a29bc37a8a4114a21b0c21d8f569473146426084e714721cf2725c34d1c8539161878de8947314cc2a28145027e12e451c4aa394c2272c3058a6e91a3040c4684a39858a1ae2508c143027e0d2410d803893db27444f1c0b5224127764b98981125647244bd493393ba278c8e4893293d304bc47349d388be265a4e3d4330f8d270641990ff21f626a24dac10f234d268e19e89a293534a14a4b930c934713c41b293ef106620ec04390ff10d204ac28580ab086a03ca4cac0ab01e5263e19c833b131d232638688c906d124ee6f488ea926f0d94464871085b33e1446142d7926e0b5c16c8fb885af0b8c16b9018926f412416b8fbe807324dc01c83211c8524de01c899506a624cc497893706a224ec4d192a51255265601c835306a20d544ca8a11137628e44f689a3254a26124d1c141027e05ec0a48fd6932b00e41a9801f004a04b4066835106aa14ec2a289c1132a1bdc1b6813113a6268c4d4933b1c8a247a4d4c2930e561f543ed94ff11b626d497689a893474f2c47d4995825a270401c8353003e00940668351002e027c4e989a3132a271c47d49d3802e009404f898f11f2271e05a9268934704b4395829313461f5499d88eb2596392c48349a3a9fe4b2c4d149c180720d4c01280171316270447989c72596274c04f808f1545271e1a88353138e0d5429d85450dee39144f449358c0224d2725c293067e1cac0eb88270f8e52024d1c03906a60d544dd898f125e262c4d194810f8e43fc99d812d11d5391636283012091390e0a2813f058900e60a18145069200e2700ce011d5100e619a812d007139067f8901f03523b1a707c71b05e9380e17f8ffa9c0306b47eb4039802e007c012809f00712b0e0a18145068e519c96f8334957f050409f8e6695770bf41b44987816a261a50cc2ff06122862551c1031e05187e131861e94e71bc41cc4a6b86420bca532c6dd0dae1d549474a5d85fa478226dc5f114ba1d7426884db0e7e0c942f24a5d86420cac39f8a5589aa1792526c85d22f5291637689b094570bf4a854a2782be072a50acb6916d61b1459a443188620ccc1a9927503c60d1419891e90c7a0b24162813f24f2285250ec4dd09c2128a50ac6a71261253612b81f704a110c62188353068a0dd44a68219277125361a984310f8a44440f190f90f36010c09691db13f6515a218c7c506a644440f18345223a086c0b38431129a0324a2b4a0b80762d32218c34503c6086c1a992570ad239d48938931233201842eb41b58862282c0da948494173aa4500c1b91fc527ee00d8011014127c608783010d96443a266c409099a11ea4f5d22b1cdd234634d88d093cb18cc8cc49d98a861d6a4eac6ed0dce14fa4e8c4f11cdd273e36f86a1042e26c20e6c1e30399270e0f1805904c207361289125039a086a4dfc33d136f4fe446144078712101a4d8c4ff0ead26b63b289a5869a1cf24cec4fb09ce1d6c2a1875c932f040c50542178c5a189c29f42098412085c19a42d785b60b5c81042d99f7e0b647db4911806a24424c6c73d09a2135c3ad912707b522d61a794fb0e461cfc2fa853e8a87163c39f85df0a85164637088b480df177c2c8853e809b0134017806e930f03648748122930703dc16a829b0f7e04523acc1f3251e0c8c19091890eb2186c3aa47158d061c5437d49718a020fbc313842e91131bec75786f480330064444496780323e8a4b0c0191cc1257600c947092a30064a89494d803243524a4c019206120b600c882c928b0064a3745af803216ba49fc01929c924c600c9464925b006472249298032380248ec019250523d600c8e0e8ab700642ad48e580325012176c01905d921c600c8870913300649f0488b80323bd242ec0191c8118f600c863c87b700641ed41f7803207da1d2c01907491dc600c92d28c33006430c46e580321b92249c01909251d5600c93668e9f00649b2470f80324afa32cc019253d160600c91d68aa300648e54549803246822a3c0190ee1150e00c918c8a7f00642a4402b803200aa29cc4ff0dbe1d5a298c26f04a9149600c92a528a91446028852489d714ac37a43858ef6419c19a407f8032088410e807f228d0e0e1aa948687030cbc19282c4844b05240fd41cd803215a40fb41598032073401c4019844a006432c870f02b2254411ac4ed2a39089600c865907021c3a0acc6590e1e089411a8383070a13fc0ac934b22c90566258822502b219643878a5d129a00644b0894912ba24fc2218453860a54da18bc31706c90ee61878368870346ec32c870f046a0e0c21a8930844b006419e86590e1e4ad48d2420daace226a073d137109d006600c820d14e6039c112823507060e14227926e841b08940738019046a0e14227820d2892295426186c314d5083611280e7046a113c72c87ef0e1d039e112823501ce1c3c2298e5881cf00641068a6b01ce29cc1c084ab14aa0e1e36187ee870300640738a730a06083411a8383098a25143f78f1722c9083600c84c10e1e12f425980e70eaa) (ReplayFast.packedGroup 6 0x27c0a0813f157e39041598e00804b390c1a68321013e2b0c0a08039027e2a9c09b814513ee050c00fc09f0072299c1868abe802f005c012801f11fe028407541438e360bd450c8abe826f198c01c403d807a04da01cc09f254a027c00f88e7028625cc01c8ac3030628e41aa896f026626044c2897b034f10f4a8a41439256050c244897a8287007c4f440eb813e284205dc32d09ba1d72053c09924a61eaa04fc09f0a8214cc0d380a701e203ac05d8273072e17fc0a1842308060ffc7a644239ebe10048564397802e14cc1cb84bb0735050eac690c68177027c07880a7085e069c29d8533002e02ec1cb85d112ea4d0c9a290c3078e3bba05dc42f014e027c07880eb034e26040a180e5019e05041da866912f610f48198f591f1a3bbc288805700f638143cf879d22b21e1c0ab80bb0c8a13c473d41438a66005c09f80051e3a10e4200843d12ea40044bd84b50735029e1b9809f014e172c3b281a7085e050c2a28423067a18ec21e95111d2e24ba31dce97135d172e063863a8847172c53040a7834e10bc0a1809f014e099c21140a7834e10bc0a18669014d172e4cd82e51395029e3c085cb1cd6029a2e5caa3067a23ca053c5450a8214ec31a8287004a005c05385cb109a263c47c484d8a8a150429d8635050e009400b80a70b9623e4499884d06cd172e04f8141027e03c47a9843d086e073c2e58a7891e72a8c1b388fb109b20cc41a90fb0f921eac4d7892f261e26ea0a1c8f3013e050c09f834f109923ce04f85410a6617fc13b826104e625bc4c08973067a2774495876506ce261441990fb261d23ae184830f141d238607a80370f1510be0a0813f085e3a9a334c12f013d10be0d3842f034a14ec29987270b9d198e0a0813f089750b4814844b1ff510be29981a7034a14ec09f8141036e174426185ce834f009404f827b002e029c217866911e6050409f8f271e3a069c7a4442f813e09ec137842f0132262a217c025013e09ec00b80a70cd223cc475809f08aa0504331842f11c206a40d9902891f73a5c4c548f98132266a334c669027e23cc0a08ea68a8b150429d85330a8a296474b919491c304fc47048f3813e0a04141897304f63a5c4b448eb81ca027a470c0051e3a100c80b4663828204fc3318661036f06dc74c8fe10362404a31dc14102860d6ca3b444b83523b52217c141027e3a6475c8e9b0cae08bc77c43e1889610ba071d2ed21ea3b3a04fc01f013e0dac47f814111c20cf407188fb06b224941b38833051b43ec95885ac81c7027c1b580e3026a007c47088ff067a247c1828361106643fc71084af1215038e04f836b2031027e04f801f01c60dbc1a688ff11f20da441a87c92902241c25c813481c7392c00f88f9013e449c70d801f0682238404f813f1c4e0a3448c82b71cb639741b9873124361d948ad88ff01c6249472984f70c76524204fc01f013e05040a283e111fe0dcc132834904e223cc89388eb09ae075c1a1873d1c9623e449d86ab123e0c0417988fa927723e409f89072902040c6eb87c72612385a1f0c01f06be0f82146c09f04fe007c13a88eb051a0f8672588ff11f20c2c80c891e851b007c6f488fe813f007c473809f07c223fc52484c1123e0c3c146877912750a3600f88e7013e0f8447f8a490982247c187828c9493007c473809f026a0f861b98a48813f007c4738017027e00941b7834f069a23fc475809f11f20c240a480991e250a3600f891f11fe239c29d8533028204fc147828d0b9e0d3c1f0912706d20d5c1ad883311c223ec9578924a03f05848775019898204d27ebc18b019609527e6d2a326361d5a7dfc6770bbe19e27dbc77522b93eae07a80550f051e2e02a807b0f153e8e151931880cb0194925413781ea04da7c9c6db054a0bda7c7c26322493e062af855d0e7121fe07a82db022900fe43f923f007d270e08b870f066509461ab81e304a206541a789c30e1e045ca5a49c3869e0d5c0f1833322da270a7bfc103137d3dee1858e8494cb1d8453287598d561d627bcc357065e0a944a64f1786723c5a7bac33922353d9627792949563040c5584ee187863b827a8c0ab1d2920be1ab882e955709e45554e6b869a39aa26dc76309b53d3e1a393bc9e7b0d448b54769869a489a2acc2b70ab116463b4859082fb0c1499e41258686049209cc13902f93c5e17e936e9e130d6ca4a491d89fa2472625c1a51895011e7da804692bb23d44ae4ef5865254c2417c267105d20fe19c883e9c6b0ce471a45af86b216ba748c0171d213bae2ae938e85db0d641764ed789fe27543ad4ec389fe27661a483550ece27644774eb18a1a46149684eaf9fba20ca74fc3550ed60962742d07b0a1126763b2899c94730d3c51c4e7ba71a37aa738c35b066927064e083649cd7051409f92fc9c6f0a4c71b4ac3958600e2730d109261d290617e82932a0d28e62fd94668deb0cf427891bb06ce034c881461f867a50321c2c34f0c3d060e1a9825f1585007e37a80cf002e007c520834f1472449c09a8ac306e60e14138825f20ce060c21f892b13db02444f64a39819e28e41b591ed142129060678017004a027c5204e5982060c2c4df4a41819e15042998a4114720dcc1a4836b224e135c98a85ff0cca09b4a758ddc94df4d1c2778a518f92220c6f54911861237a21c2c6f5019e050c0a283730692))) (q (ReplayFast.packedGroup 6 0x37a44d5834f0e82156c2fe875f08ce085a4c5c3490ece1cf2435c13f0ce92186267830b060a262c504447f899e13a4280891f14b611fc4b38aa910d6282443083051315218626784e908fe259c4308aa893171da45164969867a49f24b3c76327764eca435c4cf0a02247c52d830b099e2186280891f14b60cf41b188370f26133c38985a5097629d23ccc325228911fe2678501123e296c35b8a0906161acc3528217067a0d8c4198837102a1e4c23f8f350ebd11fe267840d152e0d644ab89f11459103626784ff081a21843b087630ece2abc5548a5b12ce0cf423f875f0db20ca4190832b145a0d8c41c87950f322a2474b93ef1356021c43586910e621adc1118a09028e3dd2435c4e9099e1d042f384a712aa29d23ccc33d06c620d443284cf06f20dfc3cc8a09250211e223fc4cf12d21a4443586b30d6a11fa435c969042e1a4426786a50d4e11fe5448a0908fe21ac3e8948092d3262c3138601099e21843b38a5b067a1d845578967081a0d9441a87c912d22a24a4093ef1412021c4cf898f0c5a265c012499f88d646fa4b4c8390f2a133c430876315521d8455784e90e82179c26789690c81262e26788610ece296c3b08aaf12ce0d3c4c74861881a13fc267875b13620ca4190835506b6296c4ef88610e7a134c347873b099e179c05389ab127717f410b4861899e2184544840d09fe1d6c1aa8a5b1d5a28b44d88691145614fc5044861881a13fc3ad832113620de41bd84e90e7a1cfc35986a500de24ea2f0c75d01760c841edc3db09ca178439f440d899e1bc451686df155e1b9c376837906fa12ac544898b23be189c372879914120d3455a813713561cec1a185e70132103490988608f330d04149869b0602040c3cc847e933b0a4c180831e9317133c2558a890de228b436f8aaf09fe23bc52d89671316135476793ef1bd220d404389ab0f925204504899b03ce17d42f2499b869e1bb43728137132f17f4166c1690599262e26784ff11de296c36f8aaf12ce12ac54486f1145a1bb44c586e5099e3b3c41a87c9290228242e885fd131d262e2678ecf106a1f24a408a09069a262c34887410bea263e6f489aa93170de41bf951a930b185426d498187de17d4870447f86f20dfc081847e92f74c04516428fa7ca0a3c4194977a116142a4bac74d0a8525ce1bc837f08f525be03484a292d316942538a7492cf133c182830b145a4f3c504495d8c3629124a8c305061628943b48a0292930dfc1be84f123e125162508e6c927f1d8c905428f9fba0a340c4828e8e072a44309c4ed06f20dfc28486131266220c38194d29277122c84e493386fe0df42848e8511020c6c415493186f20dfc1be8e6523e1247e2748758920714043ac4901899e255c21e928d12b5184e1bf837b22a244e442742eb82f60baa267c131099e24045388613098229a2480c4cf025e24044a184af14a61d944819143139a49543ea890d90b6243248dc7652285184e25784cf14a61cac1bf837b06fa13cc361861286ef10241bb847a91db0de41bd88ec921b0de41be80910811240e26784bf0876290a476c5a50795161605a85848fbb13d43ee44cf92361de409784cf123e3a5c47644cf899e12fc48190f31219246e26784bf14f6246c48fc43b123d0e561ca839300225522494c3931f6a15ac39c490d897e29ec3bc899e899f12fc49484cf025e240a267c439125224c426784f5095e2432267c519067a0dfc1be84cf0a2e39ca498c929025e238a497c833104924b61bf837d099d24ae1ad86589253110448f49258d36265a48fc37906fa40549d2491d89ea4412128c26104a1246e097891a92331f54942490d825e2432267ce2f099d21ce1bf837b0fbb043c24c88730fba3882485c3590cb1241e13a81610b7e074a0d6d08d1de606b481a48ff91fe42a41dd90b891ff0f1c1e0909c91f702444f18e6e91f325dc47ad137274123ce0f18263028a4e5497448ad8c8e22b498648eb80c622ba473c25d0fd519ae335879c91cb0d5c1329324916b0d441328dd9265a062419786bb27d2094a438c4ef09e22fd242ec62108aa09ec2fd8674909b282c695482d90f61e9c216478788924d5a38dc5890e36173200bc01714c9094600b82508ee3005c4e14759802e27623aac0171d851d3e00b8ed68e43005c526470f802e1d62037c01700dd085e00b82168dcb005c4ea4543802e150a334c0171169198e00b89ce8cb3005c4ce407f802e01fa00cc017003118ee00b89668c33005c4ae45d1802e25422e5c017129116be00b882c8ab7005c4a24549802e16ba2a3c017127d151600b89308a83005c496453f802e24a229dc017123914ce00b88f48a23005c2ad4493802e2392176c01705d910be00b88708847005c42e43db802e4f121cbc01707b5060e00b8770828b005c30c4143802e1b920a0c017092504fe00b8754826f005c3a740eb802e1c3a04fc0170cb100e600b85488057005c2a34025802e14fa00fc02b002f007c012834d002d009604f8abf0071005e00f8321002e0d7c04f8141007204fc5538137028a0c3c1848a191c1e283a00fc13f028a0b1400b809f0072007c4758abe803f04dc3b98137002e027c0a08039027e2a9c0d2853b0a6605142e78abf0e361c841848303058e0be44f94017802e04b4012809f028200e409f8aa7026e27dc00f87210072) (q (ReplayFast.packedGroup 6 0xd0c04c87ab1e761f1c1b5882705c20a4497a8b3285c31cac87f90fb05c2209a3e0c7790a122d7a34fd03721ea5422232c00708ca2c941138b6512120d0434f8b4106ce20cc41a90ff0f92382494290e527da03ec07f878a8d3f1a7c0988b5e8d3f11945928341044e2d94484869f16820d9c419883521fe1f2470487a1a50a11fe23f93ec8d3f2d9427b861316c21a7c2678afe8da70c349ff469f887a1fc2309c34909331deca2c446596ca119457f849916be04c4293ce97168112665b2846515fe13dc24c852396c2133e7e18dea8933140c5b2846515fe0d0c24c877b24022d0224cc135068a5162232c007044e24242068b41067a0d9c419883521fe1f24704928508ca4fb223fc00708cb2384872440d84be10c21ead3ef0afa4fb21e6c32b25e90dfe46a85ad06fb1aec3db437b84f21dfc9084379a01622920e6c7631515044e41d84372305034604393ee801310f42864007800e00240e6894e8013001c0688943067a0df44b2840d0a4e00241bf852306f613b442789331102220c446886d0f9220f424c915121ca1aec16d893d02260d6418987c3127222f492e86d2839b12ac00380d112860df44b2840d06f20dfc4a5847f12720d340e6876112be0f342868883111a219441e84791d9e1a4495b893c879b001c1be8965039a1d8c4ad843d08190736003894b08fe24e41a6840d039a14342588437128d073600380d112860df44b28ead127a11fc49c837906fe220c4468865107a11e4767869112be0b24194825881a3001c20680d1120214340968883121a238a068c00706fa2592003c1cd0956001a006c4ff08ca13a439c873f0d660c84193874f0bc61d72003c40d000e0c6c4a44007881a13c428488830f92048c446883d1fb2459406881cd07aa1a7c3b08613000e292ca84925d14464f3c4ff400781a2103427881cd0a12220c34f876310ca25241bc837f08fe11e43488007126627e472782cb0962127a003c40d09e21424441886506fe0de423c869108fe001c187830713f24ff450d4007881a13c4284888310ca0dfc1bc84790e0e133c09a80cf110e215c0e6837b000e298c2588a4308860f2a003c40d09e21424441886506fe0de423c87070d2211fc446883d110e215c0e6848f001a0024003837b2a12045490787a126fa0f342588a2127fa27f2309c61308191a7e2068509111a20f4441886506fa0de41bf8a71152211fc23c8a130d220d3495b8a3b1d9e12cc56043d5881a13c4284888710ae25240e6837d06f61ddc3b3812d0ef60dcc5608927157a034c476869f1c7d03460e6848f081a13c41bd89490a1224c44a2831b1cda220c74191651fb20f543e4849f024604847168009000e397c6fb887f036603443e0937c8e070d3c1c98fb50ad61cea34fc3a915011486280891e839b14842068949063613c40e6837d097a2b044b98613a34a29a2290c40d12920c6c278850911061f240908865110221b40e6837d0a4e0dfc291837b0c2621cc8a886d31172458445b852129022a4454790b1144514862938379001a001c1bf8521020a1a7c23c461386fa10341bd8aa110c22a743b08557126239b41ea8fb4839b1034278837906fe07344a485090636220c4468865107a2544381861310c2294c542950908f2262c5124613881a252418d84f10a12220c446883d10ca2204436837f06f621cc8a886bb0c26292c511925d06b20c4c4ff4613881a0de41bf861312f611e450d89f913171a449fe4703881a0df453887031541254620684f10dfe07344a4898b0a122204436837d06fe0dec3b38aa110e6454435d895093171034267837b12625594736495186fa2a4451d897b0f6e284a0e6c40d09e207344c58a5312a224ca4c5c1cd081a13c443989490636262c8d28a1a9317073420684f110e6252418d884f111a20f44c5837b06fe22044369151110e215c3b4898f24ba1aec206837b05f212ec52188b31356110c736876314c526ae1bc837b148622cc1e587051ca1263e18d840d234a27e24c5c37d14e228ec92e898e839b13a420684f106fa262c439894912e628ec0e6898f8ed2284a4c5c37d131d07361a081cd1315263e4818aa0839b0d441a4840d09e20df44a4850926b625cc4408883137a459455087c9015602d44c7812313de0a94043825f039a46624c5c40d06fa25244b9812d124d25ce27483790ece262c2458e6486fb10341bf837d0e5613bc8f849578b6604fa496c6832805244e313874e8dc313a401c87388cc7198c8a582168c2b1b8496e84d910c6481c901861b0c2a04fc371802490c70a948b34861950a11fc501482ba412155c1a686ad09a613442fb85f1131a0e5c194868f0eae186c09f447fa902040c3e5886712e51036267840d156e11fc267882b14b60cf42068ab70e5624b2415c12d099e244c1be837f099e103455b872b10c220ac3e3803b27422822430c4cf081a2adc23fc4f712ad1036267847f1512103454b837906fe255c4308aaf136a28b41ac897b14120d3414e898f10c6265e23c8691256d263e27a837f06f621b47ae849692f70dfc4924861899e1d844bd84cf081a2a5c4ab84f510e511fe267847f155e4b2c52d876109d24824504840d152e255c54d897a88ff133c4ab84cf09d211fc348898b14b621842068a97131e25a4516498f86b2133c274847f0d22262c52d88610a02) (ReplayFast.packedGroup 6 0x1d9c3bd8777086222b4655808f1b8a32ac01d8d35116e371c6e4837309f22fdc9918c570b4e052418690411fc63a0479448b79b8e35a418086f91ad2470c1b99048915b10c4035802b0eee1dec3b388ad06a20dcc45b8449195a37345fc8343268e1f1c7ee87d919f922deab493570a1632c447088b7172922b6456835306e623b46568dcd1ad62fe41a18f01268d23b6ab4844926ae24f4658948f172922b647093470f8e224c45c443180d61d9c3be802b06da0dcc45681e3086223b469a8bf71b9224069f388f38f8e4e82476c4310eee1dec3b3877d11da55a41f0850b1102220c3e488f31fba23e45dd48f3a74234ea476d56907c21b8c28548ad80d60db43bb877b0ece1df443a802a89c3220444190ff0f9213844e880b1015a275c6808cc51c12414407a811501fe272a449d0ff21f6274467f8d0125da334a43ac4f92ad20f8445c850b1102220c87f90fb0f9227449d08cff1a023314976818719a51b8e440888321f61f249d089d91a750e061c08de48dbb057488e821f0e624712271c42309c5181e1aa85108a37161c0e844f99b92371467d941717ed13864e892851a010f86220843f1b89096e138837080d704d40358779014a00ac22884bf275a02445eb8d7904b610ec05a8f511d1e3384134806d1885096e64b8d79087622520f0c197111506561a781f2830310141e8406b928e2f5c36e802b1b1e110409a806b192e024c2f690191b221eac44a87cd0156217c3ca840b07d213e432289550c020f82035cd8f069e24ac6c984f703c6110427386e31b2201ac39f85e7225a18040488901015606041ab937304b6095c6218893042a4b120c0cd931a9a1be4a9089cf1ec501ae1a7892b1b2611043718d910e56078c0f884f9044e293c2738091120202ac05880ad03020d5c9b98c430b4e22b4300860704b6065c301819509c2347c1a093a10f8e1f3487d87b10f2a16b406f89730d7a01ac43b88750f1e078414a882689c30d5c3e2829d24ea0464270801f13023a420c0c34f1256364c6c884e71a9a1be4a9085ad0a36235c46c905f0f261e5412e8c43060e0602371c34f1256364c27c84e70eea4b8c33481f30e7e347c3188d830bce02449d089010f9a02ac42f840f08160e241f483e187c235e236ec02b1b1e110409a84e719c22f5c47d82e509ee23b464b8d930bce0d3c95046d78ee60d3c2fd8a990e461a8447944db8c46136c99584d109c61b7436b89d5027e1b8a1cbc6212766482c0b884db06421b5c1cb813f2959277e39183968a0f0e2428389dd9572103a4eccd3925da344a4eac3972565054e0a881531285273e10a9070917322e45fe48798f92220c03941818b4e4a440c0870a88c303f43c885290d2611843608878939b04544e5d20f001d270e3b087c0937b3314a8a8d3a937717f42fa8024935f13bc29149ab8d5a38624c7c44913d925ee67e956117f125ce2d085eb0c91259630285e90c89257e7c28ece92b73f743e349519b9a372c6b5418b831653da49ec93d1961253e91a868b2925252e1a0812283ff07fc4e84949a26e4e924a3d3ad0055251622388ac92871e3c43b493d995e1b1464449398b4e0c34389493383725282439c87317f9001e0038faa8f17001c3c54931800e462a493c00729b5247e00394b68273001c09c400f800e003a3c8c0070f211e0e003878290eb001c43a4877800e21da486c00724c914a600385288f0b001c3c2478f800e1e3a3c4c0070f1123b604888ec92131694388437b868e0dea480d121250923b605a80db0f5a1ebc87f885b217639ba471c6012921222673a888891c323842248cac91c332c46349515195922f60f1826327cd1bd637a945291732ea42aa8bf88fb31cac99d80b503ae443435d87d8916f3f74440487397f61b145e448618b4e22b23f8c1491c051f0e2f380a68a231404288402b80562b52004c367107621a4004474b8ec21c8c288c75b0dae1442293c8351d9d148e87b92c088cb4d64a404379953217ec55a86a70a6618642da866e85bb1714457402b88ca0d3c16e852309e22d7c273877900561d9448587c10e7e2d845a08b3316c6179c76788390f2a0de2291c2dd0a462d0429387652a3a2d7a293c52316820cf4232834f05ba1d2c27387790e7e2d842f3836710721e5429387c182e219a23a5c1350a47119416e83550ece00ac3dd8ae916be4a345b08deb087a220c44387c90f2a140497c891f0c022d5432286472902179c2d38b25112e2d8a163c169058d12d61a1920088cb11945a08e9715fd119657f82dd00562d7c278928d0a450b765b2846516260b745b0930f11ba20f425a88a3168112d65b2846516260b745b0930f11b621a446c879511aa1f2427b874b164a52045aa92cb16c637ac5af8def096a179c4aa8b4a8e972d942328b1305ba2d8498788db10d223643ca84f71bd62d7c6f792e30bce149e5b1837992aa12fc5a542dd800e0b745a0846516262d9427b8909067a550c1b38833106a43fc87d87c91c124a143a5812301ea02e405b822d006e0b841bc42dd85ba09e44ac877b09d22d5429394f51649149e3bd82dd04f22d9427b87c10ea6412c440889d16650b7657f852708ca2c4c57f81d716ca13dc3e18b61261e182c46c920d100608cc0bc8b6116262d941a191e505220b74a108b328f871dec2328b1315fe075c5b2872b014a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26ec4f941a1804645c412f80c903c61fac8de919900b6508c1a3835322da103425989e50c4a26ec91a94b325d212ac2588de32116068c286903f20b2058c44089ff14f2283461740cb89fe2922064d1710046104c4f980c904be508c1a981e3096653e439a8015868e10340f183530cc613f403484e50842175c06591db002a478c4b740cb819613f4206835304be078c1a3821b034210bc529864d031a54a2209d17100464664312917100460d4c0f1825f2846140ca7c9199237a164c1a3840d0cc610743718412883b13f439a89bb09ca1a2c20e84a28827008c8b8835304be078ca118347081a198c25980c909fa104c4fd9457233218aca7c91bd0b26180410e901f0086492c01280a10d0e1a2c1f8874114e229a4845903f20b21dbc4ffc7050e0e43223b7c50d11061f243f389fe8827466412f91310e6a13942098e94819345c40118a7b04be508c1a389470ede13fc20681e3073218cc06491e3096200546f180a10d1a128486f86e494f745c44f2802280b7065c02d41a1802a057c0d049f384be078c1a389f294f32fcc9f38dc294eb29149a48313117647d49394a7189d2493a533c9bb044129962ae948c8db313fc36c4a5989a6128a524c74d0945008e2588022945b377c36a806123fd068e81f901b104241642c685d30ac600140d98ec0804745c43bd8de3211612cc42380230baa28b482c903f104228e40d189ed0e0a523c61449f998a2314c9768c34908f1d9c8b8482183723b023f1cc1f13da2df20d1cc2713da2e12066d1b113da309c2d28c248107068c8a685932691016e37982f8804712c48b88503068e12cc138836d00463ddc02d877b1eee116c024808300c22964a6689f8810703340409451010645b43468735093a503c0fb8a62809313f40e287e300c22964531804913f11f8e0e28a6723fe164c53140238956008a159c32f03ce0bdc3758024804712c48b880230ef6378a10cc15d0701071661d8a64804745c43bd8022805b0be417b81c521ad008e8b882711d2a008c168808709620db40d284b3068e0d7c0f8908b0a1a220c44287c90f26292410c859d108e1aec37586f30e3626ec2a5816123ba001401691af0fc620847758a1d0e121c441598310908f0be417b858d1eda0cbc15289bb043908661388e9506da0d1c9d181ab23b2058410c820722da211c4508740949345c41388e95004612c41b684b3068e128453283ad05ee0cbc52485cd1eda4af2524d17104e23a54011836d09420bdc1528331065e12c425987b72116143444187c9010e06ac0b0884720ba28764a58a48804712c48b884b30ef627ec1b6827114ce14dc1d68a710b12163450e8a2703964ae4050820729f2008c1544a7186da09c41a393a30356382c8ec80a1040e008ca5d4a6987522282533d14d13f129964fc858b03a127e60e889f90395298e0e881cb0ac64042530c58100fd292666589ed178127ce89889f3043906c622d81b0925729243f38c288363422c83041ad835a24ac76a81b12051296e161833494b301840e84a5384be078c1a39293226129368cd8a38949705748e2911c949327b449a8b86948b30ec98992a326364d2249ac9350fcd290e2f1863494770ebc2c04a39970e2dd4a8a8b82945b0dcc8b84a25984a27b45c1468d844215a410d46638d1a0cd229cc9850dca009430d89b084b3096419485390dbe198a3e0c62d1489198e39186630f81288e38482db0e2528866a583891a91286e27f932a943316240ed4a139376155a508c34b1c55011e1c9856b008d283e2638508941713fc3b092dc94132f54a408bb49407362ca408d2693ff351ca408dc293fb35dca408d1a93f3158c2e649f7a0c23e0c06a8eca93e7010c8ed49f1a9022d6a4f7c5fb251d27a623389ba93c7520458f49d996ba2d64a8a8b1093ab2c3c5a99515169d273e19c948105fa160a4decd310206369a4c0c339233d25ee0f38220928f078c738446b88d626ea49ec8cb094524ce0ae827521f106861548537034124b619c9200911f2204447888c84bb078c12e821a925724cc0d648ff9dd23b84839909891f7140c22d908b11c123b6286935301bd10ae47f842a91c33bbc7b98f8c88d711ac34748bd84ba057499b48b98bf63e3a45bc357117922b615194f891271b147244875860e49fa1c1d2a326360e0a371c4b108b513e621b850487c310f45b642d7886201ac1a483e109c2516416b44e184f2484216bc02b086213e41f086e309c21be403582790bf60d241ba832b044227ec0cd82d719a655845e446e380d6181e13c89a089f3138403583e1086209e42fd8349005648443dd832b06aa08740ae843f0dc61432270c43107c22a6403582790bf60d249fd87230d420dd419592e90b8e14cc8b143e1886201ac01584e109f23d3c28183e12ad2142c44088b911260d4443a44f98862450c035850308620d543dd84e100560f844bd860709f2143444188870f921e549d092f905da180455a86470b4e34e2303c02b12f601ac28183e108620d5497c85010c0218b43ad8a3d0df6179c49644e1886201ac1a493bd005601ac21886072ad2140c1f088b912f623ec4568d0105a20d442858881030e1382456c50307c2024447d8d0119a6523c3e988f905b626f47a488970d5a085410c944c8c0f10c4391860700d513e6610956116fd10c6035802b0efa) (q (ReplayFast.packedGroup 6 0x12cc4dd89f3095600b40f188e722e2008caaf825f081a12c44bb8881110622143e4879300c23f740b7c41d15a501865b88b2d15e20c340304015a2e2211c016840d096600542558023040605ba00ac35304be078c4f985e70e6a000400a94f8840700b48b88243233102060008e0d066501865b78b7116ba2cb49838af0805b12ac8b8802d04f20d1c040806106ea0cac2fd8a9927f62ad491b89330d4e14cc258821480c3008c0309171068e0204016827909660dd419594d7068e09e4908816f0bf60324aaf87bb12fa2aac195952d02be08848ed89fb229a24d45888a0d161105be5b88b5d165a267459d40cd95b64d8c5664081a2e21dec0164061a2e24a34016c4ab004600b404080cd038a377c2588060819b05bc0408023005a12cc10184b1019905be040917106aa13fc3ae82ef1d5a45c41aa8e9f005a008c0b78aef15ce2b8c4ce8ab515c102062588023005a45c410484b3108e080c2818ddf243617540da849f0a06422c22d8080841312c4011802d0966211c10185032436175499f420395da2b7c0d38af0838b13fc7568fcc810323fc4ea40618a061c0c845845b214a42dc77783bb13a9012675e8b52805b12cc8b8802d0f760d54011806101560d1c1389211009212c4040916508862b42024d19b0091020659b8b6f26c62db2030c4b1096645c41a38271005a48442818375065a0d540e2845b09fa0cd445088cb23ea48e452185e30aa2146a024cad91592545456e402da2e209c41a3804906a200b40408061039607440b085bb1eee106a040c02d22e209c41a3804906a2080c030c19100c20914a28808102b245b44dd4203a2e209c402481cb03a2058410441ab8826080a016c4b10a06116c0248223032245c41a381ab248200b421087270b9910862ae91f510461d02016c271068e0d4474f86f10b9a157401641aba116140c22d80490446063c0c8917104e20d1c1a880230356382c0b08159056606bc91a853b0a8e1804aaf850b0956220444189d921f61f2420e930d29022cb220ed4811595088e8b882710092072c0e881610446082220dc2a90dd600944dd897a855351d445f8a66844709c40e885bb039605841f283a909fa29a49ce88cb2346290c3a68ff90a8d082638d82f8809345c4138834704461bf40248061048a51448f58081229a056488e853705520db41044049a2e209c40e884b1044645c4138850308b61c9c0244383986e1f3c10e4223896245c4281845b09fa088c61d91a31142232c21685e30196080a111c27103a21c9c5318334834310f45b740838b1a26ea011c02301063d3c8b8416f9d5a0e0c0d6816f089503362ea81ac810745c411181a10046020c7bb83470bf62642041c0cd22e2088c2588023010612cc10ac9591532458ca30855f04290cd622d81c50859020e8b880230f760cac0d0834701063ddc11085fb0447008c0d084b10445020e8b880230f760d1c0d0921127e627ec04192b90669020e9ea8082866b45c428180cd0342008c4fb93f30dc6021c21a834724224c1425981d10b3a2a644bf86910a1a220c44287c90f2628743848713066a27b43e982db19a2520465f4335a7e6021c4fb843512962f0c49a8b9e8447140c0d84215875a174a100c271068e08441008215262a1cec19a816b02ce37fa0d0d17104f212cc13881a1043712c42ea42158422080420e8f42834345c40d080ab019a008c97c827904e2140c10a84fd035a1b8c5164215887e29320d0d17104f203342818eb509aa008c0d08215262906868b882790a061b8c8b88279019a008c21683a911f5033625891710966008c0d08223043603342c385d31eee2992066c0230342088c20d80cd0bf619e2066d1710966008c0d0822304360d1c9088e7f0836422c066421b868e484473f801306ea0cac1aa91db044207442ef85870c9618d2040c08123d6086a20eca5b0e75088e8b88279096609c40d0841b0962175484586d5004603320d0c2230342008c210865513ed0afe25885cc844745c41a38023034248441118a45057e0684011841d086a4cfc5228601125510860d080230a061b8c4fb42238342008c8b884210c3a07448a689fb0446193c74a4421a2e2008c0d082bf23ea48e40e8859303ee45344fd8222857f45c40d08023057d107601189f68827079c90e42ef86aa244a111c34704420cac3dd420f81223d2a0d7c35122d9068e05880ad0f1d033681990c3210e06bc06684b10fc506868b8827904e2180425982ef23ea45fc0d0820f13f622ec8b8827904e2008c0db84128343088c259917104e209e417781a10c02008c1a3841323ea45fc1b581ad03464de2209c43f02c628e428589ed110251b46144223896645c4138827905de47d48bf9239034218041a382230bce07dc8b8827904e2008c0db843f02c628949cb850a85df13f48b881a100460d543ad86270dca0bbc4298ead06aa0d1c3aa8ab509ae479a177c02322e209c41a382ef02d605a47a142efa2e20d1c2fe8222834729146ef82ef14e906868b8827900460d1c0f3820509fa068431a83ad0b1e296439f41a1a2e2008c13c832b03ce09c40d08201040a008c27e875b22e209e4138802309660d1c281844b087e1cec8bc84b108b61f8c06690c283432914756820281931cfc39d84e926b9008e8b8802306a6097c0f18347284603248b6805b0342) (ReplayFast.packedGroup 6 0x1e4c41c87f3106628146158d33000e1e4418785a70fbe1c4c49b86930d2e156436381bd0a5208bc11483eb0bd2177215bc30b02062a1c62a80070b4e1e7438982b7038307040de8071045e10e4891404d867a0d9c41a87c9106643fc043834f0a020694139821915aa11cc27484bb15d234fc5568c011b8e03ec71d80b915c21e2415a82af0f3e01347638de70e62516a574c34f04e608641b388370f2620cc1ac8aff15d22ef457c8be495ff0d646d48d3515f316941858abd20821d7c532901095d343fc71d84f5017204a40848ae106162814209810495c309cc71c8ab915bf04ec09e882695ab131422780f301562b0471d8ac397de52045de4ac19b72520469a4abf8b4e2af43af860114e92af61a786bb0ab64f0a55cc07b034a09cc75d802f12d6013248ec781123a2adc5128a2f193232d4609830f27dd28be1a187ab0f9220d455c8dcf1b2a28bc62c4ab98f561f343fd83430bda3a5c62280a9044a217469081d5069a25ba55bcaaf28a63262557caaf1d2e338a557c2e51d2e365248ec781019e24741138a250132025c64c8cb5172e269c6558c13067a13d41878a4da4f6293490c491d8f022474055807b155e1da404c80971966326465a8b97134e32ac6358c7d067a13d405c830b06ce49ec41c81090f2a1e4455b843512e625942cf8529124e1afc4644ab78ed231f44d38cb512e2292425d8ca3087225942cf89272105247604c8c99172e24746554aaf8f020d642808099193232d45cb8cab194e0cf427a845f06ce24944198c7d10da518c18985970d761d3424b93fd073a3e1c09b4aab9ec23c2c23b8f4c9553059c00f4893861e395a1fac4f508be0fd232cc34d0cb119c62d986709007236440188d71032224a51cca391c410c5e27b86c5060a44343a480ab11ae237412a8819107a05e418b82e6954f0c3c551d3ef012e023446189bf106643fc87d8a79a5a229e2550c4f709452a76353813e952f256c3d54a918e56117c84792d08b075204184858289330d1c24c4a8f81324a643d5424f849e134426a92e69513377c0559444824b02640928de8950b532c41244e38ec6138a540c30b23f620949f789bf1066025c04690ff21f629e253dc3410d11296682580f114b129e670492850b5a03d405c86c5139929d632084032245257e362895e94e31514a3c4a67869e1d0445892e894cb0d3c2fe855f0e81298e1a785fd203d22b60f183571159296e81d903f08023ca252cd0791e9210048434a5383c64f9a526c1090f15292e3b18985093e1c86295872094931a9435985488dd31ba4211813f05dd1c8630d8720905326145458a990e461c0c26888289487450c66446238f56324a271c9850c464cac13784e309a217dc7c086708413481c10484228cef11541d2c5c7050219dc33c8fbf0bee050c39486a1074a07423e7c34909d24c5439e85f70be21a943e7803894731f6c46d947a90531a843ab861b004908262b6855f04110fd61fa8828945b38846424a25818e099c0c493328bc70d2c3b086ad0aae1c8c2fa85e290fb2a644ac8985026e134430d887c943b0a741ac872d026e1bbc0c8916a943717f439885f50ab6119c2a441e983d225ba4ffc1e3105d27de3d58af893db11347ac49e58f5631a24efc7890f512766a9086c31aa5207646792d1179d15462fd86728a631544a84406584de031c312842d103a019429849d58eee093a0f7c1ef0a1915ae1b98f288acf159c2b594029323252c82880ff131b03ec3c549778c8a0fa405586011d6925be1ab91cc92d71e0c3ce493d817e24d6061801e92571d8c50d4913818e0fca47dc0c70c4a4c42473ce91003d232e063825091770944070868a85d70c1c17548b9887a10fc58b4543875204ac055842d14d2150c28d486388aa14cc33a485d8f560264a034853886e10fc57d47cf8a661f3a428c3a90ea90f4e1e98672908f057c00f45f98bf23952104c21f01da19e20c1c2f705f20cbc15182a50322063c0c1820890571a84012416b81d626ec110821f03ce16040b5802490271eac64847e3886e10f46da47cf8b6a19da3b7c7ab17391d5687d84fd1c0e16b426f92608e971eac5814735887e068238dc137237d1c3e0488099160d0f8621f83e086f311341bc42038ec6080a381c76113bd09a61a592c8831709a40c546fd8a021d2a36bc76310b91b563b0870e8d170d3c45c4663a7f61b5a1cbc763072d136e3b084da85af005416b46558ec220aa326c6db10c518563b1861480cb21440324635819e508a2f1c761131906d61b981b48bbf0cf42914593869e17ec3a0444b8d4a1acc2254551a1ea4bb22a3c763130a0d3424f813709a61cec2fb813f0dca46fa29cc33d1d09146e27e893c89470ea427e90ff21f604ac055939d11961804a1484a2893f0d3409b873c871b1eac64f438b871a0e2c4a1444b8a6614ea210c5fb053a24cc0ae832b03ce184420ec2f70de604da20dc09701ea1e2a209c813001d0fce227939c84b31d8412c43d182f616a4815433584e6292a196c2730db90bbe1a686b50e7509162d38c4a848716941c483d0844704dc39d421581d64472104c0eb0441080e90586e70a7107b6277896a80c30fcc0f6402da28a04da00ad171068e00b412f8353002a0dd2011c18313e618948cc4015a2e21dec00a9171005a0d4c1a381e304be02048b6884700b6))) (q (ReplayFast.packedGroup 6 0x5fe62b8fcd288504461f591430222373c5ff8d6d136a0ba46de91a91a7904460888cd51a0a082c5d54111867a04446008d6f1c422a6c3ea90ff1a7e1f2441993ed2b02021c62d817d84e64ed2088c33d06ce20cc41a8837102a07043e4879327da43940438097011a06045e583050d9604445de94c3126e1a442d38335170104463658953052620fc78b80fb10ea04440bf8b810f22249c139817c85d70bac1968cab1b923714172914319f50cb6200832d19662ffc38a8d6c8803300c6b88715196d0cb68a1832d19aa31ac38a8baa865b0cf41728b9719162a6c7108c7d21fe20ccac08c1327ba1abc194851085d70bac19643eb9ba6300c1058d7085d73a5c65a8549172d0ade02682b7260237446cc8c031b920bac65b83eb032a3704200833d0f9220d41b087cb10ce117c1a781030612317413985b90cd2134c32689bb0e761a4423e4401a9020fae9ef8d4085d70cf427a8ab3019e1eac17285ed0f8e205c683885d21fe07540ec8e3b025220bc086810918ba02f40a589de856f013415b8d971b2a36346cc914305da338c295852d05ca32641a78ab50b9634842318d84856f013417588cb07d633ec6e482b71b890fae17583eb069e373c6e882ed0a5614b455a85cb1a7a118c6de43eb91960fac6e98d05056f0adc17643eb91960fac683834f22860bb4295852d156a172c663846319e90fae1a7833d06ce20cc41a8839106e43fc3e488650f2a1e4c9f690e5012e023415b82ed18062acc27a8e3b025202e400381090f6a0fac6a08105053a4adc22f82c50d22057423c8c5d080a100494843eb95660d3c18584631572370462e84e90b4e1cf43488712856f0cf41b388350f924fb40468097010e0d3c0f880cf0a5614b455a85fd0b961cec15b856d04e6087a175c2eb065b3a5c65542eb865a3a5c1758cb4865b32cc6e89143155d0bae19e8e97196e0bb41b388390f2a0bac653846318fa0d3435a92b685d716bc2f389550976328a026c04d0ec236646018dc91d2e32dc1758d7112d20bf41818d4107023172175c7611b320cf41b38761106a1f249ef94aa809b1e040268609258e0cb45ec8d971b1a353c671810f0d96388417487d71a4220641c082eb18890e061a78380865b0134304834f0f024b1c19693ef1f5e48cc1c0c15d04e60e02196c33d065a30046e391011add0cb619e8097065a023404383eb1ad22fdc6e28a951d9e0c144198835107207043e487f321ca177462b817b0b4e06f40a385e91a6a4edc16545e981f638d478b814f02161b0436489428bbb3b3c41982730bba1b7469a45dd84e606941828a9517ee0cf4067829301f6049a2acc10b0ab1049e71c8ebb024e013c2acc96b0e5d0fae0468097010e0cf40c08bff17963b3c18286cb106620d43e490e503820fac5c085a7126d0fae4a9827307d61b745de43eb8d9620fc78b80fb02fa04440bf8791124d07061f586050bd2077c2ee4181811a025c19e81f1019e13d41058d6d14520d9c4198835107220dc87f87c90fe61e543c98e3b0252439405c80070f3a1f7c0c08c392466169c3898559038106060d2827309ea023404b8087067a033c1b38833106a20e487f87c910ae1e547108e3b0252439451480ab000e03cc3ce8435089e1cbc0c08d5a8c1318245ec8c991b1a353c38ad0890f5518263c08609156e0e6431980c706b64fbc7d79233069a099c9998257031a0cbc38a82c88c131d34304809919691d3604c8c988c1302645cb8cab0a93322c105c30512d1013648e804d0416514c6cb420b8f02514c6ca8d8d041631142d385491a424b1c1ac9463062654d46ef874d28c210b441680ed0c1115264a5885908c624ec6c2420b97b21e046ca835904e62594690894b08c61f1c6c290ff09d238ec055897b0c1213a41a7835901da25c452487410bce082c2fe800122da1522304c5011e6203cc227860892f71694a674965943a0a740f38c108d03108c233404d8f022474963804d010e1a044b2897b1a4125966cb8c451b1a21642318d851b2a365c62285a7097635ec2ea8439208203c483f493b89d20d3c1ac85010f961e4c49d46818f022474280804d1b1a365c043835904e61b7469084631b0a13a425d8d7b0c1207440e988b3186e3af2304d23114ca17320c0c5a503022552231c45f124901360268dc51b9e4b1c043846318b20ee41878835106e1f243c9897b157a4f5c69e446397fe13d4552833d010e09cc36e8d3d06160d9493d8833021a042487f8ab91c7501369638097067a0134196c087019e34144ed8bab19f6118c185830f198e0cb4611446389ea2932026c33d011a025c04392c703e20d6428080cf06ce20d441c88370f921e543c990e5009a25ec15b84e908c630045de8b8106162afa231c4e9067a0d9c41a87c921ca20dc3c988390f2a20cc87f808d012e0d3c1ac850115aa34fc5568dc701f638ec05c84bb0f2236bc6d6843912ca192432385e70bd6180430487410ebe14a434886bb052e118c3404ad5957a0c2c1878c2a957b13a41a783590a0212ec6d6893b8e262af4348875f08ce24ec3a042b7867a0d9c41a87c921ca2b0434b82b715851a5e69f81031b7d0ade19e8367106643fc27a8129021238ec05c88350f92439441b879310721e543f982b70d2d25ee1a78359053a518c18992791bbe1d342ad8423105a25ea34bc367106e) (q (ReplayFast.packedGroup 6 0x1a7c66a453b9a0a09cc1a7853b031e0644ab78771198e341415591fb07d633ec27494890b9514ee14692bb10662094663452d89ee177a23ec47d0a5a2abc659452d867a148c27b82e5172d11f65578c6a88c317040b081d282d30d3c0f1821d224a0d6c93a81690c7a18bc314889909ae17420b8c76102e10fce1a09430866b0d047ea869b25f50b7e6c682cd9faa4a5c55842c7853a0d3c3778423026e0b1a15fc4e90e82292415bc1e727990a1e5c08303179509668e38c00846f073c8978fd4822309840f18110839f040c0e7423386b20c4a10dc439273107d63c4867a839f1a6c52041c5869e178c356927683030ca49ee412784c2078c7d7923324ea044645e821481cb0c2c6fc4067933a12ac6c2404d9a9e3884a45402d89663712006c04d09fa04440168d951b32353c03382591b2e03943e0800d1b0a26740e28d2081cb365403382591b2e353c2558d85133a34841c08c45060e365403382591b2e353c2558d85133a34849638ce314ae2f646228a4501ca11b49638a45032605ec2d38259024e06020c9c0e12a0603aa0c0cf1f1e4a03c43d385d50b9e29a4532412782f64b1c522899d04b2021c04b808d059a0a1c45488ab1f361ffc40a819280cf32643d582e50bda1f346718795265e18cc4898d9712aa35ea016c04d0222019c0168d71024e06046a084b31ba60c149f7808702fa086c6e88c5d0b4e42320c0c4b31ba62674a39412789661e02016c4fd04b200b43e0800d0302049c6de8dcf1ada267469e81c5956a08dc3ab86e70dca26ec8c741819f5e48cc55a8273057e382a093c4fd258e09643e0800d024e073c9f78087030207140fa8ab5046608de313853f042e1b944cf42338f8213f415b875683eb331ca218c2a839f0cf46b78d1506ce20d441c88370f921e543c993ed010e073c0be9232839f060461c85a7065a4024388412785563ebc09381df1d9e26749f783eb106620d45f78a87012e02340e087c921ca073c0c08c5483bf0cf434b89b6824f0cf49fa8d62801b0d3c00685f50b9500b612c92c7024e373c5528bff1ada340c1828ecf27de20cc41a8087012e02343ff88150f9243942558dbd290234f41c08c59148a064c01683ad105a512a0c9c17b0c0248ec29f8e49046608dc4cf86c9063a077c05c82170a961182093c259258e0cf40c981f5024e291491993ef06ca20e43ca82cd01cb18b437680e4859b021c12c92c7069e0a1c300923b05be14fc4cf89bb059a085a16fcd3f065a30aa143c259258e0a1c016c2b700590a1e1438cc6858b079496d42b78dce266c4dd942e850f291469f8c2b0b4e05eca2590270f4e0fcc2ea412784e609641a7833d09fa0d9c4198835107220dc3e487950f264fb48728381010e025c0468d3f226612ac69980fd024e18b4376875f065608842f38955050d049e5028bbd258e331c13981a509fa033c15b82c50ebe18043ff812720920c7416f42c5869e0ca419582c504410ade12c8d3f0d761c442d28287896234aa0fac19304b24b1c19e80cf05260bf455d93ef106620d404b808d0f924394a4080fb095636fc67a8bef150e07040e78c5504e6049a0e7cabb10721fcc17e85a702f617a40de419384b24b1c19e8d6f06ce20d441c88370f921e543c993ed0956358ca408d15070230e452292330b4e0cb438886010d7600b4072c3ad0436166a016c4fd005a1d7a033c04d0222019c15b87c122860cf42358aaf156e025c0468367032620d43e490e50956329ca4080fd01ca31f20c9cc6b038a304c1438e4c81cb0d345cb84fd01ca26c43ad853f24ed03964d386df0dce32d418280e50a7e07d2033c2b708d61d840338cb3275e373a033c3350ec211ac27e8e97196a31f41828ecf08da12ac1a693ef106a20dc6538087012e02343e4879321ca03f423e81cf0c5a1bb41d6875f06520cac9e092db003e03140c9806688fb0c1460985a70e221aec1cc8c6b050e2914a2541cf8ec2073c319923b0a7e267c0fac2cb02ca085a0e7c761196a0c144d38b9709fa00b4072875e805b0d34194832b05921cc401640e5834a033c37380e51d7615647dc40e581e20394411934112e214ec0fa85d102ca15740e7446b9d2e322a19ac76105563ebc6f48c8b196a2674a6242eb87de4382162c73108d504460888d951b323ab43b084ab14e61b649e78d971b0a2abc3168d210d363264a4087cb0f260b1449c8c44858b1bc46fd82f90546063c07582ea822312cc0888ead1d2e32dc1a7833d1ba60d9c41a87c927da021c19a8d4109560a74162815d222631741878a58866b3ab4a40947282230444259878109561b649e7862d066a373c6de8e591a790fae6828cf51cb2331a19ac6d90c024f3c255833d06ce20d441c87c90f2a4fb487280870d2e3e8c175832d1856520462a432d8b4e29d2175c6f106b20d3c13982a91bf6063c152816a8223044450582b79d2e32da088c33d0f0212ac53993cf155e31f465a8ca706164fd2026c04d056e04445ec8d951b1a36646a7914319c60b9464c81711b2e26d41748d8523523482088c2eb022206540b88c031ae237046e4833d1c42441c87f8d4110661ab4902958118b905c6391834f02e21bf44e18329065a463c415873a865b134c2fa89bb0e6e1c0c347417f8f121e7c9be411185d604446b48dc71b920c14280914319f605fc0c0c2732095) (ReplayFast.packedGroup 6 0xe5c1818c130502171ca7b8c3b08550e5e6458b97021e3f02196cc8b196a0c144d38aa3172d08ae65b8d4104561dcc3e18556845732dc6b893af1ba5052e060800d0452052c65b8c8b04560cb465a431f85fa0ce418f432d85fa0ce45cb831f9c6e32ac25493f5194d08ae17e8293067208ac497414b8556030400681d702950a9e0a48c388183003411481251d2e32dc63e834d053a4f7c65a8467134e0cf4553922f1826048c14093c108aa021c07980ab018a0304886801f0d8611b46554125824a32dc5cb89a7150232d43b984bd194e11541d28127182504960eb833d1bd2244454781250616051c3958dd325ca3172143c72b21f6209c2d686bd130508a63b18f45045233546358287198e19548d481111a0a33d467d89b517550a1e66a8bab05fa0a4c04c833b0f5624443e387cb184643fc4078e2119f612ac67a82370206341415c814725c908a67a2822919162e5c3b1828718fa19548d48111196a329c4da8caa850f0a4c17e8287195612ac653831f072e32d2143ca5d05d2441c35d8cb50daa329a114cf45045109a63b191a902220d344c2873f0e76134409b87570b1219bc22b84c484bb1d8c22a8501241646ac411842d0b2a1782101c76308aa18841018eb70bee1cea114c1d7067626143b1814b069a19546f480a7151e48cc2f3814705021cec0e985b7026d052e19d8de9151e051c0a541d9930a1d8c37080390bee1a0409f41118ec604420a5cf6f25ca3eba088c95d0a8d02161858de880cf26143b18a4b240e1bbc374404d84d20442016c60b10064bca006c00d019e00b46ca8bd9010a013462280670296232c12e414b844e13dc52b8c990e9a17b40b6834301521f1c42e881721fe07540ec8149029638240958d2100aa0d344b780bd1a9e1ea4083878880cf2f640268c451b2a365c2d380671196353c18386c50b5a235c0d5c7930e21019e6cb8bd919321d340b68a2f0f8e4abc6a7404d809a019c4ff825c80cf27fc6a78d972872363412c80671a4101361338c990e9a05b43e380c721fe43ec0d594c7009906ae6cb82a7287616b2042c02d1b2a003467182e5193202146ca8ce3188a2f6430584f70e861cac98788d511b2236c3e488650f2a06ac114825d9a9e50e4a45422997b2338c98788d50f924e6c9ef8d2083571f6c6ca82e519320d3c3c08d970b4e448c1968641086a10e44a585e71af6348439d88b10a861a446c283f51b1902166ca8ce317b24c3c46a87c9010a4e6c8558d20810b2f6427b8ce31b2a4c3c46d87db025602ac46b881904e60d3c3a187811b2e02146a794391b1a06ac7d792bb1c162ad49028c3b0b1a17340ed844f0a3506ae1398d9519c6182c3a182291a424aec0ae81ab212508a63628a7b0526053e11482e6810b1d0c3c08bd919c613dc6ca930f11b61f6c09580b70172235413981a514ae033c042956f1a4102163e4905101f6252c01b81f51d9500b6006802d029e02120ddc33d20760d84823883508ee45020a7c33d1d2e053c5cb826106ce20cc46590fb17960a1c4678bf709661d0c3c0904a829f0cf411380cf029e078c13081bb119608b47b78367106606049f3422d867a1cac46188352ad6106a0ddc0cf044e053c39588cb246604f420d414f9d2e304c4d3841b061e0c241818cb518fa4f7c6454085819e02145528bff1a06001c62c4127867a160a003c33d09ee1cac1b3922f106620d441c93ed21ca43fc87d87f3011a025c704812b261a16b407a8055000e183c306822d045e1e3c007879d0fea0b8433f88770f1a053c18481bd0376168c0384085819e02145d58b810c160cf41b38523106a20e427987c90f2a2fdc9f6832d09663002042c4f7067a0d9c2918833106a276c87f87c91c1211fc095402d801a00b423089ff069e049c8558085177a2f2c55d82fd106626fc87d810329d902168558227019e0214a1c947f067a1cac55d82fd052620d420d813b0fe9021685589ff1a2a27fc0638a6304ce514c043808501e606542278d630726356c08183891f4d021651480c7069e099c11380cf010e449412e808502be11ac30080591fae0954194801f031a26ec237871c88d7025c27b930d241a235446d87c90fb643944c6812a883713dc19e88c327de49ec4df8833012e03d487f878b025509662368110824f27fc0f182670e861cac3c0813d024e30045e582590d8a3b3c9f78833010e43ec88e8747177a180478b80c7281504f619e813b027a2ab451487f50a4d049e06389ff044e033c20d81271f5e0ca4961441b89ee0cf49f78f89137e106c93d446188ce11841538e9708d650e4993446188c2119e74b8b9688c30cf413384f71d2e32d41538c8b062e0c1447142a7a98220ba016c00d0a7611f41538bff08c235b4a1c802c88c30cf44d58d3d245e4e4a153c52d17560a9c66a94391fed0a9e5d5827308c216e44d5853f031e119c4dd82a70c9a134ca7d4467998e0cf41a79197281a33d21e6c32f07990a9e4d58cc704e60d3c2fa89bb0e62050c15282a708ce03ac67a82c52902007c3e3815f2aea4bd229fc9ab198e0a343e394268a5b14b419e852306ce13cc41a8bf70f924fb4043817d09522b0a29dc7430f0211f429d8aa517fe340c6e78aa315020c1469e956f1ad914ee139853b18020cf41b388350f924fb4043817d20960c2c5de453b89ee14b4682833d0a76)))) (q (q (ReplayFast.packedGroup 6 0x80e19f8faf04061a5c9fb891484073ebc1018369979626745f742038ec60da441a93b30f920c8410183ea8297052c16fce971a41052e16f841b0296092c6cb8d850d36400c08187cb101e219c98194df188a48946bd42df844e0b7c1258d971b0a1a6c80181030f96219c25894e085bf05cc6cb8d850e9a0b7a0a5c41b0296338a235c24b1b3107663b189850e420762203c5a7061a101a233cc2b052630e2230d04d2301108e14e95230b9e3df42c48f3c884313dc344441d9c2614f42ff441b825a0032203d0411cfa3f8a200c30725550ff68c388d887f705245c043f781ea0fd6080878a87d752045608a9b1ac50e963e4816c873703f44e64397900a47f218fc73d0e7e159417642e18872101a11bc9750eb5082e2fd827b08aa2ef46008a1117020c3c81f904308064fba09ec00d018205cc0dd834f0bf609ec06784550dae04f44ed8d051a0e3354182841a827b0cf4067823704161cac917813d27da001c043817d24662a8c62d420b9ae2374c182820b27de3724043846d043e08840b393830b0108de69f8d41140a3ebc55141bb88aa1b5c0dd823705c233d43b48cc685c30cf41a785fb04f648bc9f6808704420b84a95817d1b7e2a1c5538c5485c30cf491793ed010e09ec69f82e11a6a1b0c4ca910c846f3504a958dc0837709ec36b85fb019e11cc0dd89db07d63414683829d08360c3c61189330e5a079e70581e70d4e14920ddc6d708aa0cf41a785fb04f608dc0dd922f27da021c110832f0656079c170841d256d0b86195832f1a7e28145538c2b05e6241c0c882b2837711cc2fd8d411ba60a742108eb30376317435a830f0736514c0438a5a846f11cc19e834f0bf608dc27b922f27da021c10f822122260cbc0f382e1063e4adc93c86a7026e14cc339900f0b1a22fa18fc4731a7e2a4456042e187fa0fdc1fd90a0846f11cc2fd8d411ba60a740dd86b50d4e186429986730b6a13120ddc4730e5a184462e9113061e06ea114d2a9232239a20b9c0c1001a17ec13d817304131dcc3918a9903171a84431417385560304006818b1f5e05cc54584e90412073c1708c02839f2a2c27482ab15323c641a785fb04f62f2c6008bef039e08dc40880871062087c1108ab10ada0cac3a78bf684132a643488a8b09d20ce42fd827b08aa1b5c33a8601041213dca4842099ae228ac6e041738556062c7d780c1001a09ec1048c0105563ebc114833917962eaca74817285c33004127c2ab1f5e0ce45e58bab17de53a440581ce84531d8c60142098ec60ce41a785fb27de0d940438833106a087c11087c9101a051c0ea948104121cac170813d19aa2a8c6b742099ae2370489584e90d22164a0c5c2ab001a03042fd827b03162a2c54c84e91e3208245f78c01061608a46018397049d08a6756920717ee108c166856d2189082654584e9153217ec1a7820904520c7c6e0812718b9082654584e905562a6478c85fb04f6082218fc2ab0d2209ec48386b90d06481c6e0897d020652046d887cb0712219c240418b801a03043b1818b063d0e5e19c85fb18020d8c41a87c9101a5264081869b1faa4a6c160432d98022e044498bf6863f300c600830b057212ac7bf8bee857330048fd8bf6849f30045fb88d117dd062e1a785fb031608a6395833904f608a491793ed21ca021c1578455044203cc0ea80ab0fea2462114d3ef06ca021c41983cd0441062e3b18339069e17ec13d8dd306164fbc1b28087106a20dc11087c90f26079ca408dc108aa13a42c9869100721874339859d0e25030600680c10452092c3b9818b0572093c63e42b985721dcc1378bbd0d5a155c9ee85f706520cbc150813f028a47bc129431786520cbc150894c8573136c15c809907aa1dcc1278d1485731004a77418b84520304006824b03162e5c64584db063e32da0c5c0c1001a092c11482b903160bf45e5418b831624445c0418b84de53dc0c682ab25ca37b42e3818b098615cc4f08be485730034060822904960ae404c816d0f8e1f2c87f88671c1237a417e84bd1ac6040c2598d690986117ca78822a85730ce426d8cb71ae20a4c17e8401065a1eac6e492e50f9612a40a3880f1b82040c15c424b84520034060826f04963a5c6458c7d196a0cf45cb8305072e32dc27b88e3062d0e5e4958763195646a44da8ca6849709bc1558faf072e322c65a83a5196e2e5c19c93bf062e092c4e043a592562e5c1748caa872f0aac7d78de88457356c0878da88453003406084e306ae08a43b993df0456350463e8bbd01320e5c9f6422b8ee612f41ab84e3045632dc5cb8ca729020e5e3e390ff250a02ac7c9826f08aa1a74312886a845709bc11584e3065a37a41848a9717010cb64888c5c845709bc2e3937484530034060833d04de08ac042832d18fa2e5c65a8e1f04520c3c609432d86ae09bc6f4832d1a7e30041a684f70f561f1c87f90fb250a02ac12bd25b283e1aec0cb87450c02095c0f58137256d0cb6137830f152e2ef470f8b80810b089c0678085134e2e5c65a830b08350216137808518021eac48887c718b643fca64422b89c632dc6e9822b1a82387c7228c5c8457021465b42299d5e0d92060c0c11d2e31aa0a5cc6b029634143b989110cee308a0a5c08518d5030600682290182052c1158e97191631f41a6832d0ee612cc0f984c31956329c65195270712) (q (ReplayFast.packedGroup 6 0x8620f9c7632351079e01488cf1aa107963658b3a83bf1adc23a88b0839f1b0c3688b38837705f46134199887a114a0c9c691240905ce9ad8c7082cf45a4288415189ee1cac0eb833f0f561f1c87f90fb104e0a4414b829505ee1aec3a2860f0c1a0542092cb9707f62ef201fd04720763ee47ce903d007e412207bc09d1c8d030e55a827302ba0d3c39f873b0f36210c26884d70d4e4e043ae875b0b1e0092042c26104a21f14061877080d3135c26e8237017500360c680c70a8a0952001c12d010a106c2fd8065010a106c001813d2a564fec0348d971b0a00346a780f71a9e064c5ec89b51b1903de042841b27f6365ca958d8504f617ec1a7821f0442059c5ec89b51b1a11b4070c58108aa4e0a006c08500d2106c00193fb01ee0494042800d09ee106ca958d8527f6365c22a80c51b1a1b0c22f92d111ae44d424b839d01c2057e450842d0b26185c30e8136818b11542fd846d01d603141d793411142185c30e85d0824b021420d800327f617ec13d8eb3053a54ac09e834f0666087c11085f922260cac0f280c908aa1314a53938312c248a4154921f003d0326195846d283e0acc0cc858080d3000c03480c9067a021420d813d27f648cc0068bcb065a064c092413d84f617ec49981e70be50496006808508364fec60086c5175609ec2fd956317020d8c419923d01564d3a064c0850836000c9fd813c80d3106c042800327f60aac0dd80f68007021420d827b0bf60824042841b0bf6000c032c3850d16010c22a8064800703dc0348085083617ec13d800309d2164c35986910406003409e8d971a42311442c8455057a52f429988d70ce61e4c9d54069819204f46cb8d211b0a1a6c0818069010e0b347ea8d8d0f8e1f2c43394df1af6106c22b8aa1001901a6042813d1a4236140818d970d36000c62288590682106c13d85fb043e051c16088110f2e01a2064c17317b101a609e81ce8007106c0428069153209ec22a85fb0cf216fc1a780c903b63c6401286870d06003454584d30cea057c00180870249000e7d780f3084a196c7c58003210a100c7a3415f82be0274105884305ed057e10f822102be37cc45f417382e62ef20edc5fb09d2080c2c986b303e504967d7812480d3077c7d78085083609ec22a85fb120e07cc1018069010e04969f7812480d3021420d85fb04f6115448381f30a6e077c7d7800d0e860d3c199821f044203cc0af832f01560314530846f04521ccc0ed80690cb63e2c8244229810a106c101800d0d1e1aec8868bd91802093c5de41df88361154042827b0bf6241c0f981df040713a4352859283e71864299929c83bf02141a7841b0bf609ec22a890703be03840f982070406027435c82a50d0a1a0c114865301f207440c780ea81ef03dc5ec42298ce6082e6f982f884071d0426984d7104614cc32982a522da1a3c17881d083e7241c13d821d1086072c0e981910b92517c15988b283bf106c042890704f611542fd800d069e0884079832f065602ac17b82f30d76064488682b317b20ae45de41cf9b0a5204690419388da29140c9414b89d2299a006c00d0836052c0968d9882971b5c04241259b2e353c6c28faf03be3482006c12506be0214006877327f6198c414814a824b04941af8085001a073c6e98c031ae204f418280d10d15073e1af800d010a1d8c54584d1265604f40428763153226142fd81cf177a04dc30d8268824b04941af8085001a4fec3318615029705cc6a0412586be0034092835f027a03da092c8bb010903de1af800d010a05cc10540c1868620cc41a90ff0f924a1470493ed0242015404a808b07350216042812d0295021620d808501ee04949ef8773025a080c259834d03e603045ec8d8d1b0a043c368849a840703046a7412581ee021420d8655024903de096824b01ee353c6cb8bd90406366436289c70f55080e042841b0ec604448d48d8d1b0a08a405581c98c42097207bc24b17b2365c04283430836019c6cc84f705a20d343d587c721fe43ec94280ab01ee338c137835704ad03de87f928509ee04a402a90fb0e56021415581d7104e03dc27b92d10e92045435e829b0f7d054e13786250391021609680850297030464c4085810a04b40608d20810b021425e8085025a052c6c2900302061f2c433812d098635ec259838908f6117c6c6414b825a0302092c12d01823662042c12d010a092c64c4085825a02141258d20810b04b40a5824b010a2f646a78d9705d239da042c41b0296076409281531b2e34140428dd282a7054c1258203029502fe05f936884071eaca6e87c682a7106c0a581d908d5049620d814b03b2054c0928d9682a7106c0a581d908d6080c1858bd90616054a101c41b02960764235820302a62f6216fc32314d505460eb833f10ba2a3c94285ef02a202e405b894282a713dc52b872b03ae0cfc3d587c721fe43ec4139285052e0a5405c80b7057a1d14307860d02a62a3a15ec6c31ced080e20d81d908d61cac0eb82d1067e395c4538833106a43fc413956b052a528c94283a51c1202e405b80951399052e096814a83bf0a4c19a414b85be0cfc0a58faf0406077c6cb8d851b322f646a7869b02060a4c36282bd2866202a0efc20302963ebc0ef836907d62094542883528ba358a1f5cd71133a3702101c14b1f5e106c1018d971b0a353c149874d0669) (ReplayFast.packedGroup 6 0x2640c384c3174906ee051806106aa1dac0b380a303760182100d2cb162106ee3b58355151a04b4834817385121abc28840a380c245c40b980a2818313c444080c1110505ce25e81c527f6033c0b981bb096608049ef820b19ae50e467e420b89e237ac395833d09e22204441888f21fe1f24ab58cd119a6438c09590e527da04241fa4201a392342a0ddc4f127f633946f5888121fe06ec25993df2ab506ee78a84b325a905ce9fd8ba3175a0cf421e81c52a722ec2051c061097a01840b980a322e1030687f87c92a86438c09583f727d9028e27880a309661dcc9ef86550986155c2f3955b018206eca1c8599250e318a0ddcc7119f233c40dbc099030f10dc28340c19a0231a40dd8cd28147033c0c381b7018212cc05141bb81320f52064c88f1bd503069ef80c8814734046798c6913ae4f9441980a3018106de78a84b3036e03264278fd9111a043c06441b79d2e31a20c3c4f1037633920b9cba31d2e2e22061c4ab1751018603080c3030e04b453b877b09e20d142848881110643fc3e481b702e62c6410584e105ae388466c417389e2142444187c9110243ec87f8345046e05cc27082d71c424b4466d417389e205cc96889e4836f13c4284888121fe1dec033811110fa093a0c3c229036e04b40c38cff1a1a50e43f7837d19b1061e0db822909e21424440888721fe43ec3ca818705ae38849688d0b19b62c6c224829d2ada30a42d392910c8e179c3008345025602ac3db958b0b2e377c3de94610e81061e2788509110243fc0b98187049d06de11484f1025a142444090ff04aa0d143b3835500d2268413882d704022ad4a1e8e2105da50640db8c1a84ab13c4284888121fe04b44d08289049e070e1a289a128c6070c8e8424f89e22c2c9ad8c691c42318a114c4f10a06142444090ff0452093c6848d0d084e1fbc9428e090c021aec05587550f6e0ea461d8cd919de22741718443204a10440968eb4849f12ac096823789e2142444187c9110243fc247801502e64d8c3f792851c121aec02a87b719a2271409f8c62845312ac2788509110e1e5444187c909fe2684477812d0c02005414481a50f5631b4579898918ce1124048946b2336191c47680fd020202c405689310b4a31ba061cbaf01862ea42768229025a2b2421f850b11061f249a38b890c0e08da114c0c317522ebc1148237870e2ec2114cbad01862ea42768baf068a0d543b389a100d204b4564824f26b62e241388ab504022dd4a1e80910b4e423480981b311d9030e061812d02222b2400a8bb115062e22061cbaf01862ec427793630a122e8444090fb0f6e1aec3a440c3975a0d543b38de1025a18041278015147a17b45c440a389e243fc44e90e302564fbc4df810704a901860518061018612246738ce1045222044274229a1fe43ec71092d1199e019c67440c397462ebc5d484ed0a120e1c4468bb1107a019c7678ba080c3028c03084f1091e12ac08880c313ce339c67b8d0d0fde14248b28fd9110601543e4853921ca4fb407a887f020201ec4e540c389120444255834d09e2123c4e48cdf19d214249b191651fb222044418ccf00aa1f241e680c3027e31942fd81b184f60314110413f868605b40458121006e0e6a061c015045101862368ba3175e0d340888bb109de4d8c3f7842717421aec300829d05f214e41878b75256e49e49e0818f03221a9c00f813f00c20092051c0c3014613c40d88489046d09761878538846f0d342788ce719c2213c440888321fe43ec4328e2125a2333c674829d0ed20d6466f845f046e55b460e825d04ae02a49c08233858e08ca12ecce119be117c4cb42578f9210141fc81230636202211bc4f10375085621e824a819320f411b40a397462ebc5d480a3109e220c44687c9107a4fb41dc808716ea05f49f28b88814713b45d68ac901460c141878ba116ea0a74ab6935b1711030e06484f1018606c6a8e8ce48187140c06187810362033c278850911061f2444090ff042a279c673916508fe438a10ac50301861e040d884f10a12223441e88830f92220487f848f042a095c8b290e30772015487293ed1d9e03d4043803700f604540be87bf12da1e2212bc4f10a12220467493630fde333c35d875505f255bc6ef421589e254740ddc4cf18c906c62818015051612c40d840c3a79e13c4284888d107a030c6728d091d9e335a061c4ab279e08542788509111a20f444187c90186339c66c93e50a724fb46378303010e06ea061c4ab279e08542788509111a20f412e83b904ae3b3c60d8083870209cc90292bb1c16030c353808284bb12ac2788509110e1e5442b8cdf087a133c8b28c65015612c466e821b8b4a0e241e5839d0b4a255432385e70c020adca3093490dda174210ac4f10a12223441e8015046e45947ec8055020e085467293e518d90856446883d042a223441e8ecf110e1e543d8888310b61fe44e48cdf161a319421f8093015a17b410d81fb01be4a44019893084af3b3c11b421599ce4f9463740c988da123c2818ba3175e2eb41a6843d0a1a223441e83b916ea3b3c5d0829d279e4f043c093e517120b5c55a827302ba032499a8214830f0d440c34255806e1e2a127cac908922eb211bc237199d092e08787d282e705cc58d4237a7ca318a114cb0d087e4d5c632420ba68e31ba104c3871a49077e8d4834b03be))) (q (ReplayFast.packedGroup 6 0x1cea1c0caf125da2b8a1bed51915b90da6aa38c8486c70d0ca03816c848f0a741ab834d24a225bc0cb8247111618ec26c871a84770d6c2a0823b1ce90cd665d8c8d26c632e2196cc07179a4d8c602431b84823c22181d03d1d7e06e482b42a59f760a9474e83e503723ef2178d3f711050bae3b08556859b3b547c4907d059a3d22171d0d3217212547e942cd8f72424a160cfd1092a42da15ec1970f790ae699f81b5227637c41f3423f86ea08fc0d642b3868a38ca154c26103c60d2c2b842a59f720dcc7e3429b8ece46a214bc5a727a50a56227938285232f6c100c1a717bd03160628201042e06dc0628187025a00ac94695692ac24d6c5ca4217830e03140db8217025a5584015421797f204b416b82e5172906de06281b7025a061c00a821709660444124c4f12ac209241278b050fde4d8c35d87b715ed093e278822284932c1c111d3590f55085e09684b3022200540e28881110643ec3e4876f0f5613bc3a48b9b0d761b143db8b8c838b143421f955f0a1106de0c381b7018a071410b812d0029085e0969561042e55743a54217834e0b9458341c5830e06dcab084f1018a13fc1aa876711de04b43ad8601002a1bb40e293590e95071621e8deb110e1e5432285e7010506de0628187025a00540db81c5158e0b9456c41c5838a2e642aa8b9c838b10fc9ab82e5049d06de27f8355002a26843b388ef05121d6c373821709264f620d8c4ef034e2b649ad8b9882bf0d1497540e1a07e0dcc84340c5830e00cc06280e102be12241a686ad27f61dcc39d87c31729057e5eb84f1069a1ab49fd877323521cec2618c971b06179c0db8d7881c3031401980e1091201ac19e8e97172a469436b956881c303140198bd709e2364403584550a12220444190ff21f61f2409587ab0156325c0af81c9027a377c6c992ed051a3532062c4b3036212240c381b1006611b4062834d2ac22d148d987c901c2527a062c1c5018a0b5a07bc00b06f103168b280ab04f617ec07b834b08da1154062815f147608820e2c4f12ac2071408884f108da459428480ab1102220c3e4838d08aa1d542589363084e0ebc1d682490c023da414e83ef07e2239a0e2d35913ed06c601981b1022207141a6846d044603862fd827b018a03dc070822084470444a8e84ef1d2e2e720d8c03317ba044484f8bdf069a1fbc28493630d76220c5e287c90626538c19585fb03620b5a10dd5692a39071600a820d044500ce10d80331b1e12245fc4033843600cc0c38291091210f41729515192e07146c9429197ae10f4172953f172a0714ab4424f89de301a111cadd21e62e7210dc4b30065020e1a6918f0445011e2d2838904860f2c02983a68067061c8b88033008e12246c78d9109e2459428480ab110e1e5404188b10bce10f42679291192e077c62140838a12221c3ca8d8f034e364c6c88503087a133c64b808318864a4489185e70c0213142278971041751e441185d081e31754854404780661224019818722e2082c6cd8a5f09e2140c8b28509016e220444190ff21f61f2425584b10f56361c6be8c9b023e10dc1c4804704361e046ce90a514f203c47cf421b9afa366c9e780831aa229142ea8c4702f616ac815420b806645c40c384ab09e214240d388830f9212c41058d9f1b12527c6bf93cf0106011c1c48d53148a17541e88c48823f025c080811e841712ac8b280ab1fb212c421e84f10a1222143c988870f2a215c4418881016e01540d385030416362c6bb84cf279e169464a8647010608bc52285d5203a40bc43d9034841712c43e484ab04161e041c68d81008e0e24aa890a484174f3c25884ab0b3e082c0418047148a17540e0821b147e30fc6a483070b4e05ec083935f071640aa105c4fd0f92188c2d286490c8e179c300838907960e74a3091f32692551417586b50dc906ee2d284430c9100ce0198bf903762f5a019c0330376082c1068c06841730149e78bcd1d9e20ec434850d086e12c45f341bf867a26ba0decbf510e2177a0ddc33d0011056e74b8b988067061c8b884ab17ba25045ed8bd5034e2f7c9e78bc5037607c421e850d1102221c44281c10fe61e543c9808316f62de42d3817b26be06f40df89730b3e1e1401987df02b506ee5ed82e5171d061e0c380a3173e06ec1058cc1049e0a540968290852b181c1bd8ccd287232fa148c0a316122e7c2788cc9089237ac44090ff0146082c6608b9f049e388465f8351030e06ec12d8c19012223b403684c3198509a620782558bd621da127c187014612cc6624237887a54fa0ddc0a3046e330463081bb025a2c2211bc0a318c2028c25a8b9e845313c40608508830f061c051820b025a3302105c0a309122e7a0c3c0a319962e7c58481bb18c20b5c0c38cc1109e220444390ff21f61e547108cbf06a24b4466680a316121d9c30387bb199210fc60c92910b4e179c32393150c02134447741878146061c58441bb814655545cf41878dea2e7a051c061014606ec0c393fb041608a4096850322ca109c055860113aa38c4411422989de2eb42598deb17524f7c44094691741082e5d884b3025a34049ef87350496336a100c12d05ad061e0c3812d112e12cc9ef85e7098608a41058200845313c41058af3036e2c3a105c4f1087e1f4c28588830f924d1c4f2810f18c5061e5c48bb1112e4b2c27785e7174e) (q (ReplayFast.packedGroup 6 0x48404a808b025704ac094805501ea04143da8783142e043c52740ef990a3f7c64b40bf84ce04b435b91a91162376c16782cb23821e0419482a1053e05942a0894d017e24d206ec4ab007d02b601f8503001601769658134801700fc35b800b059e376c16591c106520a8414f81650a8a10bca04405b9fbe3552023cc9b190a085464b403f857a00fc0238b9d06b641a401f82bd008e2e745cc81e9173603bc5c7805b172a213c446883d1d9e0ee45c68e1f16e5016e9e781991719011e023819f057a00fc0238b9b26c60e1c5c6805b1729011e15e803f1732011c9ef8b8d0fde1b442598b94808f13bc15e803f069a2e6c2849363110a2e343c992b70d220d5c06e925b052e2dca01fc4f1057a00fc02384b327be195411f86bb0a12220487f90fb0b5a32c47108c90808f00fc15e94a909e2142444090ff008e24ac033951d0369011e2788509111a20f444187c9110243fc15594a9069a02b4074833d22ca438c87293ed1186011c02a80f5006e01ec02e824119220e1c64740e9993a327c1c38c96815b13c4284888d107a220c3e4888121fe0aaca54848f00b602b419e916521c643949f688c3008e015407a803700f60172056c35d193900fe2788509111a20f4451803f27be07a427885091106216c44090ff057a04ec0748c85192232344c98c87191204b444b87ef084e3824942810915ee02442f386cd0d9e180c0868449015a0e2c20740e9a1fe38846588c97113a04b43bb80a501d200aa09dc4b3007f13c4a8e803e80bb04543df8789027626e414389b2808f0cf4446883d1d9e223c65e403f89e2142444082bd02fe00fc023829d06ae4bd464f812d0605011e0239553193d011e096835300160acc1328431031a3f7c648403f857a13c4284888102fe091c01f835d057a05fc2788509110200fc19a848f048e22143c9888710ae220c3e490ff069a140c0968353001602940d28265031a32a44dc8c91160e10f408f870f28d61f4c09580fd021602b43c48849008e017416485a51122329449883a91d1901763718f56808f1b2416d805d008e3d0479f83d9194900fe1a6829d06ae037497a8c17007e327a123cc9d197a04b41a9800b04ca06320bfc4f10a1222143c98883057a0d341ad80ef1936325464e817f192e26d422f8c85053a4adc70f92790d22303c1d385a704ae1c2405486bb048e0bd20bfc503057a326c21e9155279e32147ec84f10a12220487f812b11061f2464a88850f26221c42b885b07321aec0838055023e26640bf84b1192505fe2d2824307121c44183817f07da023420442bd857a093c16183110966195418d4311a7620c4402d831baad2088a02dc34d256e1a9c14e927923a24b5c1ab80dd0016016c137815911150c461888c09275e2f42161d4a92762427c11142bd857a0b0c0f484b304350b0e15e824f03d212ccab4935b054a2f6c0968ad8857b3a5c12782bd05860c46277822286070d5c06e800a85870b0c60342cd97ba04b456d42c397be04b41be887915b90af607782b997b60a9621e914884830a741ab92b724b60af4179419f833e08fe1a687730d5a1cf4269873b0e5246fc4ab423d9baa317c18294c71ae9063687d90ff27ce26a40f5818d026e470211cc4f1099d06b62788509110243fc0d68d5481df1d9c07741e986b61d84356920905d61a8c268875d25b215020f0c3111da106d65168c96835b38842598d9281df04b4159800a81bb0624a0f40bb9c121e2c94240498f16459201fc353053a4b5c95b91d1084649e4353803f06e6419c1e8403fa67e05640f0400b83d2002c281813506a6012425591a9053622c435b84e90976376c1f786f92ad2486c21885e70596470424685d506620a842b484d909be253405585450636454c21484350a1a220487f90fb01763af401f8b311c422b4201fc50d110e1e543d883810c9203740dc803e8177175475e89f88093140c09a800b047201242ce85d529360f941ee84b11efa46dc05d8373259e118498a40bb801607a405d956906a60d341ba901b04a610c48e0869107c2142444188850f921e4c3898709060e1b0c4094049801607a42818135047202ec1a9834d01de1314024837320ce06b411f823d2276090415093d12691012628180ef098a002c0f48135047202ec1a9834d06ea4cfc0da913b1be20a94aaf8509110201243aa80cc854b002c2818135047203bc0f480bb054a0e04278832c854b002c1a9834d06ea11246f183a501c103be00581e90a0604d411c80bb06a60d3411383b509621be4152837320ce06b411f823d22760904a30842d0e7a4c5421a82c30bce03bc28682cd110e23f43ca90d305c619244a842a58df2140c09a8375057210c421a83d9054a0c0c24a8ec887034d6c19a40bb86a60d344d08767017652740d6423983d208e40b185091102220c87d87c907ae0e049ad8c1725da3032164c6bb0e121a448e082c905424f4489443d787d6305218dc34d1dea520c9288e908473140c95340bb848208e418d80bb1ce907a60058503053a0d348e8851d1be20a7496b834d27fa1a9c93c91d106ae04d492d91f90846165c44584d709ba05641eb875906e61ef470a8df51cc639e483384b12359046608c81e88017140c8af9171001651621f7c48b27d50fae9a38aee87a308f40d643a7909e117c80343a5904241621cdc66d0cca) (ReplayFast.packedGroup 6 0xae63bd856707250ace081820c81170264081808a854311140f7429f9596019c56d429783ae0b4a143cbeb14de2f9a140cacb15062f0a124c24f1595088e111884e848301b42d483ce847307449ea842a84475174441421b825a0022106c4f105e214220f9d3e7242d076621e89dd1bd5016e02d8d92811710dc1c4808b1106141426484c706ed022e42d88650999011e2768f7a8013011c055916500122e3c124808b109e056a0e4cd1f1fbe343a05fcd8b00ce367a00bc1872902337a004c33d008e02ac966800904823a5c0e480171736019c5c981d9095602fa00bc2410392185400b8b8d139e2e4a0e4c20d173900a65df8bc30052061a074c43f0275025652893a0808f140c09a80950392011a04ac09503e6427c10d8223095603a210dc4bd03e508561c3815b89562f5a04ac04703920252094c4ef086e467a04ac1f30956086a023c15b042a13c402382231935011e04a821509e2056c0f9800b0472266463a8c65087a37ac1a0919b110602e405b87c90246048404b80fb123e266421e919b016e02e4007920f09e237ac44187c9001631d425e949f110243fc09488850f26221c3ca88570382011c168811502da12ec311416d92aa169420283cb092a0e7c4938708812b0854278815b0a12220c3e480950f56326a04ac095042a13c428488850f26220c3e4815b03e6002c1528c750502527c0238399144a1aec0b68c0e808f12ac0234281a65e38f4023416d8b4e0c343884095842a13c428488830f92220487f822702b6033c005838d1c124a1404a8999132231d204ac88121fe382444187c90686551c0b6809501ea08fe87f872b15be02ea10ac21502b71224004c15b001608fc19c800883d312ac5fc41bb83d206ea133cd1b1a3e128c693424980160922123c4b317ad01c64b58070837b550c0818bf1037a2e9a0f9c00b03e60924278850911061f241234249976a2f540da80670f922f7444184b3109e2f5a123c7ab192a520463a421585722e3a0f9c48903e609040e4821510e2142444687d10f562e4a10ad48100ce1f24441884f11362ff42598c0883e7122412081f3109e143410a94810f9220d49f2843d17310906005823f9d2e2e2a10acbf117da110c2588be083e7220c44687c9107a52049f28b9283d34b942e383d28387069c05d41bb850203ca0dad48117a9067e590934718ed05fe2d28909056a1c220b2c43f160d05060058b07190604ee47a850a825712ec5a940ef88925532056c3010d962422033d4810f92220c507892480bb07cc08884c4801b099c2e68537001900fe3c38adc80170aac01f805d00ce002c06284ed0a12022e441888d0f9220f49f294e2807f04b4005803f01160d141aa83150ed60d5435192090caa0bac26882890d5e0502045c067055600fc00580c509da028c28488830f920df40cf81b080bb0aac00580670386140c09a8067158e00fc281808b173a1dac56386ad00ba225c5c98091014a130c7da8aaa8117019c01f800b014615540cf8b9880cf0aac00580c501160aac005803f018a3f6408780670caa08fc9ef86bb0fde3242033c2ab001603142768509110243fc7ec810f00ce00fc9ef848f191a47240da4067825a04ec01f82ab0016028c06295611fb2043c9ef8af6807f02b401f88b10bce0aac3b480670016031427685091102221c44690fb0f2a20f440e80ef27ca2f745ef81f309762f6c0dd8bd2815b0aac01f876900ce002c062848f017e02b2077c2ab0016019c01f8769018a13b4284888121f6207444187c9053604b41be4067855600fc03387690016028c23980c509da123c8b285091fb202dc4408883111a043c87f87c9107a03bc9f2836902da025409540ef807e05fc3b480ee80cf04b40b2403f8556002c0628067109e220c3e4803f0f560aac00581c3818a13b4096951d171d019e033813b8556002c04580c480cf0aac005803f018a13b424780ef0386019c096813a83870aac01f800b018a123c077829d01463f640849165017202dc276812d02760d6417b86bb0386547464e41c389da547442788870f2a220c3e488811332326c64a819990da13b422f8497087a047c0e087890f2221244b9859f0a52473c349818d87120e9a09dd51d01d103be155800b018a13b4247812d2a3a03ba01fc2ab00160314276813b007e019c0bf884f11061f241be838717364d6c56d417f827600fc03382ab0016031405181652ac212245a28387168d00fe09d82ab00160314247803f109e220444190fb0f9220741be9505268e02fc9468b8e807f0aac00580c509da028c01f8165109e3f64446810f107a4f94755416582764a340058249014504ee281813502760aac00580c5091e562c3db81650b2e1ef49fe41659342070c144413b8556002c06284ed014604ec0d8884f11061f241be816526b654120b2c34d0556002c062848f158e02fc5cc8b8f08920d543b3928909261804549873a827700fc045cfc3109d00feab08fd9021e2bda005c03f097a00fc3b4808b001612ac74b80be81bb14c45e440bf972a496427685388017022c01f800b025a2e3c09680cf059a140c3b484ab178a2f5c365884f0586221405f8bdb09761e4c5bc890917a502b63b48b9b171e2e3414d93631739022e244803f0ed202b4096803f01ba03bc278850911061f2444090ff09e211cc15583430246))))) (q (q (q (ReplayFast.packedGroup 6 0x20940428bbe81d704b400380eb0fc604a46cf91bb181104a600380090a061e0407587e3069e14344418887111a1f243ca883d114636744aa85e70e7e1cec27486911406362c05f818d006503ae00380cf00ca10dc07581872a2a366c2448c0481d713bc28588830f9222041a080eb1296414401b80fb015a54446cd40eb980a2f742918bae80cb13bc00380cf0a12220444190fb0f9201947ec916525a2031407581870912044e0d38d2281d743ec87f872b0682252c8288adf00f600dc07d82a080cb13bc284888d107a220487d8065104a3d9410b802880cb2f6c0d38ba2800f002400385fb00c9038e5e980e3178d001e09680eb0012001c6c08beb1b6e13c422a81131a6204f412e8c52822713c419e80670616011c6d38df91b5613a4055844b0b25001e0758009019e11540898be919de29fc6bf8007067a3144917813d03b6439469781031b49044e1c380c502260a1c2448d1a82270e1c0628287176d03e64af8387067a13bc395830b104a4fbc4df927b1bf220cc046809701f601544528adf139503ae004827b08aa044c0f1862502a6031c998842d23560ca445983af01e603e40754113825a00242fd812902260afc15482af18110aa624482a8857f140c15f8d24855313bc140d51d17b9044e09480090bf60d3c22a85030552044c27891650a1202ac44187c90502349c15fc17f11621312140c27b090a4fb2089c00902260a02154c455001209ec27784270a120e1c3008887018a154442b859d03064594055951d085a347c1ce84ab086e0f2c1c48d1c830713bc284888d107a220c3e487ef0d764d8c004827b176a2ecc9f683b9010e2ddc110832b030504a6004845504f60aa40948c091b3e0abe21b91ba8253002413d8455055204a48d9872b068200242fd834f08aa09ec3e4894b20a2021c110821f03aa30dc3fa82af086e4202094c34102522f72154c0cf050e0aa42788509057b459415bc88301561f24242894a85532f7c0898824850f0d0439584ef0a122204441888d21fe43ec3e4883d12964144412803701f60a1c9428e092ad601ec150ca790f150a1e0da92d102b50a065ef8bc3077204f45c3421b869e17ec4c28763039a1cec33a867909a2157c30d85c9026e0094974868306561d6a02cc45504f61894063805906ae086c2e4855083770d5c10d92e502ba06ea137c5fb0295093e13d818b869e17ec3b9872303161cea0b4c35902d20c4a121c34f09d20c7c50d834f057d05a62ad82b7058d0006130835b036249d40b4893d0bce17f418b8001222108fe1a2842283b709d40ed423986862a3a10dc26f11f506de24789d883630274154417f891e06da034c32700d1045e08b88ac82cb061c66340c58556031204dc09b0589050621c824281bf0d3ca6b4073865e253a01fc5e10ead002601f800900e6002c96584e91206086c0d884f1028205fc21a82390ef6214c25387cf04da059406f42398016422c1f084a702cb0e1c0b2417f807e086c004807309d2240c0d884f102824b2c00584ab02fe05960b28c7a82ff13c428588830f92220487d814100163ac40bf93a1190106c60058b8b173a23e4563417f960e4b4458241638d8605fa056d515047d00fe1278073097600fc004928d043602b45688a8317d502b60568009007e09fc10d807306921dec2748375014a026421b873d262a3d64245865f047102b6005821b015a086c01f800900160d243bd950f014a026421b8f1d02922b140b19356815b2f0c5db82bd159500fe03984bb007e00242908072807f0024039821b050e0b0c22192cb0542143444187c90592220487d803f25da02b414088b503610b26277837c8363086c14382c3007e06c43c38ac885872b6460382bd888a2482143c28715a10a0610d800900e6002c965834909d21754977828105424c5c562816326b50a8660484ef0f0e2b6a120c4ab0a121434276844317c502b63c38acc8117110c27688c7015901ce039808b1726086c57e84f1001603a463c41c389e2142444090ff0385037e582956118dd022e06f821b011601cc124800900162bd43099561030d067e21f935482cb23e4015414182ca050206fc08b09e21194039808b0436037c27880090016320463f8af50a1211244c788811106221c0c387c910ae0b246419363291e3ac463982a118f64c8c4288c0b0482067a150d0ff1c120e7424a875518f5037e039808b0492037a120c44904810a7e224935484930d0415940df80121ddc1a484f1001631fc0968af50892263c2858187110e38cc3d8950f18162bd405280911e3a037c0d98f48811701cc0058b8b011609240338b9a849300240968ac70efe002c5c594810f92220c0528091140e10fc4f68b90811701cc5cc807300162e2c004821b158e1124a4080670f922e6c441884f0a162e542778e9f173901ce00580090436022c1278ad3268e1f24441807317e22ee447c928d17e907be1f88eb481170a7c10d808b03de0a84124429f85860a7a124c0090ef6002c15e84f126b6092215ec0a500162b2c047844d087e3d620f7c2cd057a002c16781ef0542019c60241ef83de0b32167c1ef2aaa2efa0f7c44903dd0b3610d829f0542002c124429f857a086c005829e85930eac00442bd8986022e10d800b01160af4161c43f03dd0af65688b2105430d0c159408b84360a84005808b0491) (q (ReplayFast.packedGroup 6 0x1c3417385a10d2a04e2030c8a3174501260198007001209ec22b821a806704b403080070a061e040198049030e01c406284890226349a038c187076a033c1c3884f22ca3f64441888d017202dc08487c9107a228c5368d271b3a46a42278d8b087a047c0388eee809300cc024808b018602fc2558d928187018401980490116019c00380c3034e03ae0788d86818733842538cde8093001c06e8387097602fa019c0610092061c07280c3006503965df8bb5037e2f0a061c049046a030a06ec341008d0126033806101ba012407281a703d22fc2072cbfd09562fd206ec341070e011c5ef4061825a0184278800708ae00241da80dd01ee039469385090412099c44040e58912018206ec061000e115c004827b00ce032406e80bf070e12c46c140dd8bf613a410185930d6618642998ec481930c2c4d14061825a00242fd834f000e018407b81831785030e5ef8bb5070e0312030c00700ce01845ef821517a90186004806706820aac18593ef008e021c03284ab00c203745fe406589622fb2030c5fb04f6087c14a834f08ae080c0ed8469248a529c0b5404981862e9a003c009000e4b1c024405d89e20392024c04900ba01940308db3087a46ec0968d7e80c304b4032805d0092001c0048061030e122451f8d7d1a3600cc7ef884f22ca3f646a488811106221c05c80b702120d6412187c90f2a0c4c6bb86bb0331018602e8049000e002403380c91aee090c6a48fdf00c1032602e808b868213c47bd4061895635e202ec12d00922fa402e804900c22edc5e982350065018602e806705560124003800900c234445e9806706820d9441d886917ce09045f0406184862f8202ec04917d2012400380090a0607342748be100ce01745db4049800e0024963812d000e0024024806500c2022c15580331fb2043c24481691aa5022e03084f100ca012400380090116366c6928443141a142c6c4888121fe090c6a98e2109563642045c48900c301940248061055600cc276828080c301245ee806500920cf46028bc10886467caa184ed02062fec2558bf28093019402482ab006605fc030884f110e1e5442b80070012140c0648fdf0912032c22185a50116285c4aa85e71162352c51080f90795032e0b48d508193213c446883d110a1e4c00488a317b616940648bc50d962424384819316f10326281808b8ed21312024c065000e00241a780c9011613c42848887110a215c3ca8793091201246918d0f0392110c2d287d31446459434880ab12aa179c3a0873b09a613a468e838907960e74065946080930194064808b091213c428488850f26221c3ca885711061f244408009069e033c033894b20a200dc07d81150886169402491651fb201ec05c80eb0602288c38886910d2a1a643648129148e07044a1412989d21d042f3895481d701ec07d8037142e247c00781c101d501264e480490fa504560338d511b0e3f7c078c4ab1b1d022e0648065140e220c44687c9107a228c5da8bdb14122f14045815a819300241a78065000e032427885091106221c43288570f2a122407881871a4627d422185a5048634744aa83890bce0f2c1ce80f91a3e1b6475680cb08ba134c0fe847881f3459405b80b91fb213c428488870f2a220c3e48881021212540cc40f189e214244428793110e1e5442b88830f922204168800900ce252c828803701f6090c6c38cdf148e110c04681c123363f6405c891f001e03ae0b6818481c7123c08a40c98012001c03280c9176a019c1218bd481930cf40648bbf08864672064c0070012019c1218bf108864d32032c007001b1b5c0044007825a00240328261001a001c2818781019236046db8beb01c627fc4d183051ac1038e6da8db70baa4c2c62940c9800e0034004806509de038c6bf8db317d20cf446580c91abd038e003800d0012019411380cf01d6038c07880f90d8a10f4a4740f99a92287c114843d070e1fb43628d5709563562078c00901c6078c1308357087a03b2071c8cb01c503ae0048d7d17ce0cf42988d5d010a03aa032c12d001a01946c0833d06ce550c41d8869109e03146d584ab13790196006800709de01946778d7f0bbe36ca075cd7d01f234b2006c12d001a001c0758d9f1baa302419e84432a2103ae00385030f02003400480eb04c204a422185a5027a14344408883110a223487f87c90f2620f40a9817d1d9e1f4c7108a231b261a440f18261069e0e0c39e84e91406362c12c838901e105f66aa93ed077220940438c3d02fa34620a9c0eb1196002209ec00917be1434446883d07723b3c5c389ff17a104a66ce8c0722ca13c40558539061e08f2006c12d001903b6277856e811313bc0f9400d89de00240758227000e033c00680890886142c4408883111a43fc3e4883d015a523c6fe80ed113a230c87d800904c243fc4d48dfd2a421d54255913b1b12096408dd4811a4903b67048d53146a1e82056d54d17b9022600484ef1b36301419e85091102223c6fe8d72801b03ac0038129088616942778505111a20f444090fb21fe07b400385030f02002406788cb0112382400690c301da3bcc7d68f5b0062046c07a80ac801b1754531800c81132f1441287ef01123d945d9887304b22de2094c4ef00121424446883d110243ec9b18227019e04a46fe92d1146235446b5822909563592094cbdb065a) (ReplayFast.packedGroup 6 0x1e0db8d9f0d963552000c12d0002130c0048017119600041308049258e0034003801f003206b40008009002e001c13081e3030203b200cc00709e200340048001002e0984024801f0a16220c3e488cb258e006411380cf140601345068d0f1fbe12cc68f404d91061f2444090ff148e34744a5905101f6025c05d40178002130c00b4033a1fe43ec146928515124c3200bc0170032003400384f1000200241a78171049e362c3f18a0d1a4e05fc35692b700b5005e00680010012093c00f84b3002d007e21e84371af9005e0048001049e0064006800709e2033c2858881110643fc87d87c91c12005c00f803303ce363a019c00709e2142c44187c90fda1aec0068001006611546c394811a461ab4265403389e2142c8cd87e7110202ac30095570519007e278850b11061f2444090fb261e061c4e48ce120a2252c08480ff038500362448007801200040b88009001a09ec0038bdb04c208045d14007801200040b8833d00120034130827b06ce20ec4348019037a001c42780c4801b002400692c7003e427c5ef800100922f6c0638033089e03cc0438deb1102220c87d87c912962ed4465804d212900ce00f8009001a4b1c84f800117a613e444090fb11962314123401f803e00640048001001a01249638033099213bc4388c0717d6281c44187c910b64fb4a4082e1010e4e245e14033801a00240008049006654fa024c0c703c611549988625037500e66f58bbe803f130c000400d803e2e8c004800102e22f7c0c5800c803f006400f8009000205c4a8e84ed018a06f40034033886e10f45f3401f8012093c0004019897a0002006c1a717b5001e0728186800304b4004800d258e016400f8009001a09841a780330002001c2818781089e031c0798087013a00e40248ab5009a006498886310c5604dc7b8873a809301740248d2507aa351a024c94b0f9220d455d804880bb354c8e48d7280730d3c274873f0e7a17f42fa86a514e200e2019c12d001200349638009001a078c130834f000e140c0198071003e1e0402c805d03622ad4466804d089e031c0799311003218c43158545236e127c09b83e709a6084c347405d8002001c02391c90962072202cc001001200344748250808f3514691895f1a2d00ce004800d04c200040038067019200cc00f8d87089e022a019c007001200341a7850309d201643c0873f0e7a17f42fa86a50b96113c0638a70800304b4004800d258e00046048033003e3012019c001087a02b2000c009001a011c0198bb50002021484f8bdf26c22f12019c009001a4b1c19e80470012003400388cb00ba00cc0268b7880bb2f0c2988bb2808f011c038806717a901660f1826108ae0e14101826f02c217240a28550808f0024006830b000e00ce130844f018e0344079401f8012003402c8006801b04b4023800d003e367c02e8d9b0066001c22784f1001237ac21e88811106466c87f87c9015625c42588d911c42354c12182330236362200fc05d001a011c6cd81a7003d01760968009000e0034023805d01ee349202ec047000e00cc00684bb00930d041598d88808f1224019401f8066003400f8d092392011a00fc00d003e011e0968ce6803f002413d8187000e026c019800d13460c2417e8c2719b217240e893a3031e187c00f846919ed00ce096800d17ba00cc11a80c4806700340038bdd1782550c08184bb17e50036096804909e200cc0038009001a03147ef884f22ca221c0558795008e09ec139951d089e25c400480cb046630cc21e9123252218042f3820a808f012400680c5008e061c7ec810922ca02dc05c80ab1fbe0024003844f006603cc36b80c5109e220c3e4808727da02ac4b888870f2a216c44081870012032c25d8233142e352c21e81c10332047c35f86c70f1e0e2c134400d800e0124023818700660024006827b00ba13c40048fdf109e45947ec951d1a1e22044418887017202dc08489f51a46090c3e487951a3a10f40e08199023e167c4b986bf12850036003800d00bb12242588d1e801b0034003844f09e20ed4004848f1fbe213c8b28fd91106221c05580b9016e04243e4879501e6021c9f689f51a46072421e82431a3a117c08f80650f1224c440f81e0809304b400380470012012413d827300ba0024276884f046a220c4438885176a2f6c5bd87950f260d2c2d3843d2522179c4588bd508be095c1d38691256e2f145bc86cb0e210126003844f008e0024019804900c22ed45ed834b018a13b44278883110e1e5421e84bb17aa117c0328b7b1c16481410c85bb0d4e26ec04140658b4e4a4482c825707c6413a030c23500bb03142588bba808f04b4004803300c2001c02e806504e609ec03384f100e2011c6208a471b0e169c186843d1bd6466c4408883110e221405c80b703821f243ca879320a2167c48f89270e25011e0338341008e12c48e48dba80cb001c22780670012032436b806501d6022e278843d1bd60adc8cd4065857a213a02ec05d025a019202ec4f10682033c185805d24f603749f7807b00aa550c25880bd01fe03ec4eb89de80cb019c0048cdf095633847ef8243199d0186096800700ce018403280718976001a030c067006601241a08009109e22044418885111a20543e48793107a252c82880ff01f601840238bdb17aa090c04681c1178a0c0414986cb0e22))) (q (ReplayFast.packedGroup 6 0x43ec41e88cf2a022cba024c01f005201240048069069e078c42788830f92252c043809711f212f4004801f00d2213c44187c91296021c345888103c60d3c1ab84e9009a140c3c0873d0e7e1a944dd819712f22b3c8fd8ada80bb065c35589e9232d00a60248083009a01a4276884f110622343e4883d00524b2c9d0805d15b900a6026802915764e9459d4083803e0024034834f03c6213c44187c91296021c041809784be44c4199868d0bea06bc01281970c62175a041c01f001201a442788830f92252c043868b2742020a045d32d21b6433a024c04909de1424446883d2a020124277850911061f24045809b012b0d2400f83530012097c9bb801f0012078c277850911020d4c12f93e711f20332045d171009213bc28488830f92220400f800904be3f7447c816e809301a402484ed01d10216026843f04963462041c04d168e2b740d083392a2101a6000808a805301340008029168d0126026822316b900a602680012a3e067c4a5401f8002002404182d700d200a41c3801f009212f41c388f92a562f02024c02900d2002404182d7070e007c042884f27f6002404a877f0091025604a93ad17690256441888d0f9220f4a8081b4810b00a4034800901060b5c1c3801f009a07149d6834f11022f7487d82790ef6484440e401f85ae2b6c9fd89ef0ee62b2c569801f1531020e16b80690052013456e85fb09da013421f93ad0122142c5ef888312fe1deca0187c917ea1a447ea8e1117860e241bc8bea80d3020c014806901160254042897f001102564f78008810b01340c38095010a1bd41c38ce6810b013437a8ce880d30024041802905ae25fc4f7952b010a025c05a910d0d861bd4034409785ae25fc4f7952b010a0e1c595892d16890216042804d168e2cb406e8b70812b2c6c58c91fb1619020e014850300120b5c0419561014602541c38097030e092467b4095830e01341248cf8810700a400482d70a06020c04a93fb012f1dcc0248134812b0e1ca1c84f1167202743f78b2b0d761edca8e8b44810700242fd834f05ae01345ae884f049222347ec8b2d107a043c9fd8b3b16e2284457883b9168e09e43bd921080530254014809701062fe40268c07017a10fc3f686d1179a1da447c8bbe812b025c041802917e201346038bf9070e301405e843f0fda1b445e684ef141a4f7c5df4029812a00a40454095809a020cab480bd012e02b404a8deb110e22343ca883d00121124026876903be22c45e88b870bce201c9488bdf25963022056c555018502560268095178500a604b804d017a020cab48deb110243ec44187c90052028c2aa8bf512c6002c1a588870f2a1ec422493ad012251ac14880db016602bc0568c0927ba1ab43bb889706520b2c1088374815b1f2408f89730b3e02b2014c04d274200a205ec08b012e0134aaf8ad9159202fc56e4097812e028c0628085017a025c062804d16de50e459b829d122e028c005834b070e031c3588b59109e117c44187ef084e45947ec88650d9a1b3c30680b9016e04241c5898b08f102f604b80a3131e028c0d380bd018a01343b48b3b0342092a05ec0c5014613c405e80bf8e3e4b0205ec04d16ba01340d080c501463f640878b3b0212459405b80b9109e221c3ca88830f922204491800b237602fcac587b70d76165c0cc80c70eee1b6c5094097812e558405e80c391f2061a05ec18709e2013404a8d0a812f020c01584f1009a030c58d88f1162e22e43958deb23361fb43f388810d9a1b3c30190ff1c120434084849123e20fb405e87a90f1224342f5838f012e0762061c0c3018e032405f92cb0196069c594824916b1032e965804d165a09245ae40c989e203240d3892d165103260268b2d03422602063c04d16e2069c5b640c3810600ac02680c3163622e475840c3810600ac026884f070e45947ec88811106221c4428b2d124606845b780b9016e07043e488570f2a1e4c1a0820d0246092448f8b5d02da04aa05fc04d168e2d0c0d38b0c80d301a45a240bb8696046414e91d125ae2aa201cc949007102b60e087c901fa1e3c0cc86bf10ed027607389f081374e84039404d800201348b84083802a0022039c9e3167d01a6ab08bdc809b00040268009002a097c1a394b9073218cc2eb808100e6251a026c001013601341aa8767030e00243dd82d7002a240c28092f90c4e13a43ad86010d7601a44278881110e43fc3ca8083013a2b2c5e08b77087e448a04ec84f110e1e5444187c9110243fc4e891651fb22c8c59588f7017202dc084819881070134946809d177d01a63b383550a021d6c97c862d00d20d240418889040a268204ec2d7009a061c9468e2113a22cdc1638b28809b013404dc17100110136000804d01170b5c004404d89da0d043b3928d06aa022c48192f909d21804026809b1bd6220c3e494810a9e2b4a026c4ed117204ec026409b89da263c2848249054a10f44438b5b15fa1e543dd912315cd022e276928d120613a428488830f92252ca40809116b1021627681fe80e30d540b34067829208940fc85e7063a50dca01406582863872024ca990d421c8c2fd827900920cac06f853300b501860f28b7080bb2dc41748b3a80b709fc9ca4059a1d6252a026cb1908c62c42024c34704f20dd200fc69113a5006619c8360802f0a741a682ef0d6a5002006c1d70471) (q (ReplayFast.packedGroup 6 0x3b843a841cf91fe073c1e283b71dc5073e76d83bf2135072609781a195b2068409881c903422d0c0e78b6f03b62db418591fb1efe00ac2528b5883b713040d041cf834207840d08b430392073c5b6846309722d620e7c1a10392164454d8b36839307240ed8b6f039e2db4023891712be2cdc0f28aed061e230c16c88330d7643fc87d928527de26fc92d803700f629e458b41e59d2e2c0c02381db16de073c5b6895f2ade2cda0edc1a1008e076c0e78b6d069a1adc4858b59166e26d40f0c4af0055077e3e089ba83b7068402381d989ce26b20e8c4e71349073e02392e3034107265a181310341069e03d894282df05bc0928777018105be3be87751b35051e35d86c3294a10c2054c0f702920432033c18705fe0432019c03304da043c0e48033015209ac136806701ba051c0d882ff060e045c83180cc828f0d248e88117061a03343bb814c81530dcc054826d029902a613580dd028e02a4033834523a20b2c35686b50d6e06041b9834504d609b40d0816f015e00e411d928b005505be3a180cd037e169c84b8a192119051e135825f04da179c0b7406784da043c12f806725ee09b4135816f00ce09ac08b825f1f224bdc1b990911f620ad486c4067807609ac12f80fd04da06840a388168067000c03381a7006602b40e4928d0511019e1b9827704f200d40d64033839207c40198003051100ce019837306de072414181ad011e06b401d8165067e019ca6887fc80cf06b401d8165067e153c01d8165067e03bc0a481f9063a179c3e5880f00ce040c0b881cf05761a4439d41cf80760594077830d097a031a033c7cb101e00ec0b2833f00ce03ba019c1a3039e032c13c81a7039203bc14181ad007605940a4837306de543c3f890170126066433281fb00661fda0e7c3730c6e00d409681ac839b11042bc41c984ca09fc13e8131021e06b20e2c0b5072e49520b7cdef01fa17b40d0410f86e600d2042c16d0d8a05ba041c99d095605fa000c00102b5020620884e4808f2efc0428081021e011c2578d36808f02140e28083021e130402341c589ea020c59480851a4607149d387d4838b020c5948e6f14850006000822a8387000423341c1800221320dfc001142906f60008e92829b00040a64035800200d20ddc0011edd06de0008d68836b000448741b180022cd20d6c0011629069e0008c6a834700045d541a180022d9a0cfc001155906660008cd48327000468a418d8002356a0c5c0011a9d061e0008d6e830b00046b84183800236820c0c00116ad05fe0008bee82fb00046b14171800233d20b7c0011b7d05b60008dc082d700046d4416980022fda0b3c0011b8905860008dc882b700045f2415380022f2a0a2c001177904f60008bd882770004600413980022ffa095c00115ad04a60008d7a824b00046ca411b8002281208cc00118f9045e0008b26822b000469a411380023482087c0011a7904360008d3e821300046a040fd80022c0207dc001191503e60008b9681ef000465a40f1800230aa077c001184503b60008c1281d700045c040e9800230e2073c001188903960008c5c81bb000457540db8002313a068c00118b503360008b688197000468140c98002338a063c0011a0903160008dbc818700046b640c18002373a05fc0011b3102f60008c02817700046e840b38002374a057c00116d502b60008d068147000465b409d800236c204dc0011b5d025e0008b4c812b0004695408b800233b2044c0011945021600081311a7902060008d3d01021dd46a14083800204bc69e4081800234f404087651a89020637f8743000234f409780479a46351427b8d4316520cf402389eb21e6332463f9373185a0c3c9d4407d82860be203ac0011ba635c41808d4080e7107c24e406980022fdc6019413175501860008d35177a50e468a40038002000a02ec001025e000a026c0011a5636bc5f28d5b150a36c2024c001024900ee000803a8073000401d8ad716d226d459a4029860253a200fc3b500e9002e0e78060801300041538c8a80030024000800b003e10348b84015822e02ea004c001002a007c004849900d2039c00f8009002a198c01c806900520e1c0404039805201340248b2c802b01cc01c8015003e002412f81e300d20d4c9658029003e02241c38bc08073017403e806909da01cc014843f0a16220487d8039119e020a03ec06909da00a458f82371651017603484ed005201345968d45053e01f201cc06909da002402e802900722ed202ec34f003e0d5c87d81e3005216b496886f512f21aec02e8d2480fb013459693a51a4d01ce00a84ef0a12007c00481e300e60d4c12f80890012007c12f80690052220487d88cf176654349688bc080e70054277850900d2220c3e4802900fa01cc59186f51a39020e6878b1d01de345a03ec01509de00a45658039141101ce441801508be4db43e4888121f643fc014801f044e4a14704930d0b5a015403e81090af6176c36680730dea23dc0604073802a13bc014807313ea348c048811f071607640d18254810334949d28b2a8093349c37a8bc2802b01340148069109e221c3ca88830f92220487f801f0012078c1a78015165a351422493a51a4e0d4c12f80811786021471d950d22da02ac6a3808b233230c43009122805300040148049012a00a402488f900d213bc2848881111a) (ReplayFast.packedGroup 6 0x3408b8463030213a41a4873d0d2204ac05780c5242205344828279017e03f2006c0cd015e031416886c309ea06d43a9803325a244341bf88d7017202dc3e491a9226a060488a800f06320d0cac580fd02f209e40068070818b50e40d840398056031408b81350182006401c40c5826a0304155928d029900e614d81810072005c17640c1826a006406281b1018206b40658117019200ac5398019018a06c406081ad0066032c08b80c9005604ac08b80af1fba1f1ca4080de8197030401981ad018a06c400c80cb053a4b5c1a292b706a218dc8e8815924a2387c09b80dd047e065c99f40c9825603343bd80470ece02bc99192d10d86037446b830d0b4e06aa060c7670032033409580c9022e1dec02380af09ee4b0446a88d70f921e4ca40818101c6039c0b180c081cf13dc96088d50f924142071d48101cd032606480cb8ef60682064c767025603140d880c9003206d4057860b06fe505490687c9017202dc00787690301003e1a8829d05e60bdc2cb8121020203d446f800f0f7a483c07140c9853a0d4418c8767015e13dc30582f305ee05e435d8070818b04ac00c80cd05a2031406483490ece02bc0df84f7287200b4960860b221a00ac06e88d7241a2064074811701960d0c07e81e90431032e96088d70f2623543e4802d01ba048c04384b10196025c07e85a523ca0b5438840e986820a4c180814f0841039e01580df89560602065c271276903261688000818b04ac00c81ad06a600cc16880cd036a1d9c05781bf28724efc2d6910d0056045c46a88db095610343e487db030203f47048343020e04841fa8122818718dc00040c18976025a05fc1f1022e037418681dd0da502161729143035901c61fe874480330064057812b026a01c43bb808501fa02fc023860b029a12cc01593df147206c205fc63706f60302042c1b505ca03041a893df02a2045a038c135035a00cc1a983708033021409a82270ed60d5405f80fd0c0e01c400c40bf85ca4ecc0d04085a7c606b2038c76b06aa2a34038817280331dac0a6400d8c16011a000c0c1008e000401d800d069e00643bd8279286a037a021c1e703310066060803b00320d0419e811280330304000803b0032010c0c98113274a447cac04043808e0304000800d00760064021826303760214321818a810b0a4c2a787c70f9243fc40a88352b02032493f86bb010a24fc05f4085a67604f200cc1bb01e2039c00c854e8087000402380c1007606ec067800d0bf6010c10f8f29248a410c202903a808706ec4fd8043070a066c7334043837617ec1a792450086081c92f81751e86052c297852b0ee61d8c37b8f9d209240ec8238477010900368aa80c3001a00ec06780a50122031407d811905fe3ca2062c03b001a024406780a50ef60d24a8780c30c7e0d0c3bd83492a1e3c443098f29028a05940d989868187003401d80f101da070c19f91551342184c07280eb052e03ba006c03b001a03c48aa803301da075c19f80e901d64e1c2a7400da2aa00ec3bd834904da00cca87906706d600340cd819d0036007429b85351465003604880cf014a030c787817b001a03ea061c00902f63c840d98e86801300240c94085810a05f2000c0c1019e011c8aa827f0c2603142e380c3097a029404884b309860ae4a7b8c3b1d7a000478640c58182011c8aa827f018a1dec0489446818b0304023915506921dec13f83750656184c06785fb044227ec8f5904b007603147c180b502a60514180813a818b0664063830102c9030e13a81e48183011c00181b10406030413c897f0302030c08b899d03ca0332061c77b000625fc0c08a990bf6256413c834927f62ad4353803906ea00ac19586190a6648dc1d694608183000c0d880fd01820aaca5481ad014a02640eb83430256030c13f815f015e1cac3d587c721fe209c71092851c120a6405c89831e51030e00181ad03ae06c406e817b0f560d8c3e385e721fe225c71080cd00560c1c5228f208183000c07e83490ef606c408b80a50132030406e950f05fe052478940c1867e000c1a4877b1c6609fc0d689a103ae02bc3d5872b0f6502ee05780b50159011e1008035019e011c3b38134808f02ec02381670182030ca1c8138808f000c0ed80bb0272068406080c3040a0c64065812506ce00ec4198047095622747bf80c481970c6409c81a1006a032c06080c306be00cc1a9803b008e1fa40b74205827213dc0d080350182030c102803b008e29ec0b742058182030c395803b008e0a4c19c91b51575076e0ed8003034202d409c41db817604e427b8205024a000c0d089eb0076076a102c0bb06be04e406080c30006068401a944f02dd03060608203800604d2060c12d034200d409c8203008e08140608209016a082c05d933b221a1f5436187c90862520425580c4841706843b38034841300d410487670175082601980cb0272080c0238fdd11e5081601a835f0dfe05ba101c03b0403000c0d041ff8a5e13aa0fec0eb061a04ea0fdc149080d07e60f8808f23ed07ce2bf87a283db1eac3e6879510be033c22085ed112a25dc205407f832226ec03f41e58ee607920f4c27101ba09e401681a082e30594a40817083cf05940b8899d018d006688f8018824f0704093818283cb17ec3918a990d421864299867083c3398411641db8672011a0e7c1cf11fe)))) (q (q (ReplayFast.packedGroup 6 0x1b0c032c4af00d50156021805f067a0d9c27b833d0e5620cc41a90ff21f62b7c3e492851c124b443a493ed024201ec02a80f50202272c43f405fa75a2d42021c33d0eea1bfc0218195025e48bc9d690e52a4a017a021c33d025e010c878405f96424b8c5a8405b80b6360404e812f275a2d4a02dc13101390166098812f1679009631b802509820002012c4c1004900e659e8afb014e2c3a012c203004a17dc2f881430ee6543433087290d22199496593df0966130c7da82f91166073c04a818313a605aa012c0390ee6016c02c872300de2a2c26a8e23004a16cc337877906f62a6402f827510360e8425984c300fa22cc2158129024e036a02dc0390ee6000c22c8fb70e4a19ba02cc05f0ee6206c9ef861500720294033866f086a019439f84e7001a0244036803300b6130c25980591e1501b63b980650e7e139c09a406580da1dcc03780710d52009402f832306420d240a1806505ea0644142407180721dcc033866f086a017c1cd8fb70e72134426a84c3001a024419b84b3296210cc05590ec80db00e43b980670cde017c036839b0e720c9452a406d807201c426a85e5065e0cac38c82f680b301fc036810300b202d40bf406d821203c408a814500da13cc3f0407f812a040c0c1407180721dcc3cc873e80cf1dcc037805f007216f42d985c7004a019c3b98a7c80df1a8432684d30e71019e142835703d6179426a87390e7e1c5ca6a405faa1a080c01c877308a219d201cc77300721304001805f0b8a192c32b881b03ca00347cc80a501223cac79783ff1e65017e3b9805f00de019ca01406f8982080a02fc6370982000432885f70be2050c2fd800300721dcc39486a1001a0294048806f03ee3cb479c8f311e3e3cbc794805f077a16c2034c40508063e9201cc03900cf1a843548532808707e49bf40398c9e1dcca018fb7040500de8a18cdc805b00b401b8d490262063201bd3ad166100b6097818c804719cc0234017802e04b490d812d004600dc007802d001a005c02183530071010e021812d001a005c0168023006e003c3bb81a500ce04ec0c380c7016a05ec9334023802e1d9c1a88043034a00b4096800d002e0d1c90d806903c6008c08487770ef602cc0238635061a169ca7c90fd208202aca5985fd1ef1008e03481e3002e04b490d8351008600b4006834700e250740cb807f0c6a06bc011407f802e00b4034812d001a010c90d80710eee003402381e306a24f9c3e3941d032e0d1c31a81af137627cc8989199010e18044a5810d08822182038c1a5068e05149d087770ef61f340fe813b008e1e542d3844120823c143244069802e04b490d8043005a01a40a2877b0eee068c05e80470c1606940fe813b208a169c8e9904080d3005c3bd812d008600b4006804700d2505c0b2834100e2180403f808b00da073203fc017025a0034a0b802d02ca1ddc9d090fd018e1f1c0558147286501c60239417261a23543e4817100e212ec04540718b522512034c12d001a011c0168109017643f2021c03700860394016812d001a005c075806901e200cc077835303c62402034d41700c1010e0388043002e04b4006836d005a096c3bd804700fe505c305814502764e8422087c70a3e43ec07086e300d101fe006877b04b609c431a834702ca068c06393a1001e1f1c1e690fb051a4bd40d7930d25a2063c0c882a300fe180421889bb03de211c10e4071808600b4096800d002e042405e80ad01224e843e687b10b0a01863bd8046808709c40f180430fd652fc0c48a27085d010e00b812d001a0db4138802d001e00e63bb80b3030e043409d83411e024e8201bc767002d00b609680298076003200bc017006a18dc1a382792422000200bc12d0019003e37f800d0076003c0a280bd02a60c0436280010c6e005c01a86f92436412200cc6c50e560c0414990fb102a00a4413874705ce068c01981d52639005e006800f02a600ec0418144801f1bfc006800f030a000431b9417037a06640198353002e06dc31b803b03260d04048854f03da1f1c52980fa802f00ec0c992d11c522352007c00f001a513c01d8109289e26740b682e909560582007c6ff001a00ec05a80010c6e00d4007816500860ba42558430801f003405a86ff000218dc0de80330076003c08484f70d8a01843a488d511b21f243ca8017268e046200bc0ab2332180425894410381003e00686ff0c6e06f41a982e9133a4efc0b084ab02d9003600b800f001a04d40608019000200b401b808501f900de00c80c1026a00340078017005a0d5427f875b0dce4c1430080010c6e06c40668ab50f7650f42a080dd048a06b2016d1a903020004155812b0362123c06681b5015e06fc27b8749221a235446b88db0f9221543c987db1c12041c0858037068603f420681ad023e00b405b80dd03ea1e243c7815d028221243f28097245a05541d49004806f06d40918121006e01ec20081f50962050404b40178032003400780cd0362045c4ce80de801f003409a80c1025606d41a88ead015e003c08b8349002e03f490881510065005e09a80c1001e0d2490882790299003e060800d1d5a02bc09a835105a2123c09581b50ea60a741bf80330f9212ac00b87b703021aec37586f30b5a443401288db01721f6c704813f01fa17d44b084d72629003609a80c102560064066802b0072) (q (ReplayFast.packedGroup 6 0x21401140559d5201145008fea8047013c02284b109863aa40028feb1fc6074c0dc80d10e0a1c1c7fa8ff31fe218e439891d50045013e7548fb3008a3fac038801500ca013c7f38fe5000a0e847ca8ff1006203d42a68055072a45bc7da84af096612847888fed1fe6105c20c85750e0219f47f78f67033e17640d340559c4a121c24184150101011675480451fce015400283e500d23f947ca8fb301ea3f8c044803124e23c440298f99074211cc243848329fa3fc415a811b020a02342094089811201567fa851900aa011c2208038810b14647fa4055808a3f9c03783e31fca0ffc7f6865d1fe901161ee80451d520214045800500f601547f2856124c612b425b82dd0022212a045c517008902161ee8055010a175202ac04507ba0152044c517000901560e584af1165011602a8f6701120f740224055811200141ee8e2500c60154754807b1fca121c7cc404581560014754807b01aa3f94006926b008a03ca044c0890cce3fd2044c3dd010f000c22d40858e4e3fd2024c283005204c400640298262012413c80910506029490d8f1d04fe09e4141802906de486ca874049a51a012413c827f026200cc07680eb01ca4fc49a34049826209e413f80330076012405a80850352021c08c93a10f8e4a3487f933b0145021e0eb8231250e2002042c03304f209fc01d8049016a024406c87ad0f5e43fc3e4933b251a1eac0514083876a0e4200ac3c7002901fe21d801480fb111c00a407b878a0052039c3c3002901c61e0801480df0efc00a406d877a0052034c3bb0029019e1db801480cb0f2400a405b87c6016a02bc05703e5010e0e88042804f1db401340619f5201a4783405f806a003200cc14502a604ec05e8061002e03e419f801900bd0186061878080bf017c0a280bd027613cc0b4880b02a60c0414984ab07e605fa02fc153027605141808293017a1b14344874911ae2064173817903aa230445481530276051418080bd0d8a000431b80030f02003400b80f903ae068c019835304a61804a20801500be493438592ff01d5017e34d84bb02fd016e25c8f9880b3072402340558b1601cc1d940379e3600dc06b8efe809b10e400a402d876210b42c3802c8087000c014403980060032015c00b005500de06a80d31d1500b61f381cf002900861c48014801300ec016801702320084004402d80120aac18680170eee02a2004c03b0012005c076400981e207c4016800906021ddc068402d81e20ab41588061005a1d9c072402d81d603c419f84f723ca00cc077808f01d6256c08e40218ef6011c1a181b3039900560108039025200546c08765005a46a468d834100b212ac2a78bd31af21f1c27a90ff1cde00da016c021007204a400a8d810eca35dc0168d1b00860132016c021007204a427380151b021d940ec86a70cb24b8c1a6835b06b2017c39f8cdd005a2f4c4da8d79022235f417281df1925010e0108039002a36044ce8463005a3ab46bc4015802a00e401084b90251005601c802117a6008401c80151af212bc09440158072008409480151082013200ac039004235dc02a802d00862cf43e4934713fa324c02d805f0d86443405a801519b9016e01080390f9227f4971812880ab00e40108129220e26d468d92e300bd010e0108039025e04a201cc131025a00a400b8039012e07040ad8043006a011c1b987770ece017c04e800f282e022c99181fb01b5010e098812d012e00e41a1889f0262010c098877b00aa036c13f815b025a025c99d808b06a6506a02ac0550c6e04c48dc800080ab04c401c812d0382052404b808f0686056c019836b243650940eb80b50fee43fc7f4933b0139010e946809c8073005c044402180da04bc021805b00da0134036876500420d3c9568691013e00b41af830511921b2c032402180da1d9403784fb0072015431b835f0516130402f84af209601ac182830b005a0d6401086590c02019a037c05500f5019e5908c77038a2eda01cc05500de4eb40218b5300da06843b6807100be0d7c273877915f600e46f485e706161cfc1a68b2080ab01b448d804300b50136260805e808701b4033806f008601f45f3804d00aa368a03ec06d0ef201f403f90f3172101fe03687790086017c037835f00fe01ac96888dd107a12e402a93e5194101fe257806c80fb01b4021806f15a201345a4805580da01bc02a4071898201b2033d3ad00ce01bc0368ad10086017c18781e080cf01bc03393ad15c9019e036804300ce01bc9d68ad080cf017c03784f700e200b403385df00f74eb45874067a6e6019a038c95f00bd019e1ab8e1f031201c4033883321f625e42d6832f265101c631b806f06be0c2c1478c7680df04bc036c003275a025a033c365104a0cec63b404d8972019c27b874300be02240e080970556005c09481bd104a0ce402689eb106622dc045406789ee017c94387d5106a019c03681c1012e0cfc4128e6f012604a4045803306a613a403793230fd200b2037c34903820aac0f880db25de029431f406d8006019e943883511aa017c03392d1094a04cc9f28d7880cf1eac3e687fb01324a1c3ea88d509ee017c9688749261a1aec3628601094a00b4035802b06fe37bc7378d290bce33ac11288e51899017e033805f16a1019e03393ad1afd019e098809a80bf04bc04d40558086017c1af805505b2) (ReplayFast.packedGroup 5 0x1ec77d404d8dfe002c03f88e0808b482c3108044808700a47cc804e804b010c0264015804a01a400a80651f91013e02a804f00a601bc7794055a18642dc0388eee80270b8c00982c100a701b4027400980a6003c006800880a7003c0068ef700a601ec00690c680a7014400690ac80a300e401a83948027004c77280652169013e85c80651dcd001600283ff1ed63f6c0278ffe800f1be40038016804b3a8c75080731d4900060128000809b44f40004047a2ba0002020c05b000100f69568000804f009c000403b8ef2000201cc4b9000100d62578000806712fc000402f82620002011c4510001007e28980008037130400040198a1e000200bc01700323bb40398ef08033005403d90c0802f429c76e80652145004e03680711dd9003e28b8000801b146400040038baa000c2e640099dee431c03790bc800300e400486370002002400d91548013455402a800f22aa00240d28017019e02940488033055600d402380411e523a2400c800d0e62015c7998f03020603fc15880231bda4ce47958553010621143d2802f003e3c7c058818900263bf2004d155002e033c052809100660aac01a803d1e5200240118f91001a006615a8f02801f455401a8767019e024401d80330556005c052856b001e006403a80f7030e15f43d5403ba2aa1ddc01a4033a70a00d4067803b0226005c08c87770ece04340848343001e0d440a287d902ca00cc7ee94e68093013403f81a0801b003405280911e6d0106006804700fa116c042403d80ba00cc024917c8053019c02840258ef20094873401b8052014a001c5bf0036000c02e851700bd006e02c80030aba431c2b0855f0ac6016400281a5007a1584001855f0ac60164002854b034a418402e81c70082006c0ab900d235e3d540f880a48037158c02c85610082000c2e181a50fbe1f9488582fb1dde014481980791fa243349be91730036004403180a111c1000e28c8003040500f684190751f8a00f47d040038ece01642df85c30b821464043878100060dcc04240878a2a021a042c00d002e029454f405180a2429201ec4770079016604285bf0b8601fc02c40858b860132040d0a51dde00548614077810201dc03d80731da5020683a8ed1002a41fa03bcecd00ca41da034cfcf00f63f2a033c06900ce01bc76f40699dce01ec84e4041800a3ff40208ed880af03e404c85ed1e66033c05240558092043a028ceef00d242da018c2b100ed00be028801f006200bc78140538ef646e2021ca9d0085013e2ec80570afe08bc1d140458b121a0c8078f970df5008e0228feb009e008c1ec83df1d523f9c7f2805300aa28dc2bb866a8047))) (q (ReplayFast.packedGroup 4 0x1c01c801b009e00d40288027003a018c02e802f001a006400f806b00020014004800b241618840168471007d002e03b80150df2005c16d8d6700fe00841074009804e018c02780350072001c00e805d001a006400f802f00d600146ee88b305f20b7c2ca847107b50016459839d00362d6c56d845f09ea1f7459c82f929e61aec0058471092e0bb4272886f16e20fa49b54001806a007c006801b000201144b3400180a2013c01a858b004e0174017806b003e0034031804b002222cc1ce80070072006c31b802b1d2a00dc3308657001200ec000804d004a4c848079215034a01fc02180051eae00c4791402b96b62b6c22f87dd16720be416f900f0079009e02e8035115e0ecc2ca8051002e003401a88d307661654013804f1166006c17c802b012201fc7ac404f80ba00ec052404380fe0182005c1ff1e8a384a003c035003e0034007803300721bfc02188b30016001c457858b0022013601d8f81004a1ce40bb85d30cc2072a003c00b006600d401c800f001a010c02e802f003e1bfc4b38007042652c439e400b806600d401c800f001a010c028802f00ba1bfc026800b24163d148bb400b806a1bfc12680078066014401a88b300d61bfc17c8017000e4eb4005404d808622cc03586ff115e23ac4fd8045201e0be402690cd215e) (q (ReplayFast.packedGroup 2 0x262b286830f7a0bb437d40078b2a1cfc02394b122ad0016019800f000d000e01a8033007200141ca80010066003402e800f000601240404005800600bc01a805d00d6003c00680330025000e007800d0066000400d80050b16000a000c03300460004003c00d0052007c00680391251001602080288003) (ReplayFast.packedGroup 0 0x801b006a00cc006801f000600142ca8007001200f41a794b10839)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40651 : (runProg 6 (evenMask 217) (s40651,get4 s40651 0) p40651).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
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
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4653 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [42, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [9] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [60] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [60] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6495 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6499 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6511 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6711 := (m.poolC false [58, 63] [60] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h14 h24 h31 h38 h64 h76 h79 h80 h102 h103 h108 h126
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u75 := (R u108 (R u80 (R u76 Z598 76) 80) 108)
  have u74 := (R u108 (R u80 (R u76 Z604 76) 80) 108)
  have u68 := (R u108 (R u80 (R u76 Z609 76) 80) 108)
  have u92 := (R u108 (R u80 (R u76 Z610 76) 80) 108)
  have u78 := (R u14 Z671 14)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u45 (R u38 (R u14 Z2338 14) 38) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s40651 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3538,(R Z7530 u64 64),(R u1 Z3 1)⟩,⟨Z1122,Z4444,Z1122,Z1122⟩,⟨(R u38 Z1937 38),(R Z5304 u79 79),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z2787,(R Z6058 u92 92),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z232 65),Z3758,(R Z7707 u92 92),(R u65 Z232 65)⟩,⟨Z1246,Z4587,Z1246,Z1246⟩,⟨(R (R Z2162 u44 44) u46 46),Z5440,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨Z2916,(R Z6686 u64 64),Z2916,Z2916⟩⟩,⟨⟨(R u14 Z477 14),Z4007,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨Z1417,Z4808,Z1417,Z1417⟩,⟨(R u109 (R u103 Z2422 103) 109),Z5576,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3054,Z6895,Z3054,Z3054⟩⟩,⟨⟨Z957,Z4298,Z957,Z957⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5203 u79 79),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2589 49),Z5716,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3315,(R Z7116 u24 24),Z3315,Z3315⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3585,(R Z7576 u24 24),(R u65 Z27 65)⟩,⟨Z1145,Z4475,Z1145,Z1145⟩,⟨(R u103 Z2019 103),Z5334,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u103 Z2821 103),(R Z6274 u75 75),(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z3801,Z7743,(R (R Z295 u78 78) u102 102)⟩,⟨(R u93 Z1287 93),Z4691,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u108 Z2223 108),Z5466,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u126 Z2973 126),(R (R Z6769 u68 68) u75 75),(R u126 Z2973 126),(R u126 Z2973 126)⟩⟩,⟨⟨(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46),Z4040,(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46)⟩,⟨(R u93 Z1484 93),Z4828,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2493 49),Z5603,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3089,(R Z6960 u92 92),Z3089,Z3089⟩⟩,⟨⟨Z986,Z4332,Z986,Z986⟩,⟨(R Z1787 u39 39),(R Z5223 u79 79),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2639,Z5769,Z2639,Z2639⟩,⟨Z3355,(R (R Z7240 u74 74) u92 92),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3633,(R (R Z7637 u24 24) u92 92),(R u1 Z45 1)⟩,⟨Z1181,Z4514,Z1181,Z1181⟩,⟨(R u38 Z2046 38),Z5366,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R (R Z2862 u24 24) u64 64),(R Z6462 u24 24),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R u103 Z330 103),Z3858,Z7806,(R u103 Z330 103)⟩,⟨Z1333,Z4727,Z1333,Z1333⟩,⟨(R u108 (R u76 Z2287 76) 108),Z5510,(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨Z3003,(R (R Z6821 u24 24) u68 68),Z3003,Z3003⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4209 u79 79),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 (R u14 Z1506 14) 29),Z4853,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u113 Z2517 113),Z5646,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R u126 (R Z3209 u125 125) 126),(R Z6984 u92 92),(R u126 (R Z3209 u125 125) 126),(R u126 (R Z3209 u125 125) 126)⟩⟩,⟨⟨(R Z1015 u24 24),Z4370,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1828,(R Z5244 u79 79),Z1828,Z1828⟩,⟨Z2669,Z5846,Z2669,Z2669⟩,⟨Z3427,(R (R Z7343 u75 75) u92 92),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3679,(R (R Z7666 u24 24) u64 64),(R u65 Z126 65)⟩,⟨Z1230,Z4538,Z1230,Z1230⟩,⟨(R u45 Z2089 45),Z5418,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2879,Z6550,Z2879,Z2879⟩⟩,⟨⟨(R u80 Z381 80),(R Z3982 u79 79),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1376,Z4786,Z1376,Z1376⟩,⟨(R u109 Z2324 109),Z5536,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3032,(R Z6848 u68 68),Z3032,Z3032⟩⟩,⟨⟨Z922,(R Z4244 u79 79),Z922,Z922⟩,⟨(R (R (R Z1627 u16 16) u24 24) u31 31),Z4890,(R (R (R Z1627 u16 16) u24 24) u31 31),(R (R (R Z1627 u16 16) u24 24) u31 31)⟩,⟨(R u113 Z2551 113),Z5671,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨(R u126 Z3291 126),(R Z7035 u64 64),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨Z1065,Z4404,Z1065,Z1065⟩,⟨Z1856,(R Z5270 u79 79),Z1856,Z1856⟩,⟨(R u113 Z2713 113),(R Z5974 u68 68),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3489,(R Z7500 u64 64),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3559,Z7541,(R u1 Z11 1)⟩,⟨Z1128,Z4451,Z1128,Z1128⟩,⟨(R (R u38 Z1946 38) u46 46),(R Z5311 u79 79),(R (R u38 Z1946 38) u46 46),(R (R u38 Z1946 38) u46 46)⟩,⟨Z2794,(R Z6098 u64 64),Z2794,Z2794⟩⟩,⟨⟨(R u14 Z249 14),Z3762,(R Z7718 u92 92),(R u14 Z249 14)⟩,⟨Z1250,Z4655,Z1250,Z1250⟩,⟨(R u108 Z2174 108),Z5448,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u113 Z2933 113),(R (R Z6719 u24 24) u68 68),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z525,Z4025,Z525,Z525⟩,⟨Z1424,Z4813,Z1424,Z1424⟩,⟨(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),Z5581,(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64)⟩,⟨(R (R Z3073 u44 44) u64 64),(R Z6914 u74 74),(R (R Z3073 u44 44) u64 64),(R (R Z3073 u44 44) u64 64)⟩⟩,⟨⟨Z967,Z4313,Z967,Z967⟩,⟨(R u38 Z1723 38),(R Z5208 u79 79),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u113 Z2603 113),Z5735,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3320,(R (R Z7127 u64 64) u92 92),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3591,(R (R Z7587 u64 64) u92 92),(R u65 Z32 65)⟩,⟨Z1160,Z4493,Z1160,Z1160⟩,⟨(R u103 Z2024 103),Z5339,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨Z2828,Z6378,Z2828,Z2828⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),Z3826,(R Z7758 u64 64),(R (R Z299 u78 78) u102 102)⟩,⟨Z1304,Z4695,Z1304,Z1304⟩,⟨(R u108 Z2271 108),Z5493,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u126 Z2983 126),(R (R Z6794 u24 24) u68 68),(R u126 Z2983 126),(R u126 Z2983 126)⟩⟩,⟨⟨(R (R (R Z747 u13 13) u16 16) u31 31),Z4048,(R (R (R Z747 u13 13) u16 16) u31 31),(R (R (R Z747 u13 13) u16 16) u31 31)⟩,⟨(R u93 Z1489 93),Z4834,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2505 49),Z5611,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3100 u92 92),(R (R Z6971 u24 24) u92 92),(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨Z992,Z4350,Z992,Z992⟩,⟨(R u103 Z1796 103),(R Z5229 u79 79),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2647,Z5774,Z2647,Z2647⟩,⟨Z3384,(R Z7267 u74 74),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),Z3644,(R (R Z7641 u24 24) u92 92),(R (R Z87 u68 68) u74 74)⟩,⟨Z1191,Z4526,Z1191,Z1191⟩,⟨Z2050,Z5370,Z2050,Z2050⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z6482 u24 24),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨(R u103 Z342 103),Z3864,Z7815,(R u103 Z342 103)⟩,⟨(R (R Z1356 u74 74) u92 92),(R Z4770 u79 79),(R (R Z1356 u74 74) u92 92),(R (R Z1356 u74 74) u92 92)⟩,⟨(R u45 Z2303 45),Z5517,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3008,(R (R Z6827 u24 24) u68 68),Z3008,Z3008⟩⟩,⟨⟨Z894,(R Z4216 u79 79),Z894,Z894⟩,⟨(R u126 (R u93 Z1530 93) 126),Z4861,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u113 Z2521 113),Z5653,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R (R Z3234 u31 31) u64 64),(R (R Z6991 u64 64) u92 92),(R (R Z3234 u31 31) u64 64),(R (R Z3234 u31 31) u64 64)⟩⟩,⟨⟨Z1028,Z4377,Z1028,Z1028⟩,⟨Z1837,(R Z5252 u79 79),Z1837,Z1837⟩,⟨Z2673,Z5856,Z2673,Z2673⟩,⟨Z3452,(R Z7354 u75 75),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z147,Z3713,(R Z7680 u24 24),Z147⟩,⟨Z1234,Z4543,Z1234,Z1234⟩,⟨(R u109 Z2116 109),Z5425,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2884,Z6582,Z2884,Z2884⟩⟩,⟨⟨Z389,Z3988,Z389,Z389⟩,⟨(R Z1383 u31 31),Z4793,(R Z1383 u31 31),(R Z1383 u31 31)⟩,⟨(R u126 (R u109 Z2361 109) 126),Z5541,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,⟨Z3038,(R Z6857 u68 68),Z3038,Z3038⟩⟩,⟨⟨Z927,Z4254,Z927,Z927⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),Z4895,(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64)⟩,⟨(R u113 Z2555 113),Z5693,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3296,(R Z7084 u92 92),Z3296,Z3296⟩⟩,⟨⟨(R u93 Z1082 93),Z4410,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1871,(R Z5274 u79 79),Z1871,Z1871⟩,⟨(R u38 Z2737 38),(R (R Z5986 u68 68) u92 92),(R u38 Z2737 38),(R u38 Z2737 38)⟩,⟨Z3500,(R Z7504 u24 24),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3569,(R Z7545 u64 64),(R u65 Z19 65)⟩,⟨Z1134,Z4466,Z1134,Z1134⟩,⟨(R u103 Z2004 103),Z5321,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R Z2810 u39 39),Z6146,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u38 (R u14 Z262 14) 38),Z3767,(R (R Z7726 u64 64) u92 92),(R u38 (R u14 Z262 14) 38)⟩,⟨Z1254,Z4671,Z1254,Z1254⟩,⟨Z2205,Z5453,Z2205,Z2205⟩,⟨Z2946,(R (R Z6730 u64 64) u68 68),Z2946,Z2946⟩⟩,⟨⟨Z532,Z4030,Z532,Z532⟩,⟨(R Z1434 u12 12),Z4819,(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨(R u108 Z2473 108),Z5588,(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨(R (R Z3077 u44 44) u64 64),(R Z6947 u24 24),(R (R Z3077 u44 44) u64 64),(R (R Z3077 u44 44) u64 64)⟩⟩,⟨⟨Z971,Z4320,Z971,Z971⟩,⟨Z1736,(R Z5212 u79 79),Z1736,Z1736⟩,⟨(R u113 Z2613 113),Z5740,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3327,Z7165,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3613,Z7607,(R u1 Z37 1)⟩,⟨(R (R Z1169 u24 24) u31 31),Z4497,(R (R Z1169 u24 24) u31 31),(R (R Z1169 u24 24) u31 31)⟩,⟨(R u103 Z2028 103),Z5351,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u103 Z2832 103),(R Z6406 u92 92),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z305,Z3832,Z7770,Z305⟩,⟨Z1321,Z4700,Z1321,Z1321⟩,⟨(R u108 (R u76 Z2277 76) 108),Z5498,(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,⟨Z2988,(R (R Z6805 u64 64) u68 68),Z2988,Z2988⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R Z4196 u79 79),(R u80 (R u76 Z822 76) 80),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u93 Z1494 93),Z4839,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2509 113),Z5616,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u126 Z3195 126),(R Z6976 u24 24),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z999,Z4356,Z999,Z999⟩,⟨(R u103 Z1810 103),(R Z5234 u79 79),(R u103 Z1810 103),(R u103 Z1810 103)⟩,⟨Z2653,Z5782,Z2653,Z2653⟩,⟨Z3395,(R (R Z7286 u64 64) u74 74),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3651,(R Z7646 u24 24),(R u1 Z91 1)⟩,⟨Z1195,Z4530,Z1195,Z1195⟩,⟨(R u103 Z2064 103),Z5379,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2870,(R Z6499 u92 92),Z2870,Z2870⟩⟩,⟨⟨Z354,Z3880,(R Z7839 u64 64),Z354⟩,⟨Z1360,(R Z4774 u79 79),Z1360,Z1360⟩,⟨(R u109 Z2313 109),Z5525,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3018,(R (R Z6831 u68 68) u92 92),Z3018,Z3018⟩⟩,⟨⟨Z900,(R Z4232 u79 79),Z900,Z900⟩,⟨(R u93 Z1580 93),Z4865,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2526 49),Z5659,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3245,Z7011,Z3245,Z3245⟩⟩,⟨⟨(R (R Z1040 u68 68) u92 92),Z4384,(R (R Z1040 u68 68) u92 92),(R (R Z1040 u68 68) u92 92)⟩,⟨(R Z1844 u44 44),(R Z5257 u79 79),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2677,Z5865,Z2677,Z2677⟩,⟨Z3458,(R (R Z7376 u64 64) u75 75),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3719,(R (R Z7687 u24 24) u64 64),(R Z163 u12 12)⟩,⟨Z1238,Z4551,Z1238,Z1238⟩,⟨Z2133,Z5430,Z2133,Z2133⟩,⟨Z2888,(R Z6626 u64 64),Z2888,Z2888⟩⟩,⟨⟨(R u80 Z399 80),Z3993,(R u80 Z399 80),(R u80 Z399 80)⟩,⟨Z1404,Z4798,Z1404,Z1404⟩,⟨(R u45 Z2386 45),Z5550,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3044,(R Z6872 u68 68),Z3044,Z3044⟩⟩,⟨⟨Z931,Z4260,Z931,Z931⟩,⟨(R u80 Z1648 80),Z4902,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨Z2575,Z5701,Z2575,Z2575⟩,⟨Z3300,(R Z7095 u24 24),Z3300,Z3300⟩⟩,⟨⟨Z1095,Z4420,Z1095,Z1095⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5294 u79 79),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u126 Z2762 126),(R Z6006 u68 68),(R u126 Z2762 126),(R u126 Z2762 126)⟩,⟨Z3506,(R Z7509 u24 24),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3575,(R (R Z7567 u24 24) u92 92),(R u65 Z23 65)⟩,⟨Z1140,Z4470,Z1140,Z1140⟩,⟨(R u103 Z2010 103),Z5327,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨Z2817,(R (R Z6186 u24 24) u74 74),Z2817,Z2817⟩⟩,⟨⟨(R u38 (R u14 Z267 14) 38),Z3793,Z7733,(R u38 (R u14 Z267 14) 38)⟩,⟨(R u29 Z1267 29),Z4676,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R Z2211 u44 44),Z5459,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z2961,(R Z6742 u68 68),Z2961,Z2961⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4034,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1470 29),Z4823,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u108 (R u80 Z2480 80) 108),Z5597,(R u108 (R u80 Z2480 80) 108),(R u108 (R u80 Z2480 80) 108)⟩,⟨(R u108 Z3081 108),Z6951,(R u108 Z3081 108),(R u108 Z3081 108)⟩⟩,⟨⟨Z982,Z4325,Z982,Z982⟩,⟨Z1762,(R Z5218 u79 79),Z1762,Z1762⟩,⟨(R u113 Z2617 113),Z5746,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3339,(R Z7207 u74 74),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3617,(R Z7632 u64 64),(R u1 Z41 1)⟩,⟨Z1175,Z4510,Z1175,Z1175⟩,⟨(R u38 Z2042 38),Z5358,(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨Z2841,(R (R Z6451 u24 24) u92 92),Z2841,Z2841⟩⟩,⟨⟨Z317,Z3852,(R Z7786 u64 64),Z317⟩,⟨Z1328,Z4708,Z1328,Z1328⟩,⟨(R u108 (R u76 Z2281 76) 108),Z5503,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨Z2996,(R (R Z6817 u64 64) u68 68),Z2996,Z2996⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4203 u79 79),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1501 29),Z4846,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2513 113),Z5640,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R u126 (R Z3205 u125 125) 126),(R Z6980 u24 24),(R u126 (R Z3205 u125 125) 126),(R u126 (R Z3205 u125 125) 126)⟩⟩,⟨⟨Z1009,Z4365,Z1009,Z1009⟩,⟨Z1821,(R Z5240 u79 79),Z1821,Z1821⟩,⟨Z2663,Z5838,Z2663,Z2663⟩,⟨Z3417,(R (R (R Z7332 u24 24) u75 75) u92 92),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3671,(R Z7661 u24 24),(R u1 Z101 1)⟩,⟨Z1199,Z4534,Z1199,Z1199⟩,⟨Z2076,Z5408,Z2076,Z2076⟩,⟨Z2875,(R Z6514 u92 92),Z2875,Z2875⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),Z3884,(R Z7847 u64 64),(R (R Z374 u16 16) u24 24)⟩,⟨Z1369,(R Z4780 u79 79),Z1369,Z1369⟩,⟨(R u109 Z2318 109),Z5529,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3028,(R Z6840 u68 68),Z3028,Z3028⟩⟩,⟨⟨Z907,(R Z4236 u79 79),Z907,Z907⟩,⟨(R u93 Z1592 93),Z4885,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2531 49),Z5666,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R Z3259 u125 125),(R Z7015 u64 64),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u29 Z1050 29),Z4400,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u108 Z1849 108),(R Z5263 u79 79),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u49 Z2682 49),(R Z5907 u24 24),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3464,(R Z7490 u92 92),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3737,(R (R Z7696 u64 64) u92 92),(R Z167 u12 12)⟩,⟨Z1242,Z4574,Z1242,Z1242⟩,⟨(R (R Z2157 u44 44) u46 46),Z5436,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨Z2892,(R Z6670 u64 64),Z2892,Z2892⟩⟩,⟨⟨(R (R Z455 u74 74) u75 75),Z3998,(R (R Z455 u74 74) u75 75),(R (R Z455 u74 74) u75 75)⟩,⟨(R (R Z1410 u75 75) u92 92),Z4802,(R (R Z1410 u75 75) u92 92),(R (R Z1410 u75 75) u92 92)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z5571,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3048,(R (R Z6880 u64 64) u68 68),Z3048,Z3048⟩⟩,⟨⟨Z936,Z4293,Z936,Z936⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5196 u79 79),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2579 49),Z5711,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨(R u126 Z3304 126),(R Z7110 u24 24),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R Z1116 u24 24),Z4427,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u38 Z1930 38),(R Z5299 u79 79),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z2773,Z6030,Z2773,Z2773⟩,⟨Z3528,(R Z7516 u92 92),Z3528,Z3528⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3540,Z7531,(R u1 Z4 1)⟩,⟨Z1124,Z4447,Z1124,Z1124⟩,⟨(R u38 Z1940 38),(R Z5306 u79 79),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨Z2789,Z6070,Z2789,Z2789⟩⟩,⟨⟨(R u65 Z233 65),Z3759,(R Z7709 u92 92),(R u65 Z233 65)⟩,⟨Z1247,Z4588,Z1247,Z1247⟩,⟨(R u108 Z2164 108),Z5442,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u113 Z2921 113),(R Z6711 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u14 Z478 14),Z4011,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1418,Z4809,Z1418,Z1418⟩,⟨Z2435,Z5577,Z2435,Z2435⟩,⟨Z3056,(R (R Z6905 u24 24) u74 74),Z3056,Z3056⟩⟩,⟨⟨Z959,Z4300,Z959,Z959⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5204 u79 79),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2590 49),Z5732,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3317,(R (R Z7117 u24 24) u64 64),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3586,(R (R Z7577 u24 24) u64 64),(R u65 Z28 65)⟩,⟨Z1146,Z4487,Z1146,Z1146⟩,⟨(R u103 Z2021 103),Z5335,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2822,Z6350,Z2822,Z2822⟩⟩,⟨⟨(R Z296 u102 102),Z3823,Z7746,(R Z296 u102 102)⟩,⟨(R u93 Z1292 93),Z4692,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2241 u75 75),Z5468,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z2976,(R (R Z6771 u68 68) u75 75),Z2976,Z2976⟩⟩,⟨⟨(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),Z4045,(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46)⟩,⟨(R u93 Z1485 93),Z4831,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2497 49),Z5604,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R u108 Z3090 108),Z6963,(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨Z988,Z4342,Z988,Z988⟩,⟨(R Z1788 u39 39),(R Z5224 u79 79),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2644,Z5770,Z2644,Z2644⟩,⟨Z3357,(R (R Z7242 u74 74) u92 92),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3637,(R (R Z7638 u24 24) u92 92),(R u65 Z67 65)⟩,⟨Z1184,Z4515,Z1184,Z1184⟩,⟨Z2047,Z5367,Z2047,Z2047⟩,⟨(R Z2863 u24 24),(R Z6470 u24 24),(R Z2863 u24 24),(R Z2863 u24 24)⟩⟩,⟨⟨Z332,Z3860,(R Z7807 u64 64),Z332⟩,⟨Z1342,Z4728,Z1342,Z1342⟩,⟨(R u108 (R u76 Z2288 76) 108),Z5511,(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,⟨Z3005,(R (R Z6823 u24 24) u68 68),Z3005,Z3005⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4211 u79 79),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z4855,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u113 Z2518 113),Z5647,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3211,(R Z6986 u92 92),Z3211,Z3211⟩⟩,⟨⟨Z1016,Z4372,Z1016,Z1016⟩,⟨Z1830,(R Z5246 u79 79),Z1830,Z1830⟩,⟨Z2670,Z5851,Z2670,Z2670⟩,⟨Z3428,(R (R Z7344 u75 75) u92 92),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3707,(R Z7674 u24 24),(R u65 Z127 65)⟩,⟨Z1231,Z4539,Z1231,Z1231⟩,⟨(R u45 Z2095 45),Z5419,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z2881,(R Z6566 u64 64),Z2881,Z2881⟩⟩,⟨⟨Z382,(R Z3983 u79 79),Z382,Z382⟩,⟨Z1380,Z4787,Z1380,Z1380⟩,⟨(R u109 Z2326 109),Z5537,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3033,(R Z6850 u68 68),Z3033,Z3033⟩⟩,⟨⟨Z923,(R Z4249 u79 79),Z923,Z923⟩,⟨(R (R (R Z1628 u24 24) u31 31) u64 64),Z4891,(R (R (R Z1628 u24 24) u31 31) u64 64),(R (R (R Z1628 u24 24) u31 31) u64 64)⟩,⟨(R u113 Z2552 113),Z5688,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨(R u126 Z3292 126),(R Z7036 u64 64),(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩,⟨⟨(R u93 Z1070 93),Z4406,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u108 Z1858 108),(R Z5271 u79 79),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u113 Z2719 113),(R Z5978 u68 68),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3493,(R (R Z7501 u24 24) u92 92),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3563,Z7542,(R u1 Z15 1)⟩,⟨Z1131,Z4452,Z1131,Z1131⟩,⟨(R (R u38 Z1948 38) u46 46),Z5314,(R (R u38 Z1948 38) u46 46),(R (R u38 Z1948 38) u46 46)⟩,⟨Z2796,Z6118,Z2796,Z2796⟩⟩,⟨⟨(R u14 Z255 14),Z3763,(R Z7719 u92 92),(R u14 Z255 14)⟩,⟨Z1251,Z4656,Z1251,Z1251⟩,⟨(R u108 Z2176 108),Z5449,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u113 Z2934 113),(R (R Z6720 u68 68) u92 92),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z529,Z4026,Z529,Z529⟩,⟨Z1426,Z4814,Z1426,Z1426⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),Z5583,(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨(R Z3074 u64 64),(R (R Z6916 u64 64) u74 74),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z968,Z4314,Z968,Z968⟩,⟨(R u38 Z1729 38),(R Z5209 u79 79),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u113 Z2604 113),Z5737,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3321,Z7135,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3594,Z7591,(R u65 Z34 65)⟩,⟨Z1161,Z4494,Z1161,Z1161⟩,⟨(R u103 Z2025 103),Z5347,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u103 Z2829 103),Z6382,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z300,Z3827,Z7761,Z300⟩,⟨Z1307,Z4696,Z1307,Z1307⟩,⟨(R u108 (R u76 Z2272 76) 108),Z5494,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨(R u126 Z2984 126),(R (R Z6795 u68 68) u92 92),(R u126 Z2984 126),(R u126 Z2984 126)⟩⟩,⟨⟨(R (R (R Z748 u13 13) u16 16) u31 31),(R Z4190 u79 79),(R (R (R Z748 u13 13) u16 16) u31 31),(R (R (R Z748 u13 13) u16 16) u31 31)⟩,⟨(R u93 Z1490 93),Z4835,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2506 113),Z5612,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6972 u24 24),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z993,Z4351,Z993,Z993⟩,⟨(R u103 Z1797 103),(R Z5230 u79 79),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2648,Z5778,Z2648,Z2648⟩,⟨Z3385,(R (R Z7271 u64 64) u74 74),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z88,Z3645,(R (R (R Z7642 u24 24) u64 64) u92 92),Z88⟩,⟨Z1192,Z4527,Z1192,Z1192⟩,⟨(R u103 Z2061 103),Z5372,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2867,(R Z6486 u24 24),Z2867,Z2867⟩⟩,⟨⟨(R u103 Z345 103),Z3866,(R Z7816 u64 64),(R u103 Z345 103)⟩,⟨(R (R Z1357 u74 74) u92 92),(R Z4771 u79 79),(R (R Z1357 u74 74) u92 92),(R (R Z1357 u74 74) u92 92)⟩,⟨(R u45 Z2304 45),Z5518,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3009,(R (R (R Z6828 u24 24) u64 64) u68 68),Z3009,Z3009⟩⟩,⟨⟨Z895,(R Z4227 u79 79),Z895,Z895⟩,⟨(R u93 Z1531 93),Z4862,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2522,Z5656,Z2522,Z2522⟩,⟨(R (R Z3235 u31 31) u64 64),Z6993,(R (R Z3235 u31 31) u64 64),(R (R Z3235 u31 31) u64 64)⟩⟩,⟨⟨(R (R Z1036 u68 68) u92 92),Z4378,(R (R Z1036 u68 68) u92 92),(R (R Z1036 u68 68) u92 92)⟩,⟨(R Z1839 u44 44),(R Z5253 u79 79),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2674,Z5857,Z2674,Z2674⟩,⟨Z3454,(R Z7356 u75 75),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z153,Z3715,(R (R Z7681 u24 24) u64 64),Z153⟩,⟨Z1235,Z4544,Z1235,Z1235⟩,⟨(R u109 Z2121 109),Z5426,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2885,(R Z6598 u64 64),Z2885,Z2885⟩⟩,⟨⟨(R u80 Z393 80),Z3990,(R u80 Z393 80),(R u80 Z393 80)⟩,⟨(R Z1385 u31 31),Z4794,(R Z1385 u31 31),(R Z1385 u31 31)⟩,⟨Z2382,Z5545,Z2382,Z2382⟩,⟨Z3041,(R Z6858 u68 68),Z3041,Z3041⟩⟩,⟨⟨Z928,Z4256,Z928,Z928⟩,⟨(R u80 Z1640 80),Z4897,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u113 Z2556 113),Z5694,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3297,Z7085,Z3297,Z3297⟩⟩,⟨⟨(R u93 Z1083 93),Z4412,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u45 (R u38 Z1879 38) 45),(R Z5276 u79 79),(R u45 (R u38 Z1879 38) 45),(R u45 (R u38 Z1879 38) 45)⟩,⟨(R u38 Z2746 38),(R Z5990 u68 68),(R u38 Z2746 38),(R u38 Z2746 38)⟩,⟨Z3501,(R Z7506 u24 24),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3570,(R Z7556 u64 64),(R u65 Z20 65)⟩,⟨Z1135,Z4467,Z1135,Z1135⟩,⟨(R u103 Z2006 103),Z5322,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R Z2813 u39 39),Z6150,(R Z2813 u39 39),(R Z2813 u39 39)⟩⟩,⟨⟨(R u38 Z263 38),Z3769,(R (R Z7729 u64 64) u92 92),(R u38 Z263 38)⟩,⟨(R u29 Z1255 29),Z4672,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2208,Z5454,Z2208,Z2208⟩,⟨Z2949,(R Z6734 u68 68),Z2949,Z2949⟩⟩,⟨⟨(R Z533 u12 12),Z4031,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R Z1437 u12 12),Z4820,(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u108 (R u80 Z2474 80) 108),Z5592,(R u108 (R u80 Z2474 80) 108),(R u108 (R u80 Z2474 80) 108)⟩,⟨(R (R Z3078 u44 44) u64 64),(R Z6948 u92 92),(R (R Z3078 u44 44) u64 64),(R (R Z3078 u44 44) u64 64)⟩⟩,⟨⟨Z972,Z4321,Z972,Z972⟩,⟨(R Z1759 u102 102),(R Z5215 u79 79),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u113 Z2614 113),Z5742,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3333,(R Z7172 u64 64),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3614,(R Z7611 u64 64),(R u1 Z38 1)⟩,⟨(R (R Z1170 u24 24) u31 31),Z4500,(R (R Z1170 u24 24) u31 31),(R (R Z1170 u24 24) u31 31)⟩,⟨(R u103 Z2029 103),Z5352,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u103 Z2833 103),Z6426,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z306,Z3835,Z7771,Z306⟩,⟨Z1322,Z4705,Z1322,Z1322⟩,⟨(R u108 (R u76 Z2278 76) 108),Z5499,(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨(R u126 Z2989 126),(R (R Z6806 u24 24) u68 68),(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨(R u80 Z823 80),(R Z4198 u79 79),(R u80 Z823 80),(R u80 Z823 80)⟩,⟨(R u93 Z1496 93),Z4843,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2510 113),Z5633,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u126 Z3196 126),(R Z6977 u24 24),(R u126 Z3196 126),(R u126 Z3196 126)⟩⟩,⟨⟨Z1003,Z4357,Z1003,Z1003⟩,⟨Z1815,(R Z5235 u79 79),Z1815,Z1815⟩,⟨Z2659,Z5783,Z2659,Z2659⟩,⟨Z3399,(R (R Z7308 u24 24) u75 75),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3652,(R (R Z7651 u24 24) u64 64),(R u1 Z92 1)⟩,⟨Z1196,Z4531,Z1196,Z1196⟩,⟨(R u103 Z2065 103),Z5381,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨Z2871,(R Z6502 u92 92),Z2871,Z2871⟩⟩,⟨⟨Z357,Z3881,(R Z7842 u64 64),Z357⟩,⟨Z1362,(R Z4777 u79 79),Z1362,Z1362⟩,⟨(R u109 Z2314 109),Z5526,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3021,(R (R Z6833 u68 68) u92 92),Z3021,Z3021⟩⟩,⟨⟨Z901,(R Z4233 u79 79),Z901,Z901⟩,⟨(R u93 Z1581 93),Z4867,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2528 49),Z5660,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3246,Z7012,Z3246,Z3246⟩⟩,⟨⟨(R (R Z1041 u68 68) u92 92),Z4394,(R (R Z1041 u68 68) u92 92),(R (R Z1041 u68 68) u92 92)⟩,⟨Z1845,(R Z5258 u79 79),Z1845,Z1845⟩,⟨Z2678,Z5867,Z2678,Z2678⟩,⟨Z3460,(R (R Z7387 u64 64) u75 75),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z164,Z3724,(R Z7688 u92 92),Z164⟩,⟨Z1239,Z4552,Z1239,Z1239⟩,⟨Z2136,Z5431,Z2136,Z2136⟩,⟨Z2889,(R Z6627 u64 64),Z2889,Z2889⟩⟩,⟨⟨(R Z402 u68 68),Z3994,(R Z402 u68 68),(R Z402 u68 68)⟩,⟨(R (R Z1407 u75 75) u92 92),Z4799,(R (R Z1407 u75 75) u92 92),(R (R Z1407 u75 75) u92 92)⟩,⟨(R u45 Z2394 45),Z5566,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3045,(R (R Z6873 u64 64) u68 68),Z3045,Z3045⟩⟩,⟨⟨Z932,Z4270,Z932,Z932⟩,⟨(R u80 Z1652 80),(R Z5193 u79 79),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u49 Z2576 49),Z5702,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨(R u126 Z3301 126),(R Z7096 u92 92),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z1101,Z4422,Z1101,Z1101⟩,⟨(R u109 Z1917 109),(R Z5295 u79 79),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2764,(R Z6010 u68 68),Z2764,Z2764⟩,⟨Z3512,(R Z7510 u24 24),Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3577,(R Z7570 u24 24),(R u65 Z24 65)⟩,⟨Z1142,Z4471,Z1142,Z1142⟩,⟨(R u103 Z2013 103),Z5328,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2818,(R (R Z6190 u74 74) u92 92),Z2818,Z2818⟩⟩,⟨⟨Z276,Z3794,Z7735,Z276⟩,⟨Z1278,Z4680,Z1278,Z1278⟩,⟨(R Z2212 u44 44),Z5460,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2962,(R (R Z6747 u64 64) u68 68),Z2962,Z2962⟩⟩,⟨⟨(R u14 Z688 14),Z4035,(R u14 Z688 14),(R u14 Z688 14)⟩,⟨(R u29 Z1472 29),Z4825,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u80 Z2481 80),Z5598,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3083,Z6957,Z3083,Z3083⟩⟩,⟨⟨Z983,Z4326,Z983,Z983⟩,⟨(R Z1763 u102 102),(R Z5219 u79 79),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2626,Z5747,Z2626,Z2626⟩,⟨Z3341,(R (R Z7216 u74 74) u92 92),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3618,(R (R Z7633 u24 24) u92 92),(R u1 Z42 1)⟩,⟨Z1178,Z4511,Z1178,Z1178⟩,⟨(R u38 Z2043 38),Z5360,(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨Z2843,(R Z6454 u24 24),Z2843,Z2843⟩⟩,⟨⟨(R Z322 u39 39),Z3854,Z7789,(R Z322 u39 39)⟩,⟨Z1329,Z4712,Z1329,Z1329⟩,⟨(R u108 (R u76 Z2283 76) 108),Z5505,(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,⟨Z2999,(R (R (R Z6818 u24 24) u68 68) u92 92),Z2999,Z2999⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4206 u79 79),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u29 Z1502 29),Z4848,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2514 113),Z5642,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R u126 (R Z3206 u125 125) 126),(R (R Z6981 u24 24) u64 64),(R u126 (R Z3206 u125 125) 126),(R u126 (R Z3206 u125 125) 126)⟩⟩,⟨⟨(R Z1010 u24 24),Z4366,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨Z1822,(R Z5241 u79 79),Z1822,Z1822⟩,⟨Z2664,Z5839,Z2664,Z2664⟩,⟨Z3420,(R (R Z7335 u24 24) u75 75),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3672,(R Z7662 u24 24),(R u1 Z102 1)⟩,⟨Z1200,Z4535,Z1200,Z1200⟩,⟨(R Z2082 u102 102),Z5409,(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨Z2876,(R Z6522 u92 92),Z2876,Z2876⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z3885,(R Z7848 u64 64),(R (R Z377 u16 16) u24 24)⟩,⟨Z1370,(R Z4781 u79 79),Z1370,Z1370⟩,⟨(R u109 Z2319 109),Z5531,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3029,(R Z6842 u68 68),Z3029,Z3029⟩⟩,⟨⟨Z908,(R Z4239 u79 79),Z908,Z908⟩,⟨(R u93 Z1594 93),Z4886,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2532 49),Z5667,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R Z3260 u125 125),(R Z7026 u64 64),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R u29 Z1051 29),Z4401,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1850,(R Z5264 u79 79),Z1850,Z1850⟩,⟨(R u49 Z2693 49),Z5935,(R u49 Z2693 49),(R u49 Z2693 49)⟩,⟨Z3465,Z7491,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3739,(R Z7699 u92 92),(R u1 Z195 1)⟩,⟨Z1243,Z4575,Z1243,Z1243⟩,⟨(R (R Z2158 u44 44) u46 46),Z5437,(R (R Z2158 u44 44) u46 46),(R (R Z2158 u44 44) u46 46)⟩,⟨Z2893,Z6674,Z2893,Z2893⟩⟩,⟨⟨(R u14 Z465 14),Z4002,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨(R (R Z1411 u75 75) u92 92),Z4803,(R (R Z1411 u75 75) u92 92),(R (R Z1411 u75 75) u92 92)⟩,⟨(R u109 Z2411 109),Z5572,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3049,(R (R Z6883 u64 64) u68 68),Z3049,Z3049⟩⟩,⟨⟨Z941,Z4294,Z941,Z941⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5197 u79 79),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2586 49),Z5712,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨(R u126 Z3305 126),(R Z7112 u24 24),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R Z1118 u24 24),Z4428,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u38 Z1931 38),(R Z5300 u79 79),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u126 Z2775 126),Z6046,(R u126 Z2775 126),(R u126 Z2775 126)⟩,⟨Z3531,(R (R Z7521 u64 64) u92 92),Z3531,Z3531⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3542,(R Z7538 u64 64),(R u1 Z5 1)⟩,⟨Z1125,Z4449,Z1125,Z1125⟩,⟨(R u38 Z1943 38),(R Z5307 u79 79),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2791,Z6078,Z2791,Z2791⟩⟩,⟨⟨Z244,Z3760,(R Z7710 u92 92),Z244⟩,⟨Z1248,Z4651,Z1248,Z1248⟩,⟨(R u108 Z2165 108),Z5443,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u113 Z2927 113),(R Z6717 u68 68),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z483 u12 12),Z4012,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1420,Z4810,Z1420,Z1420⟩,⟨(R (R (R Z2456 u44 44) u46 46) u64 64),Z5578,(R (R (R Z2456 u44 44) u46 46) u64 64),(R (R (R Z2456 u44 44) u46 46) u64 64)⟩,⟨Z3061,(R (R Z6906 u74 74) u92 92),Z3061,Z3061⟩⟩,⟨⟨Z960,Z4310,Z960,Z960⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5205 u79 79),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2591 49),Z5733,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3318,(R Z7120 u92 92),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3587,(R Z7580 u92 92),(R u65 Z29 65)⟩,⟨Z1147,Z4491,Z1147,Z1147⟩,⟨(R u103 Z2022 103),Z5336,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨(R u103 Z2823 103),(R Z6354 u24 24),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z3824,(R Z7747 u64 64),(R (R Z297 u78 78) u102 102)⟩,⟨(R u93 Z1293 93),Z4693,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u108 Z2269 108),Z5472,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u126 Z2978 126),(R (R Z6773 u68 68) u75 75),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨(R (R u14 (R Z696 u13 13) 14) u46 46),Z4046,(R (R u14 (R Z696 u13 13) 14) u46 46),(R (R u14 (R Z696 u13 13) 14) u46 46)⟩,⟨(R u93 Z1486 93),Z4832,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2498 49),Z5605,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨(R u108 Z3092 108),Z6965,(R u108 Z3092 108),(R u108 Z3092 108)⟩⟩,⟨⟨Z989,Z4344,Z989,Z989⟩,⟨Z1789,(R Z5225 u79 79),Z1789,Z1789⟩,⟨Z2645,Z5771,Z2645,Z2645⟩,⟨Z3359,(R Z7249 u74 74),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3641,(R (R Z7639 u24 24) u92 92),(R u65 Z68 65)⟩,⟨Z1186,Z4516,Z1186,Z1186⟩,⟨Z2048,Z5368,Z2048,Z2048⟩,⟨(R (R Z2864 u24 24) u64 64),(R Z6474 u24 24),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u103 Z333 103),Z3861,Z7810,(R u103 Z333 103)⟩,⟨(R (R Z1354 u74 74) u92 92),(R Z4768 u79 79),(R (R Z1354 u74 74) u92 92),(R (R Z1354 u74 74) u92 92)⟩,⟨(R u108 Z2289 108),Z5515,(R u108 Z2289 108),(R u108 Z2289 108)⟩,⟨Z3006,(R (R Z6825 u24 24) u68 68),Z3006,Z3006⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4212 u79 79),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1527 93),Z4856,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2519 113),Z5649,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R Z3232 u64 64),(R Z6988 u92 92),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z1019,Z4373,Z1019,Z1019⟩,⟨Z1831,(R Z5247 u79 79),Z1831,Z1831⟩,⟨Z2671,Z5853,Z2671,Z2671⟩,⟨Z3430,(R (R Z7345 u75 75) u92 92),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3708,(R Z7676 u24 24),(R u65 Z130 65)⟩,⟨Z1232,Z4540,Z1232,Z1232⟩,⟨(R u109 Z2110 109),Z5420,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2882,(R Z6567 u64 64),Z2882,Z2882⟩⟩,⟨⟨(R u80 Z387 80),(R Z3984 u79 79),(R u80 Z387 80),(R u80 Z387 80)⟩,⟨(R Z1381 u31 31),Z4789,(R Z1381 u31 31),(R Z1381 u31 31)⟩,⟨(R (R u109 Z2328 109) u125 125),Z5538,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,⟨Z3034,(R Z6854 u68 68),Z3034,Z3034⟩⟩,⟨⟨Z924,(R Z4251 u79 79),Z924,Z924⟩,⟨(R (R (R Z1629 u16 16) u31 31) u64 64),Z4893,(R (R (R Z1629 u16 16) u31 31) u64 64),(R (R (R Z1629 u16 16) u31 31) u64 64)⟩,⟨(R u113 Z2553 113),Z5689,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨(R u126 Z3293 126),(R (R Z7041 u24 24) u74 74),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u93 Z1076 93),Z4408,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u108 Z1861 108),(R Z5272 u79 79),(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R Z2731 u125 125),(R (R Z5982 u24 24) u68 68),(R Z2731 u125 125),(R Z2731 u125 125)⟩,⟨Z3495,(R Z7502 u24 24),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3564,Z7543,(R u1 Z16 1)⟩,⟨Z1132,Z4456,Z1132,Z1132⟩,⟨(R (R u38 Z1949 38) u46 46),Z5315,(R (R u38 Z1949 38) u46 46),(R (R u38 Z1949 38) u46 46)⟩,⟨Z2802,(R Z6122 u24 24),Z2802,Z2802⟩⟩,⟨⟨(R u38 (R u14 Z256 14) 38),Z3764,(R (R Z7722 u64 64) u92 92),(R u38 (R u14 Z256 14) 38)⟩,⟨Z1252,Z4660,Z1252,Z1252⟩,⟨(R Z2187 u74 74),Z5450,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨(R u113 Z2939 113),(R Z6722 u68 68),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z530,Z4027,Z530,Z530⟩,⟨Z1428,Z4815,Z1428,Z1428⟩,⟨(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),Z5585,(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64)⟩,⟨(R (R Z3075 u44 44) u64 64),(R (R Z6920 u24 24) u75 75),(R (R Z3075 u44 44) u64 64),(R (R Z3075 u44 44) u64 64)⟩⟩,⟨⟨Z969,Z4316,Z969,Z969⟩,⟨(R u38 Z1730 38),(R Z5210 u79 79),(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨(R u113 Z2605 113),Z5738,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3323,(R Z7151 u64 64),Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z35,Z3595,(R Z7596 u64 64),Z35⟩,⟨Z1164,Z4495,Z1164,Z1164⟩,⟨(R u103 Z2026 103),Z5348,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u103 Z2830 103),(R Z6399 u64 64),(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z302,Z3829,(R Z7762 u64 64),Z302⟩,⟨Z1309,Z4697,Z1309,Z1309⟩,⟨(R u108 Z2274 108),Z5495,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u126 Z2985 126),(R Z6798 u68 68),(R u126 Z2985 126),(R u126 Z2985 126)⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),(R Z4192 u79 79),(R u80 (R u76 Z820 76) 80),(R u80 (R u76 Z820 76) 80)⟩,⟨(R u93 Z1491 93),Z4837,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2507 113),Z5613,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z6973 u24 24),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z997,Z4352,Z997,Z997⟩,⟨(R u103 Z1808 103),(R Z5231 u79 79),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2651,Z5779,Z2651,Z2651⟩,⟨Z3392,(R (R Z7282 u64 64) u74 74),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3647,(R Z7643 u24 24),(R u1 Z89 1)⟩,⟨Z1193,Z4528,Z1193,Z1193⟩,⟨(R u103 Z2062 103),Z5376,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2868,(R (R Z6490 u24 24) u64 64),Z2868,Z2868⟩⟩,⟨⟨(R Z347 u79 79),Z3868,(R Z7817 u64 64),(R Z347 u79 79)⟩,⟨(R Z1358 u74 74),(R Z4772 u79 79),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u45 Z2306 45),Z5520,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3011,(R (R Z6829 u68 68) u92 92),Z3011,Z3011⟩⟩,⟨⟨Z897,(R Z4228 u79 79),Z897,Z897⟩,⟨(R u126 (R u93 Z1533 93) 126),Z4863,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u49 Z2524 49),Z5657,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3242,(R Z7000 u64 64),Z3242,Z3242⟩⟩,⟨⟨(R Z1038 u68 68),Z4379,(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨(R Z1842 u44 44),(R Z5254 u79 79),(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨Z2675,Z5859,Z2675,Z2675⟩,⟨Z3455,(R (R Z7361 u64 64) u75 75),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z160,Z3716,(R Z7683 u24 24),Z160⟩,⟨Z1236,Z4549,Z1236,Z1236⟩,⟨(R u109 Z2122 109),Z5427,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2886,(R Z6599 u64 64),Z2886,Z2886⟩⟩,⟨⟨(R u80 Z394 80),Z3991,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨(R Z1386 u31 31),Z4795,(R Z1386 u31 31),(R Z1386 u31 31)⟩,⟨(R u45 Z2383 45),Z5546,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3042,(R Z6861 u68 68),Z3042,Z3042⟩⟩,⟨⟨Z929,Z4257,Z929,Z929⟩,⟨(R u80 Z1642 80),Z4898,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u113 Z2557 113),Z5698,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3298,Z7087,Z3298,Z3298⟩⟩,⟨⟨(R u93 Z1088 93),Z4418,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u45 (R u38 Z1880 38) 45),(R Z5292 u79 79),(R u45 (R u38 Z1880 38) 45),(R u45 (R u38 Z1880 38) 45)⟩,⟨(R u38 Z2750 38),(R Z5994 u68 68),(R u38 Z2750 38),(R u38 Z2750 38)⟩,⟨Z3503,(R Z7507 u24 24),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3572,Z7559,(R u65 Z21 65)⟩,⟨Z1137,Z4468,Z1137,Z1137⟩,⟨(R u103 Z2008 103),Z5324,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨Z2815,(R Z6166 u64 64),Z2815,Z2815⟩⟩,⟨⟨(R u14 Z264 14),Z3773,(R (R Z7731 u64 64) u92 92),(R u14 Z264 14)⟩,⟨(R u29 Z1260 29),Z4673,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2209,Z5457,Z2209,Z2209⟩,⟨Z2950,(R (R Z6736 u24 24) u68 68),Z2950,Z2950⟩⟩,⟨⟨(R Z536 u12 12),Z4032,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R Z1438 u12 12),Z4821,(R Z1438 u12 12),(R Z1438 u12 12)⟩,⟨(R u108 Z2478 108),Z5593,(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨Z3079,Z6949,Z3079,Z3079⟩⟩,⟨⟨Z979,Z4322,Z979,Z979⟩,⟨(R Z1760 u102 102),(R Z5216 u79 79),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u113 Z2615 113),Z5743,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3335,(R (R Z7203 u24 24) u74 74),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3615,(R Z7622 u64 64),(R u1 Z39 1)⟩,⟨(R (R Z1172 u24 24) u31 31),Z4501,(R (R Z1172 u24 24) u31 31),(R (R Z1172 u24 24) u31 31)⟩,⟨Z2030,Z5353,Z2030,Z2030⟩,⟨Z2835,Z6430,Z2835,Z2835⟩⟩,⟨⟨Z308,Z3837,Z7774,Z308⟩,⟨Z1323,Z4706,Z1323,Z1323⟩,⟨(R u108 Z2279 108),Z5500,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨(R u126 Z2990 126),(R (R Z6807 u68 68) u92 92),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩,⟨⟨(R u80 (R (R Z827 u78 78) u79 79) 80),(R Z4200 u79 79),(R u80 (R (R Z827 u78 78) u79 79) 80),(R u80 (R (R Z827 u78 78) u79 79) 80)⟩,⟨(R (R u93 Z1499 93) u125 125),Z4844,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u113 Z2511 113),Z5638,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u126 Z3198 126),(R Z6978 u24 24),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z1004,Z4358,Z1004,Z1004⟩,⟨Z1818,(R Z5236 u79 79),Z1818,Z1818⟩,⟨Z2660,Z5785,Z2660,Z2660⟩,⟨Z3412,(R Z7312 u75 75),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3654,(R Z7652 u24 24),(R u1 Z99 1)⟩,⟨Z1197,Z4532,Z1197,Z1197⟩,⟨(R u103 Z2066 103),Z5398,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨Z2872,(R Z6510 u92 92),Z2872,Z2872⟩⟩,⟨⟨Z360,Z3882,Z7844,Z360⟩,⟨Z1363,(R Z4778 u79 79),Z1363,Z1363⟩,⟨(R u109 Z2315 109),Z5527,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3023,(R (R (R Z6838 u64 64) u68 68) u92 92),Z3023,Z3023⟩⟩,⟨⟨Z904,(R Z4234 u79 79),Z904,Z904⟩,⟨(R u93 Z1583 93),Z4883,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2529 49),Z5662,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3255,Z7013,Z3255,Z3255⟩⟩,⟨⟨Z1042,Z4396,Z1042,Z1042⟩,⟨(R u108 Z1846 108),(R Z5261 u79 79),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2679,Z5870,Z2679,Z2679⟩,⟨Z3462,(R Z7390 u75 75),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3733,(R Z7689 u92 92),(R Z165 u12 12)⟩,⟨Z1240,Z4571,Z1240,Z1240⟩,⟨Z2145,Z5432,Z2145,Z2145⟩,⟨Z2890,Z6654,Z2890,Z2890⟩⟩,⟨⟨(R u1 Z408 1),Z3996,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1408 u92 92),Z4800,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 Z2395 45),Z5567,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3046,(R Z6876 u68 68),Z3046,Z3046⟩⟩,⟨⟨Z933,Z4274,Z933,Z933⟩,⟨(R Z1654 u92 92),(R Z5194 u79 79),(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨(R u49 Z2577 49),Z5704,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨(R u126 Z3302 126),(R (R Z7107 u24 24) u92 92),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z1112,Z4425,Z1112,Z1112⟩,⟨(R u38 Z1925 38),(R Z5297 u79 79),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u126 Z2769 126),(R (R Z6026 u64 64) u68 68),(R u126 Z2769 126),(R u126 Z2769 126)⟩,⟨Z3521,(R (R Z7511 u24 24) u64 64),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3581,(R Z7572 u24 24),(R u65 Z25 65)⟩,⟨Z1143,Z4472,Z1143,Z1143⟩,⟨(R u103 Z2015 103),Z5329,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u103 Z2819 103),(R Z6214 u74 74),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z285,Z3799,(R Z7740 u64 64),Z285⟩,⟨(R u93 Z1281 93),Z4683,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u108 Z2217 108),Z5461,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z2966,(R (R (R Z6767 u24 24) u68 68) u75 75),Z2966,Z2966⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4036,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u29 Z1477 29),Z4826,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2490 49),Z5601,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u108 Z3084 108),(R Z6958 u64 64),(R u108 Z3084 108),(R u108 Z3084 108)⟩⟩,⟨⟨Z984,Z4328,Z984,Z984⟩,⟨Z1765,(R Z5221 u79 79),Z1765,Z1765⟩,⟨Z2628,Z5749,Z2628,Z2628⟩,⟨Z3351,(R (R (R Z7227 u24 24) u74 74) u92 92),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3619,(R (R Z7634 u24 24) u92 92),(R u1 Z43 1)⟩,⟨Z1179,Z4512,Z1179,Z1179⟩,⟨(R u38 Z2044 38),Z5362,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨Z2846,(R Z6458 u24 24),Z2846,Z2846⟩⟩,⟨⟨(R Z323 u39 39),Z3856,(R Z7790 u64 64),(R Z323 u39 39)⟩,⟨Z1330,Z4719,Z1330,Z1330⟩,⟨(R u108 (R u76 Z2284 76) 108),Z5507,(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨Z3000,(R (R Z6819 u24 24) u68 68),Z3000,Z3000⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4207 u79 79),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z4849,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u113 Z2515 113),Z5643,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R u126 (R Z3207 u125 125) 126),(R Z6982 u92 92),(R u126 (R Z3207 u125 125) 126),(R u126 (R Z3207 u125 125) 126)⟩⟩,⟨⟨(R Z1011 u24 24),Z4367,(R Z1011 u24 24),(R Z1011 u24 24)⟩,⟨Z1824,(R Z5242 u79 79),Z1824,Z1824⟩,⟨Z2665,Z5843,Z2665,Z2665⟩,⟨Z3422,(R (R Z7337 u24 24) u75 75),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3674,(R Z7664 u24 24),(R u1 Z103 1)⟩,⟨Z1228,Z4536,Z1228,Z1228⟩,⟨Z2083,Z5411,Z2083,Z2083⟩,⟨Z2877,(R (R Z6530 u64 64) u92 92),Z2877,Z2877⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z3886,(R Z7851 u64 64),(R (R Z378 u16 16) u24 24)⟩,⟨Z1374,(R Z4783 u79 79),Z1374,Z1374⟩,⟨(R u109 Z2321 109),Z5532,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3030,(R Z6846 u68 68),Z3030,Z3030⟩⟩,⟨⟨Z920,(R Z4240 u79 79),Z920,Z920⟩,⟨(R Z1604 u79 79),Z4888,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨(R u113 Z2549 113),Z5668,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R Z3261 u125 125),Z7029,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨(R u29 Z1056 29),Z4402,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R u108 Z1852 108),(R Z5265 u79 79),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨Z2705,(R Z5954 u68 68),Z2705,Z2705⟩,⟨Z3467,Z7493,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3741,(R (R Z7704 u64 64) u92 92),(R u1 Z207 1)⟩,⟨Z1244,Z4576,Z1244,Z1244⟩,⟨(R (R Z2159 u44 44) u46 46),Z5438,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R u49 Z2895 49),Z6682,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u14 Z466 14),Z4004,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1414,Z4806,Z1414,Z1414⟩,⟨(R u109 (R u103 Z2419 103) 109),Z5573,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3050,(R Z6889 u24 24),Z3050,Z3050⟩⟩,⟨⟨Z953,Z4295,Z953,Z953⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5198 u79 79),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2587 49),Z5713,(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨(R u126 Z3306 126),(R Z7113 u24 24),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z1119 u24 24),Z4431,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u38 Z1934 38),(R Z5302 u79 79),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u126 Z2778 126),(R Z6054 u24 24),(R u126 Z2778 126),(R u126 Z2778 126)⟩,⟨Z3533,Z7523,Z3533,Z3533⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3555,Z7540,(R u1 Z7 1)⟩,⟨Z1127,Z4450,Z1127,Z1127⟩,⟨(R (R u38 Z1945 38) u46 46),(R Z5309 u79 79),(R (R u38 Z1945 38) u46 46),(R (R u38 Z1945 38) u46 46)⟩,⟨Z2792,Z6082,Z2792,Z2792⟩⟩,⟨⟨Z247,Z3761,(R (R Z7711 u64 64) u92 92),Z247⟩,⟨Z1249,Z4653,Z1249,Z1249⟩,⟨(R u108 Z2173 108),Z5447,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u113 Z2928 113),(R Z6718 u68 68),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z524,Z4022,Z524,Z524⟩,⟨Z1422,Z4812,Z1422,Z1422⟩,⟨(R (R (R Z2457 u16 16) u44 44) u46 46),Z5580,(R (R (R Z2457 u16 16) u44 44) u46 46),(R (R (R Z2457 u16 16) u44 44) u46 46)⟩,⟨Z3067,(R Z6909 u74 74),Z3067,Z3067⟩⟩,⟨⟨Z962,Z4312,Z962,Z962⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5207 u79 79),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2602 113),Z5734,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3319,(R Z7122 u92 92),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3589,(R Z7582 u92 92),(R u65 Z30 65)⟩,⟨Z1148,Z4492,Z1148,Z1148⟩,⟨(R u103 Z2023 103),Z5337,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u103 Z2827 103),(R Z6358 u92 92),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z3825,Z7757,(R (R Z298 u78 78) u102 102)⟩,⟨(R u93 Z1299 93),Z4694,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u108 Z2270 108),Z5489,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u126 Z2979 126),(R Z6793 u68 68),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨(R (R (R Z745 u13 13) u16 16) u31 31),Z4047,(R (R (R Z745 u13 13) u16 16) u31 31),(R (R (R Z745 u13 13) u16 16) u31 31)⟩,⟨(R u93 Z1487 93),Z4833,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u49 Z2502 49),Z5607,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨(R u108 Z3095 108),(R Z6970 u64 64),(R u108 Z3095 108),(R u108 Z3095 108)⟩⟩,⟨⟨Z991,Z4349,Z991,Z991⟩,⟨(R Z1791 u39 39),(R Z5228 u79 79),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2646,Z5773,Z2646,Z2646⟩,⟨Z3382,(R (R Z7256 u64 64) u74 74),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3642,(R (R Z7640 u24 24) u92 92),(R u65 Z71 65)⟩,⟨Z1187,Z4525,Z1187,Z1187⟩,⟨Z2049,Z5369,Z2049,Z2049⟩,⟨(R (R Z2865 u24 24) u64 64),(R Z6478 u24 24),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨(R u103 Z336 103),Z3863,(R Z7811 u64 64),(R u103 Z336 103)⟩,⟨(R Z1355 u92 92),(R Z4769 u79 79),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u45 Z2302 45),Z5516,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3007,(R (R Z6826 u24 24) u68 68),Z3007,Z3007⟩⟩,⟨⟨Z883,(R Z4215 u79 79),Z883,Z883⟩,⟨(R u93 Z1528 93),Z4858,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2520 113),Z5651,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨(R (R Z3233 u31 31) u64 64),(R Z6990 u92 92),(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩,⟨⟨Z1022,Z4374,Z1022,Z1022⟩,⟨Z1834,(R Z5248 u79 79),Z1834,Z1834⟩,⟨Z2672,Z5854,Z2672,Z2672⟩,⟨Z3451,(R (R (R Z7352 u64 64) u75 75) u92 92),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u75 75),Z3710,(R (R Z7677 u24 24) u64 64),(R (R Z139 u68 68) u75 75)⟩,⟨Z1233,Z4542,Z1233,Z1233⟩,⟨(R u109 Z2115 109),Z5424,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2883,Z6578,Z2883,Z2883⟩⟩,⟨⟨(R u80 Z388 80),Z3986,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨(R Z1382 u31 31),Z4792,(R Z1382 u31 31),(R Z1382 u31 31)⟩,⟨(R u126 (R u109 Z2358 109) 126),Z5539,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,⟨Z3037,(R (R Z6855 u64 64) u68 68),Z3037,Z3037⟩⟩,⟨⟨Z926,(R Z4252 u79 79),Z926,Z926⟩,⟨(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64),Z4894,(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64),(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64)⟩,⟨(R u113 Z2554 113),Z5690,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨(R u126 Z3294 126),(R Z7083 u24 24),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u93 Z1077 93),Z4409,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1867 u68 68),(R Z5273 u79 79),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨Z2734,(R (R Z5983 u24 24) u68 68),Z2734,Z2734⟩,⟨Z3498,(R Z7503 u24 24),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3566,Z7544,(R u1 Z18 1)⟩,⟨Z1133,Z4458,Z1133,Z1133⟩,⟨(R (R u38 Z1950 38) u46 46),Z5316,(R (R u38 Z1950 38) u46 46),(R (R u38 Z1950 38) u46 46)⟩,⟨Z2805,Z6138,Z2805,Z2805⟩⟩,⟨⟨(R u14 Z261 14),Z3765,(R Z7725 u92 92),(R u14 Z261 14)⟩,⟨Z1253,Z4663,Z1253,Z1253⟩,⟨Z2189,Z5451,Z2189,Z2189⟩,⟨(R Z2942 u125 125),(R Z6723 u68 68),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z531,Z4029,Z531,Z531⟩,⟨Z1431,Z4816,Z1431,Z1431⟩,⟨(R u108 (R u80 Z2468 80) 108),Z5587,(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩,⟨(R Z3076 u44 44),Z6946,(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨Z970,Z4318,Z970,Z970⟩,⟨(R u38 Z1731 38),(R Z5211 u79 79),(R u38 Z1731 38),(R u38 Z1731 38)⟩,⟨(R u113 Z2612 113),Z5739,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3325,(R Z7162 u64 64),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3596,Z7606,(R u1 Z36 1)⟩,⟨Z1167,Z4496,Z1167,Z1167⟩,⟨(R u103 Z2027 103),Z5349,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨Z2831,(R Z6402 u24 24),Z2831,Z2831⟩⟩,⟨⟨Z303,Z3830,(R Z7768 u64 64),Z303⟩,⟨Z1310,Z4699,Z1310,Z1310⟩,⟨(R u108 (R u76 Z2275 76) 108),Z5496,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨Z2987,(R Z6800 u68 68),Z2987,Z2987⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),(R Z4194 u79 79),(R u80 (R u76 Z821 76) 80),(R u80 (R u76 Z821 76) 80)⟩,⟨(R u93 Z1493 93),Z4838,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2508 113),Z5614,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z6974 u24 24),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z998,Z4354,Z998,Z998⟩,⟨(R u103 Z1809 103),(R Z5232 u79 79),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2652,Z5780,Z2652,Z2652⟩,⟨Z3393,(R Z7285 u74 74),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3649,(R Z7644 u24 24),(R u1 Z90 1)⟩,⟨Z1194,Z4529,Z1194,Z1194⟩,⟨(R u103 Z2063 103),Z5377,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨Z2869,(R Z6495 u92 92),Z2869,Z2869⟩⟩,⟨⟨Z353,Z3875,Z7835,Z353⟩,⟨(R (R Z1359 u74 74) u92 92),(R Z4773 u79 79),(R (R Z1359 u74 74) u92 92),(R (R Z1359 u74 74) u92 92)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u46 46),Z5521,(R (R u45 (R Z2312 u13 13) 45) u46 46),(R (R u45 (R Z2312 u13 13) 45) u46 46)⟩,⟨Z3016,(R (R Z6830 u68 68) u92 92),Z3016,Z3016⟩⟩,⟨⟨Z898,(R Z4231 u79 79),Z898,Z898⟩,⟨(R u126 (R u93 Z1535 93) 126),Z4864,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u49 Z2525 49),Z5658,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3243,Z7010,Z3243,Z3243⟩⟩,⟨⟨(R (R Z1039 u68 68) u92 92),Z4380,(R (R Z1039 u68 68) u92 92),(R (R Z1039 u68 68) u92 92)⟩,⟨(R Z1843 u44 44),(R Z5255 u79 79),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨Z2676,Z5863,Z2676,Z2676⟩,⟨Z3456,(R Z7371 u75 75),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3718,(R (R Z7684 u24 24) u64 64),(R Z162 u12 12)⟩,⟨Z1237,Z4550,Z1237,Z1237⟩,⟨(R u109 Z2128 109),Z5428,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2887,Z6610,Z2887,Z2887⟩⟩,⟨⟨Z395,Z3992,Z395,Z395⟩,⟨Z1401,Z4796,Z1401,Z1401⟩,⟨(R u45 Z2385 45),Z5548,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3043,(R (R Z6862 u64 64) u68 68),Z3043,Z3043⟩⟩,⟨⟨Z930,Z4258,Z930,Z930⟩,⟨(R u80 Z1646 80),Z4900,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u113 Z2558 113),Z5699,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3299,Z7089,Z3299,Z3299⟩⟩,⟨⟨Z1091,Z4419,Z1091,Z1091⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z5293 u79 79),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u38 Z2753 38),(R Z5998 u68 68),(R u38 Z2753 38),(R u38 Z2753 38)⟩,⟨Z3505,(R Z7508 u24 24),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3574,(R Z7560 u64 64),(R u65 Z22 65)⟩,⟨Z1139,Z4469,Z1139,Z1139⟩,⟨(R u103 Z2009 103),Z5326,(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u103 Z2816 103),(R Z6178 u74 74),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u38 (R u14 Z265 14) 38),Z3774,(R (R Z7732 u64 64) u92 92),(R u38 (R u14 Z265 14) 38)⟩,⟨(R u29 Z1261 29),Z4675,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R Z2210 u44 44),Z5458,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z2960,(R (R Z6737 u68 68) u92 92),Z2960,Z2960⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4033,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1469 29),Z4822,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u108 (R u80 Z2479 80) 108),Z5594,(R u108 (R u80 Z2479 80) 108),(R u108 (R u80 Z2479 80) 108)⟩,⟨Z3080,Z6950,Z3080,Z3080⟩⟩,⟨⟨Z980,Z4324,Z980,Z980⟩,⟨(R Z1761 u102 102),(R Z5217 u79 79),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2616 113),Z5744,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3337,(R (R Z7204 u74 74) u92 92),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3616,Z7625,(R u1 Z40 1)⟩,⟨(R (R Z1173 u24 24) u31 31),Z4504,(R (R Z1173 u24 24) u31 31),(R (R Z1173 u24 24) u31 31)⟩,⟨(R u38 Z2041 38),Z5356,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨Z2840,(R (R Z6450 u24 24) u92 92),Z2840,Z2840⟩⟩,⟨⟨Z314,Z3843,(R Z7775 u64 64),Z314⟩,⟨Z1327,Z4707,Z1327,Z1327⟩,⟨(R u108 Z2280 108),Z5502,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u126 Z2991 126),(R Z6812 u68 68),(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4202 u79 79),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1500,Z4845,Z1500,Z1500⟩,⟨(R u113 Z2512 113),Z5639,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R u126 Z3201 126),(R Z6979 u24 24),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z1005,Z4360,Z1005,Z1005⟩,⟨Z1819,(R Z5237 u79 79),Z1819,Z1819⟩,⟨Z2661,Z5787,Z2661,Z2661⟩,⟨Z3413,(R (R Z7320 u24 24) u75 75),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3656,(R Z7654 u24 24),(R u1 Z100 1)⟩,⟨Z1198,Z4533,Z1198,Z1198⟩,⟨Z2075,Z5403,Z2075,Z2075⟩,⟨Z2873,(R Z6511 u92 92),Z2873,Z2873⟩⟩,⟨⟨Z366,Z3883,Z7846,Z366⟩,⟨Z1368,(R Z4779 u79 79),Z1368,Z1368⟩,⟨(R u109 Z2317 109),Z5528,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3026,(R Z6839 u68 68),Z3026,Z3026⟩⟩,⟨⟨Z906,(R Z4235 u79 79),Z906,Z906⟩,⟨(R u93 Z1590 93),Z4884,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2530 49),Z5665,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R Z3258 u125 125),Z7014,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R u29 Z1044 29),Z4397,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1847,(R Z5262 u79 79),Z1847,Z1847⟩,⟨Z2680,(R Z5887 u74 74),Z2680,Z2680⟩,⟨Z3463,(R Z7489 u24 24),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3735,(R Z7691 u92 92),(R Z166 u12 12)⟩,⟨Z1241,Z4572,Z1241,Z1241⟩,⟨Z2156,Z5433,Z2156,Z2156⟩,⟨Z2891,Z6658,Z2891,Z2891⟩⟩,⟨⟨(R u1 Z420 1),Z3997,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R (R Z1409 u75 75) u92 92),Z4801,(R (R Z1409 u75 75) u92 92),(R (R Z1409 u75 75) u92 92)⟩,⟨(R u45 Z2398 45),Z5569,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3047,(R (R Z6877 u64 64) u68 68),Z3047,Z3047⟩⟩,⟨⟨Z934,Z4276,Z934,Z934⟩,⟨Z1659,(R Z5195 u79 79),Z1659,Z1659⟩,⟨(R u49 Z2578 49),Z5710,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨(R u126 Z3303 126),(R Z7108 u24 24),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z1114,Z4426,Z1114,Z1114⟩,⟨(R u38 Z1928 38),(R Z5298 u79 79),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u126 Z2771 126),(R (R Z6027 u64 64) u68 68),(R u126 Z2771 126),(R u126 Z2771 126)⟩,⟨Z3527,(R Z7514 u92 92),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3582,(R Z7575 u24 24),(R u65 Z26 65)⟩,⟨Z1144,Z4473,Z1144,Z1144⟩,⟨(R u103 Z2016 103),Z5330,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2820,(R (R Z6246 u24 24) u75 75),Z2820,Z2820⟩⟩,⟨⟨(R Z294 u78 78),Z3800,Z7742,(R Z294 u78 78)⟩,⟨(R u93 Z1286 93),Z4684,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u108 Z2220 108),Z5463,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R Z2968 u62 62),(R (R (R Z6768 u68 68) u75 75) u92 92),(R Z2968 u62 62),(R Z2968 u62 62)⟩⟩,⟨⟨(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),Z4038,(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u31 31),Z4827,(R (R u29 (R Z1483 u13 13) 29) u31 31),(R (R u29 (R Z1483 u13 13) 29) u31 31)⟩,⟨(R u49 Z2492 49),Z5602,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R u108 Z3086 108),(R Z6959 u24 24),(R u108 Z3086 108),(R u108 Z3086 108)⟩⟩,⟨⟨Z985,Z4331,Z985,Z985⟩,⟨Z1773,(R Z5222 u79 79),Z1773,Z1773⟩,⟨Z2633,Z5751,Z2633,Z2633⟩,⟨Z3352,(R (R (R Z7237 u24 24) u64 64) u74 74),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3620,(R (R Z7635 u24 24) u92 92),(R u1 Z44 1)⟩,⟨Z1180,Z4513,Z1180,Z1180⟩,⟨(R u38 Z2045 38),Z5363,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R Z2861 u64 64),(R Z6459 u24 24),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z329,Z3857,Z7803,Z329⟩,⟨Z1332,Z4720,Z1332,Z1332⟩,⟨(R u108 (R u76 Z2286 76) 108),Z5509,(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,⟨Z3002,(R (R Z6820 u24 24) u68 68),Z3002,Z3002⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4208 u79 79),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1505 29),Z4852,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2516 113),Z5644,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R u126 (R Z3208 u125 125) 126),(R Z6983 u92 92),(R u126 (R Z3208 u125 125) 126),(R u126 (R Z3208 u125 125) 126)⟩⟩,⟨⟨(R Z1014 u24 24),Z4368,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1825,(R Z5243 u79 79),Z1825,Z1825⟩,⟨Z2667,Z5844,Z2667,Z2667⟩,⟨Z3424,(R (R Z7341 u24 24) u75 75),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3675,(R Z7665 u24 24),(R u1 Z104 1)⟩,⟨Z1229,Z4537,Z1229,Z1229⟩,⟨(R u45 Z2084 45),Z5414,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2878,(R (R Z6531 u64 64) u92 92),Z2878,Z2878⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z3954,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1375,Z4785,Z1375,Z1375⟩,⟨(R u109 Z2322 109),Z5535,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3031,(R (R Z6847 u64 64) u68 68),Z3031,Z3031⟩⟩,⟨⟨Z921,(R Z4243 u79 79),Z921,Z921⟩,⟨Z1606,Z4889,Z1606,Z1606⟩,⟨(R u113 Z2550 113),Z5669,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨(R Z3263 u125 125),(R Z7030 u64 64),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u29 Z1057 29),Z4403,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R u108 Z1855 108),(R Z5267 u79 79),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u113 Z2708 113),(R Z5958 u68 68),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3488,Z7495,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3756,(R Z7706 u92 92),(R u65 Z221 65)⟩,⟨Z1245,Z4577,Z1245,Z1245⟩,⟨(R Z2161 u46 46),Z5439,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u49 Z2908 49),Z6683,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u14 Z476 14),Z4006,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1415,Z4807,Z1415,Z1415⟩,⟨(R u109 Z2420 109),Z5574,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3052,(R Z6890 u92 92),Z3052,Z3052⟩⟩,⟨⟨Z954,Z4296,Z954,Z954⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5202 u79 79),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2588 49),Z5714,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3308,(R Z7115 u24 24),Z3308,Z3308⟩⟩,⟨⟨(R Z1121 u24 24),Z4443,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u38 Z1936 38),(R Z5303 u79 79),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R Z2783 u102 102),(R Z6055 u24 24),(R Z2783 u102 102),(R Z2783 u102 102)⟩,⟨Z3536,Z7527,Z3536,Z3536⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40651 ok40651)
