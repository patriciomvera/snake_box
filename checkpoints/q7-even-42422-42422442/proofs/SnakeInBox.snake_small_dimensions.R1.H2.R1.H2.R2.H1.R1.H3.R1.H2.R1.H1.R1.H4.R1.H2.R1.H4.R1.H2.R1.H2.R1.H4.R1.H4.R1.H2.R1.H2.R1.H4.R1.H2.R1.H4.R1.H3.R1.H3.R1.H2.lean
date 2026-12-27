import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1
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
private def s26682 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 138551552344080) (lf 57349) (lf 57349)) (node (lf 101716168319113) (lf 9297942731852075089960) (lf 101716168319113) (lf 101716168319113)) (node (lf 100344237589254090412032012) (lf 138005084799056) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 13651122103080490516530)) (node (node (lf 13355901063) (lf 98966985769012) (lf 13355901063) (lf 13355901063)) (node (lf 12282405043) (lf 7896161321232462676012) (lf 12282405043) (lf 12282405043)) (node (lf 65426915254295) (lf 738668409583337486) (lf 65426915254295) (lf 65426915254295)) (lf 1711436585126035516)) (node (node (lf 10134659219) (lf 116553869934608) (lf 10134659219) (lf 10134659219)) (node (lf 101717040857256) (lf 9298077847537477845046) (lf 101717040857256) (lf 101717040857256)) (node (lf 12986944728738600517712) (lf 1153049060304551992) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3309873)) (node (node (lf 1466531) (lf 117654187327504) (lf 1466531) (lf 1466531)) (node (lf 117111478853765) (lf 1130511268542185492) (lf 117111478853765) (lf 117111478853765)) (lf 16040911015) (lf 3309929))) (node (node (node (lf 1335431) (lf 117660831105054) (lf 1335431) (lf 1335431)) (node (lf 15771984011) (lf 92365419708456) (lf 15771984011) (lf 15771984011)) (node (lf 16040845511) (lf 1108015258624950299) (lf 16040845511) (lf 16040845511)) (lf 139104664576181)) (node (node (lf 13490266249) (lf 112161125400640) (lf 13490266249) (lf 13490266249)) (node (lf 101716973625493) (lf 819750796135940142) (lf 101716973625493) (lf 101716973625493)) (node (lf 53332287348821) (lf 9076861016248450646038) (lf 53332287348821) (lf 53332287348821)) (lf 3195139)) (node (node (lf 1482901) (lf 810742494416699408) (lf 1482901) (lf 1482901)) (node (lf 2056363) (lf 117654187327552) (lf 2056363) (lf 2056363)) (node (lf 1990885) (lf 108857557385286) (lf 1990885) (lf 1990885)) (lf 3547567)) (node (node (lf 8412490009117514285188) (lf 963864884028997662) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15503777927) (lf 1130534358420930582) (lf 15503777927) (lf 15503777927)) (lf 7449976939) (lf 3424633))) (node (node (node (lf 4630683653) (lf 918841537642201128) (lf 4630683653) (lf 4630683653)) (node (lf 1433647) (lf 6715398563727063498796) (lf 1433647) (lf 1433647)) (node (lf 5839167571) (lf 1153011673687425032) (lf 5839167571) (lf 5839167571)) (lf 7986896983)) (node (node (lf 13758472331) (lf 918844288233209928) (lf 13758472331) (lf 13758472331)) (node (lf 65424633258007) (lf 1135002771931267118) (lf 65424633258007) (lf 65424633258007)) (node (lf 1827037) (lf 90165859713060) (lf 1827037) (lf 1827037)) (lf 3326217)) (node (node (lf 14429642899) (lf 95663954444304) (lf 14429642899) (lf 14429642899)) (node (lf 4362592303) (lf 1130511267736879112) (lf 4362592303) (lf 4362592303)) (node (lf 7852630117) (lf 140753863868496) (lf 7852630117) (lf 7852630117)) (lf 3375437)) (node (node (lf 6715398561535624495238) (lf 100059853537310) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 57730333745221) (lf 140754334040102) (lf 57730333745221) (lf 57730333745221)) (lf 15906726093) (lf 3506559))) (node (node (node (lf 2617319431) (lf 963877534184423468) (lf 2617319431) (lf 2617319431)) (node (lf 8781505959233624260750) (lf 7822239236948668891180) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 102762974726248130400518164) (lf 1153030365385375752) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 7986683961)) (node (node (lf 11745222791) (lf 1135023662652096579) (lf 11745222791) (lf 11745222791)) (node (lf 9076626847213796245654) (lf 7896161325630509187124) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8389369941) (lf 891803991590617126) (lf 8389369941) (lf 8389369941)) (lf 3490079)) (node (node (lf 253979) (lf 1135007169977434128) (lf 253979) (lf 253979)) (node (lf 614467) (lf 137998105182220) (lf 614467) (lf 614467)) (lf 1892455) (lf 3490139)) (node (node (lf 3825541157) (lf 1135024762163740702) (lf 3825541157) (lf 3825541157)) (node (lf 1044945627757707400) (lf 1130534361507938372) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 1958123) (lf 4295254032)))) (node (node (node (node (lf 286727) (lf 98960543219742) (lf 286727) (lf 286727)) (node (lf 828755251310133384) (lf 7822230227550390878248) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 112713566560397) (lf 138004547862616) (lf 112713566560397) (lf 112713566560397)) (lf 16577880275)) (node (node (lf 22541129293831) (lf 98962489499700) (lf 22541129293831) (lf 22541129293831)) (node (lf 16308953267) (lf 1135001672419639340) (lf 16308953267) (lf 16308953267)) (node (lf 103367511432038939215151126) (lf 882786896731209748) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 141304224719037)) (node (node (lf 46732801122323) (lf 774711497837576208) (lf 46732801122323) (lf 46732801122323)) (node (lf 516123) (lf 918844280247222336) (lf 516123) (lf 516123)) (node (lf 1585320401323098192) (lf 891820483728162884) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3424567)) (node (node (lf 88253503491431971867082756) (lf 819747494782369822) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8412670172895966150788) (lf 1130533258775068692) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 9076870068535266164902) (lf 3244397))) (node (node (node (lf 1597579) (lf 138549404860446) (lf 1597579) (lf 1597579)) (node (lf 3020201997) (lf 7896107275837910876200) (lf 3020201997) (lf 3020201997)) (node (lf 130856783528134) (lf 1130538762373087342) (lf 130856783528134) (lf 130856783528134)) (lf 139104664330421)) (node (node (lf 2885804043) (lf 116553870237760) (lf 2885804043) (lf 2885804043)) (node (lf 134702322458773) (lf 963865983540789294) (lf 134702322458773) (lf 134702322458773)) (node (lf 5973401673) (lf 747687704002871332) (lf 5973401673) (lf 5973401673)) (lf 3318163)) (node (node (lf 14295670933) (lf 918828887084204048) (lf 14295670933) (lf 14295670933)) (node (lf 8389140541) (lf 7896125307828606435400) (lf 8389140541) (lf 8389140541)) (node (lf 1990887) (lf 1071965570348023878) (lf 1990887) (lf 1990887)) (lf 3260741)) (node (node (lf 88858040197222780681601030) (lf 95661806960670) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 48933166964805) (lf 137999715794980) (lf 48933166964805) (lf 48933166964805)) (lf 16040943819) (lf 3219847))) (node (node (node (lf 10000343173) (lf 107213658783784) (lf 10000343173) (lf 10000343173)) (node (lf 7449468943) (lf 783720899605282860) (lf 7449468943) (lf 7449468943)) (node (lf 14295916691) (lf 1153012773199069192) (lf 14295916691) (lf 14295916691)) (lf 135805189939383)) (node (node (lf 918828891447050372) (lf 109957605818435) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 101717107957927) (lf 819754094670823476) (lf 101717107957927) (lf 101717107957927)) (node (lf 1827027) (lf 1098968476817162276) (lf 1827027) (lf 1827027)) (lf 3244303)) (node (node (lf 118209782145171) (lf 900818886352863248) (lf 118209782145171) (lf 118209782145171)) (node (lf 4228309023) (lf 1130531058946473992) (lf 4228309023) (lf 4228309023)) (node (lf 7852564517) (lf 9076861061328427384936) (lf 7852564517) (lf 7852564517)) (lf 3211601)) (node (node (lf 8486322024707295297670) (lf 112155286831134) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933703852041) (lf 138001058037816) (lf 48933703852041) (lf 48933703852041)) (lf 16980484325) (lf 4496539664))) (node (node (node (lf 4764852231) (lf 810743601377476654) (lf 4764852231) (lf 4764852231)) (node (lf 4362461225) (lf 900814488306450476) (lf 4362461225) (lf 4362461225)) (node (lf 121510330671253) (lf 1044909887320686600) (lf 121510330671253) (lf 121510330671253)) (lf 7047159865)) (node (node (lf 44531361898509) (lf 1135024766928781398) (lf 44531361898509) (lf 44531361898509)) (node (lf 35737953558581) (lf 9298122882434240004148) (lf 35737953558581) (lf 35737953558581)) (node (lf 1810645) (lf 1153049059096592422) (lf 1810645) (lf 1810645)) (lf 3260709)) (node (node (lf 12684796045) (lf 117653516058640) (lf 12684796045) (lf 12684796045)) (node (lf 1663171) (lf 1130537656284774412) (lf 1663171) (lf 1663171)) (lf 7986864231) (lf 3408225)) (node (node (lf 57728185999397) (lf 774711499179786280) (lf 57728185999397) (lf 57728185999397)) (node (lf 12175328511995280900106) (lf 138001997496390) (lf 12175328511995280900106) (lf 12175328511995280900106)) (lf 1958063) (lf 109955995164688)))) (node (node (node (node (lf 548883) (lf 13086752798) (lf 548883) (lf 548883)) (node (lf 1044936279962452104) (lf 7527091329569755938856) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 990904631520952460) (lf 17181925464) (lf 990904631520952460) (lf 990904631520952460)) (lf 8389566579)) (node (node (lf 79791760605864921497911300) (lf 900819991971561526) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 31339638579221) (lf 7822230230848925761582) (lf 31339638579221) (lf 31339638579221)) (node (lf 135804653068487) (lf 9076861015148939018260) (lf 135804653068487) (lf 135804653068487)) (lf 9335178535360133824700)) (node (node (lf 1243039680132456466) (lf 92363272028176) (lf 1243039680132456466) (lf 1243039680132456466)) (node (lf 1548467) (lf 1135017065582231616) (lf 1548467) (lf 1548467)) (node (lf 827459) (lf 1044942872669454404) (lf 827459) (lf 827459)) (lf 3391803)) (node (node (lf 95119098552453) (lf 92365419511838) (lf 95119098552453) (lf 95119098552453)) (node (lf 98531217821732469624815622) (lf 1130494776001740822) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 15638257865) (lf 3244399))) (node (node (node (lf 872488965) (lf 783718705078321192) (lf 872488965) (lf 872488965)) (node (lf 95119232770189) (lf 7896125290236420390952) (lf 95119232770189) (lf 95119232770189)) (node (lf 130856783495310) (lf 140754334695542) (lf 130856783495310) (lf 130856783495310)) (lf 1135041812513849524)) (node (node (lf 13624254603) (lf 117653516083264) (lf 13624254603) (lf 13624254603)) (node (lf 9002839869819446395028) (lf 9298059828740921819182) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6510288969) (lf 8560118002699601379364) (lf 6510288969) (lf 6510288969)) (lf 3449251)) (node (node (lf 117110136283269) (lf 1135001672419213328) (lf 117110136283269) (lf 117110136283269)) (node (lf 12685058221) (lf 9298113888429124780108) (lf 12685058221) (lf 12685058221)) (node (lf 1990851) (lf 127550328864848) (lf 1990851) (lf 1990851)) (lf 3211591)) (node (node (lf 88859811120685952352403462) (lf 95663954444318) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729796874311) (lf 1130512369261789222) (lf 57729796874311) (lf 57729796874311)) (lf 1941613) (lf 3441021))) (node (node (node (lf 11074117765) (lf 878297596391964716) (lf 11074117765) (lf 11074117765)) (node (lf 105015105872015) (lf 7379508371979579588652) (lf 105015105872015) (lf 105015105872015)) (node (lf 8929188018558074372242) (lf 1153022668803866632) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 1112522164304265398)) (node (node (lf 25840603766799) (lf 963882476215304259) (lf 25840603766799) (lf 25840603766799)) (node (lf 135802102669479) (lf 954862082686713908) (lf 135802102669479) (lf 135802102669479)) (node (lf 2056403) (lf 140748494929956) (lf 2056403) (lf 2056403)) (lf 3293461)) (node (node (lf 1237129) (lf 98962489376784) (lf 1237129) (lf 1237129)) (node (lf 516127) (lf 1130538755527983112) (lf 516127) (lf 516127)) (node (lf 15638241477) (lf 1153056760375722092) (lf 15638241477) (lf 15638241477)) (lf 3391829)) (node (node (lf 22542605918217) (lf 138546787123230) (lf 22542605918217) (lf 22542605918217)) (node (lf 99135164195684672269221896) (lf 1130537659237564472) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 16980484269) (lf 94562496643088))) (node (node (node (lf 9597689991) (lf 918841538044854318) (lf 9597689991) (lf 9597689991)) (node (lf 3020234769) (lf 94564442964012) (lf 3020234769) (lf 3020234769)) (node (lf 990909030104334484) (lf 9076861008551869251592) (lf 990909030104334484) (lf 990909030104334484)) (lf 1693417238545760312)) (node (node (lf 1140957193) (lf 92361661333520) (lf 1140957193) (lf 1140957193)) (node (lf 4362543157) (lf 954863182198341686) (lf 4362543157) (lf 4362543157)) (node (lf 1826911) (lf 9076680890955053170744) (lf 1826911) (lf 1826911)) (lf 3260711)) (node (node (lf 10551960982613777399822) (lf 109957605818384) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 46734412128261) (lf 1130511268139532302) (lf 46734412128261) (lf 46734412128261)) (lf 7986798631) (lf 3514795)) (node (node (lf 7046766601) (lf 774711501327269928) (lf 7046766601) (lf 7046766601)) (node (lf 1925323) (lf 1130534361642156102) (lf 1925323) (lf 1925323)) (lf 17248936173) (lf 117658683621392)))) (node (node (node (node (lf 1204357) (lf 112155286855710) (lf 1204357) (lf 1204357)) (node (lf 11611234443) (lf 900812289283194920) (lf 11611234443) (lf 11611234443)) (node (lf 1062970472097415308) (lf 1130538761970434152) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 8389566517)) (node (node (lf 11342520455) (lf 107214598307894) (lf 11342520455) (lf 11342520455)) (node (lf 64324987297813) (lf 819750793988456494) (lf 64324987297813) (lf 64324987297813)) (node (lf 1108007568553951382) (lf 891795195497594902) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 1720439936224313406)) (node (node (lf 12147925139) (lf 963862685005709328) (lf 12147925139) (lf 12147925139)) (node (lf 1564843) (lf 1135019264605519936) (lf 1564843) (lf 1564843)) (node (lf 876611) (lf 1071964470836396100) (lf 876611) (lf 876611)) (lf 3408193)) (node (node (lf 99517413499013) (lf 94562295316510) (lf 99517413499013) (lf 99517413499013)) (node (lf 127008023060679) (lf 137998776270870) (lf 127008023060679) (lf 127008023060679)) (lf 128108474212521) (lf 3342703))) (node (node (node (lf 1409392645) (lf 107213658521640) (lf 1409392645) (lf 1409392645)) (node (lf 1062952877763674276) (lf 963862685677174824) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 53331750395921) (lf 6789041405042750504968) (lf 53331750395921) (lf 53331750395921)) (lf 2023543)) (node (node (lf 1155085) (lf 13087014976) (lf 1155085) (lf 1155085)) (node (lf 31339772796951) (lf 9298077843139431333934) (lf 31339772796951) (lf 31339772796951)) (node (lf 778315) (lf 882795692287361060) (lf 778315) (lf 778315)) (lf 3211529)) (node (node (lf 10256777031044682629126) (lf 900815587817930768) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 16980091053) (lf 1130480481410842632) (lf 16980091053) (lf 16980091053)) (node (lf 7315726437) (lf 135247849783376) (lf 7315726437) (lf 7315726437)) (lf 3342663)) (node (node (lf 100616656707719) (lf 918833285130780702) (lf 100616656707719) (lf 100616656707719)) (node (lf 57729259986953) (lf 1130533259983028262) (lf 57729259986953) (lf 57729259986953)) (lf 68726792429613) (lf 3359103))) (node (node (node (lf 13221798021) (lf 94568939257900) (lf 13221798021) (lf 13221798021)) (node (lf 1071961176664260774) (lf 810742497369554988) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 64327135043605) (lf 8560172030501967134728) (lf 64327135043605) (lf 64327135043605)) (lf 7986913369)) (node (node (lf 9961448974183116652550) (lf 963886879429279828) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 135801968320663) (lf 7896107282434980642868) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510321749) (lf 828753596807315494) (lf 6510321749) (lf 6510321749)) (lf 3277079)) (node (node (lf 1515669) (lf 918834384642424848) (lf 1515669) (lf 1515669)) (node (lf 1441187619047702584) (lf 1130494775330652172) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 15906676901) (lf 3490135)) (node (node (lf 7046766631) (lf 1135019264605519902) (lf 7046766631) (lf 7046766631)) (node (lf 128106595131529) (lf 138001863278660) (lf 128106595131529) (lf 128106595131529)) (lf 139104127393965) (lf 98966985670672))) (node (node (node (lf 10134610055) (lf 1135002774548742190) (lf 10134610055) (lf 10134610055)) (node (lf 1369129474180055056) (lf 900814489917128748) (lf 1369129474180055056) (lf 1369129474180055056)) (node (lf 1098999269653250196) (lf 828739303156154380) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 2072701)) (node (node (lf 1204243) (lf 100059182252048) (lf 1204243) (lf 1204243)) (node (lf 101717107974313) (lf 7896107283534492270646) (lf 101717107974313) (lf 101717107974313)) (node (lf 778327) (lf 1107986671322398776) (lf 778327) (lf 778327)) (lf 3391789)) (node (node (lf 417827) (lf 1135019264605519888) (lf 417827) (lf 417827)) (node (lf 97926681115941660810297348) (lf 1130531059349127182) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 15638257863) (lf 3228003)) (node (node (lf 128104447402149) (lf 7379481348182792060968) (lf 128104447402149) (lf 128104447402149)) (node (lf 59928551710789) (lf 16845045840) (lf 59928551710789) (lf 59928551710789)) (lf 15973843176) (lf 10939531280))))) (node (node (node (node (node (lf 90117) (lf 94562496643102) (lf 90117) (lf 90117)) (node (lf 128105521160357) (lf 810740296198815784) (lf 128105521160357) (lf 128105521160357)) (node (lf 100344827939109294114947084) (lf 138005219033168) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 16577896691)) (node (node (lf 13356032135) (lf 918833290969448500) (lf 13356032135) (lf 13356032135)) (node (lf 12148170899) (lf 9298113870836938735660) (lf 12148170899) (lf 12148170899)) (node (lf 65426781003799) (lf 828740402130911246) (lf 65426781003799) (lf 65426781003799)) (lf 14020088509751603462204)) (node (node (lf 14161191059) (lf 117653515780112) (lf 14161191059) (lf 14161191059)) (node (lf 499763) (lf 9298113876334496874550) (lf 499763) (lf 499763)) (node (lf 1585320401457348696) (lf 9076861034940148318264) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3195187)) (node (node (lf 1351717) (lf 1135024762163740688) (lf 1351717) (lf 1351717)) (node (lf 8412670172896167502018) (lf 1130512368053829652) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 16577781959) (lf 3342697))) (node (node (node (lf 1597575) (lf 10939531294) (lf 1597575) (lf 1597575)) (node (lf 8633859947400709554314) (lf 1134999473396121640) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14966907023) (lf 1130538762238869612) (lf 14966907023) (lf 14966907023)) (lf 134706483601589)) (node (node (lf 900812293645844612) (lf 112155286855744) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 134702591025317) (lf 900815587818078254) (lf 134702591025317) (lf 134702591025317)) (node (lf 5973401685) (lf 1153055655092715542) (lf 5973401685) (lf 5973401685)) (lf 3219847)) (node (node (lf 1745045) (lf 819749693805658128) (lf 1745045) (lf 1745045)) (node (lf 1126004373065187498) (lf 1135024762163740736) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 1876163) (lf 140750776565830) (lf 1876163) (lf 1876163)) (lf 3178821)) (node (node (lf 8412526037914533249156) (lf 94564442800158) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8486466154191170060422) (lf 1130537656955863062) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 7449960523) (lf 3449251))) (node (node (node (lf 4630814725) (lf 954870334661230632) (lf 4630814725) (lf 4630814725)) (node (lf 3154436111) (lf 783720897457799212) (lf 3154436111) (lf 3154436111)) (node (lf 5704933395) (lf 6789149491433807593480) (lf 5704933395) (lf 5704933395)) (lf 7986798679)) (node (node (lf 11610988677) (lf 963880282359513160) (lf 11610988677) (lf 11610988677)) (node (lf 65424633159703) (lf 819754092523339828) (lf 65424633159703) (lf 65424633159703)) (node (lf 1810643) (lf 1044925280483409956) (lf 1810643) (lf 1810643)) (lf 3244301)) (node (node (lf 12282159239) (lf 1135002771930857488) (lf 12282159239) (lf 12282159239)) (node (lf 4362592287) (lf 1130512367248523272) (lf 4362592287) (lf 4362592287)) (node (lf 7315693637) (lf 1108015258624950360) (lf 7315693637) (lf 7315693637)) (lf 3391821)) (node (node (lf 8486322024707362447522) (lf 954863182198259742) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 48933166948361) (lf 1130511270958104632) (lf 48933166948361) (lf 48933166948361)) (lf 15906726061) (lf 3539327))) (node (node (node (lf 4764803079) (lf 94568939520044) (lf 4764803079) (lf 4764803079)) (node (lf 3154485289) (lf 7896026213243641315372) (lf 3154485289) (lf 3154485289)) (node (lf 134704470319301) (lf 74772696924168) (lf 134704470319301) (lf 134704470319301)) (lf 7852597337)) (node (node (lf 95667109314694) (lf 117654187327555) (lf 95667109314694) (lf 95667109314694)) (node (lf 9076653869361651826838) (lf 954862083492184116) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8389369933) (lf 91265371340838) (lf 8389369933) (lf 8389369933)) (lf 3522847)) (node (node (lf 1220749) (lf 109955995140112) (lf 1220749) (lf 1220749)) (node (lf 680003) (lf 137998105247756) (lf 680003) (lf 680003)) (lf 7449944167) (lf 3539291)) (node (node (lf 2751766537) (lf 6420241649148895789096) (lf 2751766537) (lf 2751766537)) (node (lf 127556839325832) (lf 1130537660042870852) (lf 127556839325832) (lf 127556839325832)) (lf 16040943791) (lf 10939269136)))) (node (node (node (node (lf 155659) (lf 100066497314846) (lf 155659) (lf 155659)) (node (lf 1044936279962468516) (lf 810740298346299432) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 121509793800333) (lf 138004682096728) (lf 121509793800333) (lf 121509793800333)) (lf 16577880243)) (node (node (lf 40134926016521) (lf 107214464090164) (lf 40134926016521) (lf 40134926016521)) (node (lf 16308920467) (lf 810743594733699118) (lf 16308920467) (lf 16308920467)) (node (lf 103367511432038389123694614) (lf 891794095985967124) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 141304224653533)) (node (node (lf 46732801122309) (lf 783718697226534928) (lf 46732801122309) (lf 46732801122309)) (node (lf 417835) (lf 954873077803057216) (lf 417835) (lf 417835)) (node (lf 843877) (lf 891820484265033796) (lf 843877) (lf 843877)) (lf 3211577)) (node (node (lf 88255274378863047984037892) (lf 92363272028190) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1630279) (lf 1130534358286712852) (lf 1630279) (lf 1630279)) (lf 1908841) (lf 3309933))) (node (node (node (lf 1335443) (lf 138546787147806) (lf 1335443) (lf 1335443)) (node (lf 7315234853) (lf 900812290893873192) (lf 7315234853) (lf 7315234853)) (node (lf 122059348295822) (lf 140754334629998) (lf 122059348295822) (lf 122059348295822)) (lf 134705544077493)) (node (node (lf 5033287691) (lf 116561319460928) (lf 5033287691) (lf 5033287691)) (node (lf 6936804533563976614036) (lf 95663954591790) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 53332287332425) (lf 8560036937906308562980) (lf 53332287332425) (lf 53332287332425)) (lf 3326211)) (node (node (lf 12147925125) (lf 954857684640038928) (lf 12147925125) (lf 12147925125)) (node (lf 4094074925) (lf 9298077857433082495048) (lf 4094074925) (lf 4094074925)) (node (lf 1892547) (lf 1107994367903858758) (lf 1892547) (lf 1892547)) (lf 3293509)) (node (node (lf 88859811120685952419553314) (lf 918829986595848222) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 57729259987013) (lf 140754334023716) (lf 57729259987013) (lf 57729259987013)) (lf 16040943787) (lf 3375485))) (node (node (node (lf 11074084997) (lf 1134999476013858856) (lf 11074084997) (lf 11074084997)) (node (lf 61026049810471) (lf 9297942734051098345516) (lf 61026049810471) (lf 61026049810471)) (node (lf 16309215443) (lf 828737103596027912) (lf 16309215443) (lf 16309215443)) (lf 135805928259798)) (node (node (lf 1171471) (lf 1135017065582231619) (lf 1171471) (lf 1171471)) (node (lf 135802102669491) (lf 9297978767246163886132) (lf 135802102669491) (lf 135802102669491)) (node (lf 1827019) (lf 1107975676206120996) (lf 1827019) (lf 1827019)) (lf 3178773)) (node (node (lf 963870385950048390) (lf 918833285130780688) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 516151) (lf 1130533257969762312) (lf 516151) (lf 516151)) (node (lf 6778560549) (lf 1153055660595642472) (lf 6778560549) (lf 6778560549)) (lf 3244369)) (node (node (lf 1384489) (lf 116553870213150) (lf 1384489) (lf 1384489)) (node (lf 57729796874249) (lf 1130531062167699512) (lf 57729796874249) (lf 57729796874249)) (lf 15906676941) (lf 92369915805712))) (node (node (node (lf 2617434119) (lf 878300895061114926) (lf 2617434119) (lf 2617434119)) (node (lf 3154452497) (lf 918828887084367916) (lf 3154452497) (lf 3154452497)) (node (lf 134705007206549) (lf 1098953083654438920) (lf 134705007206549) (lf 134705007206549)) (lf 1693418338862825560)) (node (node (lf 1140973577) (lf 138549404860512) (lf 1140973577) (lf 1140973577)) (node (lf 3825655861) (lf 1135006070466150452) (lf 3825655861) (lf 3825655861)) (node (lf 16980353229) (lf 9076861025044543668262) (lf 16980353229) (lf 16980353229)) (lf 3309861)) (node (node (lf 14832279693) (lf 6442975248) (lf 14832279693) (lf 14832279693)) (node (lf 1728707) (lf 1130538755796418572) (lf 1728707) (lf 1728707)) (lf 7449927751) (lf 3440993)) (node (node (lf 57727112224777) (lf 7379472340983537303592) (lf 57727112224777) (lf 57727112224777)) (node (lf 1679563) (lf 138001997561926) (lf 1679563) (lf 1679563)) (lf 16040943791) (lf 112161125400592)))) (node (node (node (node (lf 77978150488493595035746308) (lf 109955995164702) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1400875) (lf 7896026211044618059816) (lf 1400875) (lf 1400875)) (node (lf 1062962225558880396) (lf 1130533264412213352) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 68727329415253)) (node (node (lf 9740205152082650513412) (lf 900827140072210486) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 31339638464533) (lf 7896017207143898185774) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804116066455) (lf 1153055654958497812) (lf 135804116066455) (lf 135804116066455)) (lf 210014640652350)) (node (node (lf 10182981059645083369476) (lf 900812289282998288) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1548459) (lf 954875276826345536) (lf 1548459) (lf 1548459)) (node (lf 827427) (lf 140750642348100) (lf 827427) (lf 827427)) (lf 3522875)) (node (node (lf 125905692598437) (lf 783720896249823262) (lf 125905692598437) (lf 125905692598437)) (node (lf 12027736550504384708614) (lf 1130504671606538262) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 15638257833) (lf 3260783))) (node (node (node (lf 1409359877) (lf 878297596123529256) (lf 1409359877) (lf 1409359877)) (node (lf 130303739076749) (lf 918826689403387944) (lf 130303739076749) (lf 130303739076749)) (node (lf 1071978770662473870) (lf 5239505895649074839560) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 1103514964915290292)) (node (node (lf 11476787339) (lf 117660831105088) (lf 11476787339) (lf 11476787339)) (node (lf 9002857884217955877012) (lf 7822338317239982850094) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12691792317210438565960) (lf 9076626836764408348708) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3547567)) (node (node (lf 1237015) (lf 810743593928343568) (lf 1237015) (lf 1237015)) (node (lf 1548469) (lf 9298122895628379537484) (lf 1548469) (lf 1548469)) (node (lf 1990819) (lf 129749620555856) (lf 1990819) (lf 1990819)) (lf 3227975)) (node (node (lf 100617059377319) (lf 1135002771930857502) (lf 100617059377319) (lf 100617059377319)) (node (lf 44535120453641) (lf 137999850012710) (lf 44535120453641) (lf 44535120453641)) (lf 68726792478797) (lf 3473789))) (node (node (node (lf 13221601413) (lf 810742501865848876) (lf 13221601413) (lf 13221601413)) (node (lf 131404458746023) (lf 7527082324569524437036) (lf 131404458746023) (lf 131404458746023)) (node (lf 1744981) (lf 7305793433487435923464) (lf 1744981) (lf 1744981)) (lf 135805122822326)) (node (node (lf 25840603750411) (lf 112156629106755) (lf 25840603750411) (lf 25840603750411)) (node (lf 135802102669463) (lf 963869282075672628) (lf 135802102669463) (lf 135802102669463)) (node (lf 2056395) (lf 1153049058962374692) (lf 2056395) (lf 2056395)) (lf 3162391)) (node (node (lf 1515671) (lf 1135006070465789968) (lf 1515671) (lf 1515671)) (node (lf 12819292335) (lf 140754333794312) (lf 12819292335) (lf 12819292335)) (lf 15638241445) (lf 3359063)) (node (node (lf 57727112241189) (lf 918844280247222302) (lf 57727112241189) (lf 57727112241189)) (node (lf 128106595147973) (lf 1130538758749208632) (lf 128106595147973) (lf 128106595147973)) (lf 15906480301) (lf 107213926793232))) (node (node (node (lf 10134560903) (lf 954858784151683107) (lf 10134560903) (lf 10134560903)) (node (lf 4362444817) (lf 1135001672419377196) (lf 4362444817) (lf 4362444817)) (node (lf 1098999269653364884) (lf 1153055654153191432) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 2072827)) (node (node (lf 44531361882121) (lf 94560953024528) (lf 44531361882121) (lf 44531361882121)) (node (lf 3825639465) (lf 963870381587300406) (lf 3825639465) (lf 3825639465)) (node (lf 6510338135) (lf 891813887195267128) (lf 6510338135) (lf 6510338135)) (lf 3309863)) (node (node (lf 303139) (lf 954875276826345488) (lf 303139) (lf 303139)) (node (lf 55530505150469) (lf 1130512367651176462) (lf 55530505150469) (lf 55530505150469)) (lf 6912794663) (lf 3539297)) (node (node (lf 57728185999369) (lf 9297933724652820332584) (lf 57728185999369) (lf 57728185999369)) (node (lf 1663115) (lf 1130537660177088582) (lf 1663115) (lf 1663115)) (lf 17248936169) (lf 117653516083216)))) (node (node (node (node (lf 1335429) (lf 116553870237726) (lf 1335429) (lf 1335429)) (node (lf 15772000427) (lf 918826688061112360) (lf 15772000427) (lf 15772000427)) (node (lf 16040681671) (lf 140754334580840) (lf 16040681671) (lf 16040681671)) (lf 7852433461)) (node (node (lf 13490004103) (lf 109955995140131) (lf 13490004103) (lf 13490004103)) (node (lf 93091568025198314593337364) (lf 7379517380278345973806) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1108003719927611542) (lf 82469278318614) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 2105596)) (node (node (lf 14295408787) (lf 92365419511824) (lf 14295408787) (lf 14295408787)) (node (lf 2056383) (lf 963886874261880896) (lf 2056383) (lf 2056383)) (node (lf 106994141370981130044981282) (lf 1098986069003272260) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3440961)) (node (node (lf 125906229502117) (lf 900814488306286622) (lf 125906229502117) (lf 125906229502117)) (node (lf 118210990497927) (lf 137998776336406) (lf 118210990497927) (lf 118210990497927)) (lf 15638012073) (lf 3482023))) (node (node (node (lf 2483134469) (lf 900812289282998307) (lf 2483134469) (lf 2483134469)) (node (lf 1062944631225090188) (lf 9298122875837170237480) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 53331750363153) (lf 639585919246123016) (lf 53331750363153) (lf 53331750363153)) (lf 974935)) (node (node (lf 42334217707533) (lf 138549404860480) (lf 42334217707533) (lf 42334217707533)) (node (lf 31339772698647) (lf 9298113871936450363438) (lf 31339772698647) (lf 31339772698647)) (node (lf 778267) (lf 882795692824231972) (lf 778267) (lf 778267)) (lf 3227913)) (node (node (lf 10256777044238822162438) (lf 918829986595848208) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 2072765) (lf 1130484879457419272) (lf 2072765) (lf 2072765)) (node (lf 7852597349) (lf 17180590160) (lf 7852597349) (lf 7852597349)) (lf 3457353)) (node (node (lf 127005875314855) (lf 954862082686615582) (lf 127005875314855) (lf 127005875314855)) (node (lf 48933703852101) (lf 1130534359494672422) (lf 48933703852101) (lf 48933703852101)) (lf 68726792233005) (lf 3383707))) (node (node (node (lf 1105927) (lf 900814494413422636) (lf 1105927) (lf 1105927)) (node (lf 1071952929991475342) (lf 9297969755648862617644) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 102762974726248130400632900) (lf 1153029265873731592) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 7986913337)) (node (node (lf 9961448981879765196810) (lf 963886874261880899) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 7010591510958326464662) (lf 7822338320538517733428) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510321741) (lf 8560118003799113007142) (lf 6510321741) (lf 6510321741)) (lf 3359007)) (node (node (lf 12416360585) (lf 954863182198259728) (lf 12416360585) (lf 12416360585)) (node (lf 1597507) (lf 1130504670935449612) (lf 1597507) (lf 1597507)) (lf 16443547845) (lf 3277145)) (node (node (lf 31338833174537) (lf 963886874261880862) (lf 31338833174537) (lf 31338833174537)) (node (lf 127556839325892) (lf 138001863344196) (lf 127556839325892) (lf 127556839325892)) (lf 9298226494919463764140) (lf 98960543219728))) (node (node (node (lf 11208351879) (lf 1135014320159031342) (lf 11208351879) (lf 11208351879)) (node (lf 1466419) (lf 7822338316140471222316) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 140746884251660) (lf 1761367) (lf 1761367)) (lf 1711436585663037532)) (node (node (lf 1543675923) (lf 4295213072) (lf 1543675923) (lf 1543675923)) (node (lf 12416639157) (lf 9298059833138968330294) (lf 12416639157) (lf 12416639157)) (node (lf 6376054815) (lf 140749837041720) (lf 6376054815) (lf 6376054815)) (lf 3178801)) (node (node (lf 1351843) (lf 963886874261880848) (lf 1351843) (lf 1351843)) (node (lf 97926681115943859833552900) (lf 1130533258372415502) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 15638257831) (lf 3178857)) (node (node (lf 101716168335497) (lf 7822203205952626606120) (lf 101716168335497) (lf 101716168335497)) (node (lf 59928820162629) (lf 138004279394384) (lf 59928820162629) (lf 59928820162629)) (lf 17181819116) (lf 6442999824))))) (node (node (node (node (node (lf 155653) (lf 107213926793246) (lf 155653) (lf 155653)) (node (lf 128104447385737) (lf 7379508369780556333096) (lf 128104447385737) (lf 128104447385737)) (node (lf 100344827939107644646129676) (lf 17181925456) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 16443662547)) (node (node (lf 7305658333200028598407) (lf 918833285130903604) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 16308936883) (lf 963864884700430380) (lf 16308936883) (lf 16308936883)) (node (lf 65426780905495) (lf 9076861011850404134926) (lf 65426780905495) (lf 65426780905495)) (lf 141304224719085)) (node (node (lf 945853788350218387) (lf 6442696720) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 499739) (lf 963870382258569270) (lf 499739) (lf 499739)) (node (lf 1585320401457348688) (lf 1153055657374416952) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3424565)) (node (node (lf 29140078370853) (lf 138546787385360) (lf 29140078370853) (lf 29140078370853)) (node (lf 8412634141899923931268) (lf 137998642053140) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16577781927) (lf 3178861))) (node (node (node (lf 1204363) (lf 6442999838) (lf 1204363) (lf 1204363)) (node (lf 1417261) (lf 7527172394363048755240) (lf 1417261) (lf 1417261)) (node (lf 16040648847) (lf 140754334613612) (lf 16040648847) (lf 16040648847)) (lf 139104664461525)) (node (node (lf 1138699) (lf 112163272884288) (lf 1138699) (lf 1138699)) (node (lf 134702591025301) (lf 918829986595995694) (lf 134702591025301) (lf 134702591025301)) (node (lf 53332287348809) (lf 6789149506826970382372) (lf 53332287348809) (lf 53332287348809)) (lf 3260675)) (node (node (lf 12147925125) (lf 94562295316496) (lf 12147925125) (lf 12147925125)) (node (lf 4362575925) (lf 138546787385408) (lf 4362575925) (lf 4362575925)) (node (lf 1876131) (lf 1044943972181147718) (lf 1876131) (lf 1876131)) (lf 3195205)) (node (node (lf 8412526040113556504708) (lf 1135001672419213342) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1646665) (lf 1130538756467507222) (lf 1646665) (lf 1646665)) (lf 16040960235) (lf 3539321))) (node (node (node (lf 78582687194285503361908741) (lf 963877533915988008) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 7449468967) (lf 7822203208151649861676) (lf 7449468967) (lf 7449468967)) (node (lf 14430150867) (lf 747672310840082440) (lf 14430150867) (lf 14430150867)) (lf 7986667575)) (node (node (lf 13758472325) (lf 963880277192015939) (lf 13758472325) (lf 13758472325)) (node (lf 93696104730989123407855654) (lf 7527091336166825705524) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1810635) (lf 1062939679261327396) (lf 1810635) (lf 1810635)) (lf 3162383)) (node (node (lf 14429642887) (lf 819754091852234768) (lf 14429642887) (lf 14429642887)) (node (lf 532543) (lf 137997836746760) (lf 532543) (lf 532543)) (node (lf 7315693605) (lf 140753863868504) (lf 7315693605) (lf 7315693605)) (lf 3457357)) (node (node (lf 8486285992611741450374) (lf 963870381587218462) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 57729259970569) (lf 1130512370469748792) (lf 57729259970569) (lf 57729259970569)) (lf 139104127639757) (lf 13087014947))) (node (node (node (lf 1543626759) (lf 94564442988588) (lf 1543626759) (lf 1543626759)) (node (lf 4362461229) (lf 819749696624312364) (lf 4362461229) (lf 4362461229)) (node (lf 117112149942421) (lf 1044909887320621064) (lf 117112149942421) (lf 117112149942421)) (lf 7852597305)) (node (node (lf 9346855575561) (lf 117660831187030) (lf 9346855575561) (lf 9346855575561)) (node (lf 9076653868811560468630) (lf 9298113875234985246772) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832804045) (lf 1044926379995103270) (lf 14832804045) (lf 14832804045)) (lf 3178789)) (node (node (lf 1548429) (lf 112155286831120) (lf 1548429) (lf 1548429)) (node (lf 1614019) (lf 1130531059214909452) (lf 1614019) (lf 1614019)) (lf 7047274567) (lf 3318163)) (node (node (lf 7046766629) (lf 6641602578033813061672) (lf 7046766629) (lf 7046766629)) (node (lf 127556839309448) (lf 1130538759554515012) (lf 127556839309448) (lf 127556839309448)) (lf 1958119) (lf 4496818192)))) (node (node (node (node (lf 286731) (lf 10939269150) (lf 286731) (lf 286731)) (node (lf 1044928033423917192) (lf 819747495453573160) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 130305886822541) (lf 138005084799064) (lf 130305886822541) (lf 130305886822541)) (lf 9224480056519836713138)) (node (node (lf 9740061023700435124228) (lf 1135006073083625524) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1482805) (lf 7379508373079091216430) (lf 1482805) (lf 1482805)) (node (lf 135804116164807) (lf 81369766690836) (lf 135804116164807) (lf 135804116164807)) (lf 9445872513900345000124)) (node (node (lf 1243022085866012676) (lf 810740295393411088) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 11584834534455200006170) (lf 963880277192015936) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 876645) (lf 1153030369411907652) (lf 876645) (lf 876645)) (lf 3277113)) (node (node (lf 88255274414891845003001860) (lf 900812289282998302) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12027664485213765386246) (lf 1130537656821645332) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 7047028777) (lf 3162479))) (node (node (node (lf 7158066364012550996100) (lf 138551552344094) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7315234829) (lf 9298059825442386935848) (lf 7315234829) (lf 7315234829)) (node (lf 130855441318030) (lf 1130538762775740532) (lf 130855441318030) (lf 130855441318030)) (lf 1135041812513980628)) (node (node (lf 9597722763) (lf 117653516058659) (lf 9597722763) (lf 9597722763)) (node (lf 9002857885867424759972) (lf 1135002771931004974) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6510288981) (lf 1153012775078117412) (lf 6510288981) (lf 6510288981)) (lf 3391749)) (node (node (lf 14295408773) (lf 963864884028997648) (lf 14295408773) (lf 14295408773)) (node (lf 8389107765) (lf 7896161336625625464904) (lf 8389107765) (lf 8389107765)) (node (lf 1892515) (lf 140750776631366) (lf 1892515) (lf 1892515)) (lf 3342661)) (node (node (lf 88859811084653856798556166) (lf 954858784151683102) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 40136939708425) (lf 1130504672680280102) (lf 40136939708425) (lf 40136939708425)) (lf 15772246187) (lf 3391869))) (node (node (node (lf 13221568645) (lf 1135014319756378152) (lf 13221568645) (lf 13221568645)) (node (lf 96218744414351) (lf 6715425585324827770924) (lf 96218744414351) (lf 96218744414351)) (node (lf 14430134419) (lf 828737104132898824) (lf 14430134419) (lf 14430134419)) (lf 135805928259766)) (node (node (lf 17043571204107) (lf 954875276826345539) (lf 17043571204107) (lf 17043571204107)) (node (lf 105015777091751) (lf 900818886352961588) (lf 105015777091751) (lf 105015777091751)) (node (lf 2056415) (lf 140748494864420) (lf 2056415) (lf 2056415)) (lf 3195157)) (node (node (lf 1237141) (lf 954862082686615568) (lf 1237141) (lf 1237141)) (node (lf 4228243487) (lf 1130534357481406472) (lf 4228243487) (lf 4228243487)) (node (lf 15906709733) (lf 9076870070726705397868) (lf 15906709733) (lf 15906709733)) (lf 3342673)) (node (node (lf 2751782949) (lf 117653516058654) (lf 2751782949) (lf 2751782949)) (node (lf 57730333745161) (lf 1130533261190987832) (lf 57730333745161) (lf 57730333745161)) (lf 15906676909) (lf 107213658325008))) (node (node (node (lf 4764917767) (lf 95668450885678) (lf 4764917767) (lf 4764917767)) (node (lf 4362461201) (lf 954857684640202796) (lf 4362461201) (lf 4362461201)) (node (lf 134704470204565) (lf 140746615881736) (lf 134704470204565) (lf 134704470204565)) (lf 1693418338862694456)) (node (node (lf 44531361898505) (lf 138546787385411) (lf 44531361898505) (lf 44531361898505)) (node (lf 4362543159) (lf 900819985864589366) (lf 4362543159) (lf 4362543159)) (node (lf 1810637) (lf 1153055656166457382) (lf 1810637) (lf 1810637)) (lf 3162407)) (node (node (lf 120958896734348) (lf 138546787123216) (lf 120958896734348) (lf 120958896734348)) (node (lf 1613893) (lf 1130485979371716622) (lf 1613893) (lf 1613893)) (lf 7449927719) (lf 3473761)) (node (node (lf 3825541129) (lf 7822194198753371848744) (lf 3825541129) (lf 3825541129)) (node (lf 15772262603) (lf 1130531063107223622) (lf 15772262603) (lf 15772262603)) (lf 16040911023) (lf 112163272884240)))) (node (node (node (node (lf 1106053) (lf 109964249595934) (lf 1106053) (lf 1106053)) (node (lf 90068884478223274941366282) (lf 819747497601056808) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1062970472097464460) (lf 1130534363923857512) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 68727329415221)) (node (node (lf 9740205152083120300038) (lf 963877534855512118) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 64325255864357) (lf 810743596881182766) (lf 64325255864357) (lf 64325255864357)) (node (lf 1108007568553951430) (lf 738672807629848598) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 210014640521278)) (node (node (lf 1243039680132456452) (lf 918826688060915728) (lf 1243039680132456452) (lf 1243039680132456452)) (node (lf 2056381) (lf 963882476215304256) (lf 2056381) (lf 2056381)) (node (lf 876647) (lf 1044942872669519940) (lf 876647) (lf 876647)) (lf 3350935)) (node (node (lf 99517145063557) (lf 810742494416699422) (lf 99517145063557) (lf 99517145063557)) (node (lf 14430052551) (lf 1130511268676403222) (lf 14430052551) (lf 14430052551)) (lf 15638241481) (lf 3285391))) (node (node (node (lf 2483101701) (lf 878300894658461736) (lf 2483101701) (lf 2483101701)) (node (lf 130304812884109) (lf 9298077839840896450600) (lf 130304812884109) (lf 130304812884109)) (node (lf 53331750395977) (lf 630578719991365640) (lf 53331750395977) (lf 53331750395977)) (lf 9298262528114529304756)) (node (node (lf 13624270987) (lf 10939531328) (lf 13624270987) (lf 13624270987)) (node (lf 9002857885867424645268) (lf 7896125293534955274286) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 778333) (lf 1153022670682914852) (lf 778333) (lf 778333)) (lf 3383707)) (node (node (lf 47830836371475) (lf 819750793317302288) (lf 47830836371475) (lf 47830836371475)) (node (lf 16980091061) (lf 1135023662652194900) (lf 16980091061) (lf 16980091061)) (node (lf 8929278100447367282850) (lf 130849266401360) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3260743)) (node (node (lf 96218610196615) (lf 819754091852234782) (lf 96218610196615) (lf 96218610196615)) (node (lf 57730333745223) (lf 137999850078246) (lf 57730333745223) (lf 57730333745223)) (lf 68726792478765) (lf 3506557))) (node (node (node (lf 11074183301) (lf 878300894926897196) (lf 11074183301) (lf 11074183301)) (node (lf 131403384938639) (lf 7822230229749414133804) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327403610181) (lf 882780299124572168) (lf 64327403610181) (lf 64327403610181)) (lf 1112522164304265398)) (node (node (lf 25840603750407) (lf 112163273048140) (lf 25840603750407) (lf 25840603750407)) (node (lf 135801968418983) (lf 98962489475124) (lf 135801968418983) (lf 135801968418983)) (node (lf 1126021967398977738) (lf 9076861023945032040484) (lf 1126021967398977738) (lf 1126021967398977738)) (lf 3211543)) (node (node (lf 12416376969) (lf 100059853537296) (lf 12416376969) (lf 12416376969)) (node (lf 12819284142) (lf 1130481581190922252) (lf 12819284142) (lf 12819284142)) (lf 16443613413) (lf 3408215)) (node (node (lf 3825541159) (lf 954875276826345502) (lf 3825541159) (lf 3825541159)) (node (lf 110514274869385) (lf 140754334187576) (lf 110514274869385) (lf 110514274869385)) (lf 139104127590605) (lf 95668450738192))) (node (node (node (lf 11208302727) (lf 963865983540813870) (lf 11208302727) (lf 11208302727)) (node (lf 4362412049) (lf 7822320301741961707564) (lf 4362412049) (lf 4362412049)) (node (lf 1098995421161226388) (lf 639588118269378572) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 2056435)) (node (node (lf 5435957261) (lf 95660598870032) (lf 5435957261) (lf 5435957261)) (node (lf 4362543145) (lf 100062001102902) (lf 4362543145) (lf 4362543145)) (node (lf 794719) (lf 101160975990840) (lf 794719) (lf 794719)) (lf 3326247)) (node (node (lf 319523) (lf 963882476215304208) (lf 319523) (lf 319523)) (node (lf 97926681115943860034904130) (lf 137998239399950) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 16040927463) (lf 3162467)) (node (node (lf 101716168335525) (lf 6715398561528040243240) (lf 101716168335525) (lf 101716168335525)) (node (lf 15772246155) (lf 1130538759688732742) (lf 15772246155) (lf 15772246155)) (lf 17248919785) (lf 117660831105040)))) (node (node (node (node (lf 1597573) (lf 116561319460894) (lf 1597573) (lf 1597573)) (node (lf 11745452171) (lf 954855485616947240) (lf 11745452171) (lf 11745452171)) (node (lf 13624729743) (lf 1130534364192292972) (lf 13624729743) (lf 13624729743)) (lf 68727329169461)) (node (node (lf 11342520453) (lf 109962102112320) (lf 11342520453) (lf 11342520453)) (node (lf 134702591025331) (lf 7527091332868290822190) (lf 134702591025331) (lf 134702591025331)) (node (lf 1108007568553853078) (lf 1107967979624792086) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3162371)) (node (node (lf 12147925139) (lf 1134999473395925008) (lf 12147925139) (lf 12147925139)) (node (lf 1466539) (lf 116554675683392) (lf 1466539) (lf 1466539)) (node (lf 1892581) (lf 140750642413636) (lf 1892581) (lf 1892581)) (lf 3506497)) (node (node (lf 6641602578041397330052) (lf 918828887084204062) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 15503909063) (lf 1130531059885998102) (lf 15503909063) (lf 15503909063)) (lf 1049465172316979368) (lf 3391859))) (node (node (node (lf 4630618117) (lf 900812295390167080) (lf 4630618117) (lf 4630618117)) (node (lf 1062952877763674252) (lf 1134999473396383784) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1513254010118275088) (lf 738665111048454152) (lf 1513254010118275088) (lf 1513254010118275088)) (lf 974903)) (node (node (lf 81000834017446539126980612) (lf 918844280247222307) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 65424767508519) (lf 963865984212058158) (lf 65424767508519) (lf 65424767508519)) (node (lf 680011) (lf 891802891542118436) (lf 680011) (lf 680011)) (lf 3260681)) (node (node (lf 10256777044239291965446) (lf 954858784151683088) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1564735) (lf 1130494775062216712) (lf 1564735) (lf 1564735)) (node (lf 7047258181) (lf 1108013059601662032) (lf 7047258181) (lf 7047258181)) (lf 3244363)) (node (node (lf 100617059360903) (lf 98962489376798) (lf 100617059360903) (lf 100617059360903)) (node (lf 57729796874309) (lf 1130537658029604902) (lf 57729796874309) (lf 57729796874309)) (lf 13429720636300764741676) (lf 3408255))) (node (node (node (lf 1006706695) (lf 954857684640227372) (lf 1006706695) (lf 1006706695)) (node (lf 1071961176664260750) (lf 819749694476828716) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 102762974726248130400632852) (lf 891787498379329544) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 7986815065)) (node (node (lf 9961448981879765196806) (lf 116554675683395) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 9076653869361651925158) (lf 7896125296833490157620) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8389402717) (lf 1153022670817132582) (lf 8389402717) (lf 8389402717)) (lf 3408159)) (node (node (lf 1515657) (lf 963870381587218448) (lf 1515657) (lf 1515657)) (node (lf 565315) (lf 1130511268005314572) (lf 565315) (lf 565315)) (lf 16443547813) (lf 3359067)) (node (node (lf 57728185999399) (lf 1135023662652096542) (lf 57728185999399) (lf 57728185999399)) (node (lf 110514207752328) (lf 1130531062973005892) (lf 110514207752328) (lf 110514207752328)) (lf 1957999) (lf 100066497314832))) (node (node (node (lf 13355835527) (lf 819754099167117364) (lf 13355835527) (lf 13355835527)) (node (lf 3691421747) (lf 7896125292435443646508) (lf 3691421747) (lf 3691421747)) (node (lf 65426915254343) (lf 9076861010750892507148) (lf 65426915254343) (lf 65426915254343)) (lf 1711436585663037500)) (node (node (lf 3422740499) (lf 109955994861584) (lf 3422740499) (lf 3422740499)) (node (lf 12416639145) (lf 7822338321638029361206) (lf 12416639145) (lf 12416639145)) (node (lf 778271) (lf 1044936275599753272) (lf 778271) (lf 778271)) (lf 3211569)) (node (node (lf 1368227) (lf 116554675683344) (lf 1368227) (lf 1368227)) (node (lf 117111747322053) (lf 1130537656418992142) (lf 117111747322053) (lf 117111747322053)) (lf 16577847527) (lf 3211625)) (node (node (lf 128105521160359) (lf 7895990182247599030312) (lf 128105521160359) (lf 128105521160359)) (node (lf 44535388872717) (lf 138004547862608) (lf 44535388872717) (lf 44535388872717)) (lf 17181819112) (lf 13087014928))))) (node (node (node (node (node (lf 90119) (lf 107214061027358) (lf 90119) (lf 90119)) (node (lf 128105521160329) (lf 7527082322370501181480) (lf 128105521160329) (lf 128105521160329)) (node (lf 130305886871749) (lf 138004279394392) (lf 130305886871749) (lf 130305886871749)) (lf 16443662515)) (node (node (lf 1122313) (lf 954862082686738484) (lf 1122313) (lf 1122313)) (node (lf 12282388627) (lf 9298122878036193493036) (lf 12282388627) (lf 12282388627)) (node (lf 103367511432038939215151174) (lf 738671708118220820) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 141304224719069)) (node (node (lf 1220629) (lf 138546786844688) (lf 1220629) (lf 1220629)) (node (lf 516147) (lf 9298122883533751631926) (lf 516147) (lf 516147)) (node (lf 1585320401457315920) (lf 1153056756886061112) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3359031)) (node (node (lf 55528894275589) (lf 774711497837576222) (lf 55528894275589) (lf 55528894275589)) (node (lf 8412670170696942895236) (lf 1130531059751780372) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 15503777959) (lf 3195245))) (node (node (node (lf 1335435) (lf 13087014942) (lf 1335435) (lf 1335435)) (node (lf 3020251173) (lf 7822320299542938452008) (lf 3020251173) (lf 3020251173)) (node (lf 16040845455) (lf 1130537662861443182) (lf 16040845455) (lf 16040845455)) (lf 139104664461493)) (node (node (lf 1006739467) (lf 116559171977280) (lf 1006739467) (lf 1006739467)) (node (lf 134702859460757) (lf 954858784151830574) (lf 134702859460757) (lf 134702859460757)) (node (lf 6510288983) (lf 747687703466000420) (lf 6510288983) (lf 6510288983)) (lf 3293443)) (node (node (lf 14295408773) (lf 900814488306286608) (lf 14295408773) (lf 14295408773)) (node (lf 4362575917) (lf 7822338331533634011208) (lf 4362575917) (lf 4362575917)) (node (lf 1925351) (lf 1062958370959065158) (lf 1925351) (lf 1925351)) (lf 3227973)) (node (node (lf 1368103) (lf 810743593928343582) (lf 1368103) (lf 1368103)) (node (lf 44535120453701) (lf 140754333909014) (lf 44535120453701) (lf 44535120453701)) (lf 15906726091) (lf 3187075))) (node (node (node (lf 9463472261) (lf 92369916264488) (lf 9463472261) (lf 9463472261)) (node (lf 7449600047) (lf 7895990184446622285868) (lf 7449600047) (lf 7449600047)) (node (lf 16309199059) (lf 8560036922513145774088) (lf 16309199059) (lf 16309199059)) (lf 135805995245751)) (node (node (lf 13758734477) (lf 963880284506996808) (lf 13758734477) (lf 13758734477)) (node (lf 93696104730989123407855638) (lf 7822239241346715402292) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2056413) (lf 1071946878650286116) (lf 2056413) (lf 2056413)) (lf 3211535)) (node (node (lf 14429905047) (lf 98960341893136) (lf 14429905047) (lf 14429905047)) (node (lf 4228309039) (lf 137997836812296) (lf 4228309039) (lf 4228309039)) (node (lf 7852564549) (lf 140753998102616) (lf 7852564549) (lf 7852564549)) (lf 3178833)) (node (node (lf 8486322021408760414342) (lf 109955995140126) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 57730333810761) (lf 138001057972280) (lf 57730333810761) (lf 57730333810761)) (lf 130307900154029) (lf 10938990608))) (node (node (node (lf 2617368583) (lf 107213927219244) (lf 2617368583) (lf 2617368583)) (node (lf 3154485265) (lf 9297978762848117375020) (lf 3154485265) (lf 3154485265)) (node (lf 134705007206597) (lf 140746615816200) (lf 134705007206597) (lf 134705007206597)) (lf 7852466233)) (node (node (lf 1140973581) (lf 1135024762163740739) (lf 1140973581) (lf 1140973581)) (node (lf 1515577) (lf 963869282746941492) (lf 1515577) (lf 1515577)) (node (lf 16980353237) (lf 140748629147686) (lf 16980353237) (lf 16980353237)) (lf 3195173)) (node (node (lf 1810573) (lf 116553870213136) (lf 1810573) (lf 1810573)) (node (lf 1630403) (lf 1130534357749841932) (lf 1630403) (lf 1630403)) (lf 7047274535) (lf 3375457)) (node (node (lf 31338833158153) (lf 6715389554328785485864) (lf 31338833158153) (lf 31338833158153)) (node (lf 1663051) (lf 140754334285892) (lf 1663051) (lf 1663051)) (lf 16040911023) (lf 109962102112272)))) (node (node (node (node (lf 286739) (lf 4496818206) (lf 286739) (lf 286739)) (node (lf 1044936279962468488) (lf 7379517376979811090472) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1062970472097464516) (lf 138005219033176) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 2007157)) (node (node (lf 9740205138888510980100) (lf 100066497396790) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 31339638579237) (lf 7527082325669036064814) (lf 31339638579237) (lf 31339638579237)) (node (lf 118211661586583) (lf 140747421188116) (lf 118211661586583) (lf 118211661586583)) (lf 9445872513899808129212)) (node (node (lf 1243039678052057092) (lf 819747494782369808) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 1564861) (lf 109957605818432) (lf 1564861) (lf 1564861)) (node (lf 942181) (lf 107758045757508) (lf 942181) (lf 942181)) (lf 3359035)) (node (node (lf 99517413531813) (lf 963862685005709342) (lf 99517413531813) (lf 99517413531813)) (node (lf 12027736542807803314182) (lf 140754333892628) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 13282128667113555558440) (lf 3211631))) (node (node (node (lf 1089541) (lf 774711505823563816) (lf 1089541) (lf 1089541)) (node (lf 90673421238057828838834188) (lf 7822338313941447966760) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 130856783528078) (lf 140754334679156) (lf 130856783528078) (lf 130856783528078)) (lf 1135041812513980596)) (node (node (lf 11476770955) (lf 117658683621440) (lf 11476770955) (lf 11476770955)) (node (lf 9002857885867424759956) (lf 7527172397661583638574) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5973385289) (lf 828752496758816804) (lf 5973385289) (lf 5973385289)) (lf 3416479)) (node (node (lf 14295670933) (lf 94564442800144) (lf 14295670933) (lf 14295670933)) (node (lf 8389107757) (lf 7896161338824648720460) (lf 8389107757) (lf 8389107757)) (node (lf 1990891) (lf 9076861042636729712710) (lf 1990891) (lf 1990891)) (lf 3162439)) (node (node (lf 88859811120682653817520134) (lf 963865983540641822) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 48933703852103) (lf 1130511269750145062) (lf 48933703852103) (lf 48933703852103)) (lf 9224444023324234301610) (lf 3416479))) (node (node (node (lf 10000375941) (lf 783720904101576748) (lf 10000375941) (lf 10000375941)) (node (lf 131403384971431) (lf 810742495222071340) (lf 131403384971431) (lf 131403384971431)) (node (lf 16309182611) (lf 8560117987306438590472) (lf 16309182611) (lf 16309182611)) (lf 135805928128694)) (node (node (lf 17043571204103) (lf 954875284275494988) (lf 17043571204103) (lf 17043571204103)) (node (lf 101717107859607) (lf 918833285130879028) (lf 101717107859607) (lf 101717107859607)) (node (lf 1728715) (lf 1044925280483475492) (lf 1728715) (lf 1728715)) (lf 3277077)) (node (node (lf 10134659209) (lf 963869282075574288) (lf 10134659209) (lf 10134659209)) (node (lf 516143) (lf 1130537656016338952) (lf 516143) (lf 516143)) (node (lf 16443580645) (lf 9076897092324469669996) (lf 16443580645) (lf 16443580645)) (lf 3375445)) (node (node (lf 31338833174565) (lf 6442975262) (lf 31338833174565) (lf 31338833174565)) (node (lf 99135754527527676485877828) (lf 1130534360702631992) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 16980484301) (lf 94568939094032))) (node (node (node (lf 4765048839) (lf 918829992434565166) (lf 4765048839) (lf 4765048839)) (node (lf 4362444841) (lf 963864884029161516) (lf 4362444841) (lf 4362444841)) (node (lf 1098999269653364932) (lf 1153049057083326472) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 1693418338057388088)) (node (node (lf 5435957263) (lf 138551552344160) (lf 5435957263) (lf 5435957263)) (node (lf 35737953542185) (lf 918834384642506806) (lf 35737953542185) (lf 35737953542185)) (node (lf 2072797) (lf 882806687940509752) (lf 2072797) (lf 2072797)) (lf 3227943)) (node (node (lf 10551960982613777399830) (lf 954873077803057168) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 46734412161093) (lf 1130504671069667342) (lf 46734412161093) (lf 46734412161093)) (lf 7986798663) (lf 3490145)) (node (node (lf 7046897705) (lf 7895981175048344272936) (lf 7046897705) (lf 7046897705)) (node (lf 13758980235) (lf 1130533262130511942) (lf 13758980235) (lf 13758980235)) (lf 16040960233) (lf 116553870237712)))) (node (node (node (node (lf 1138821) (lf 112161125400606) (lf 1138821) (lf 1138821)) (node (lf 11745468587) (lf 9297978760649094119464) (lf 11745468587) (lf 11745468587)) (node (lf 8707854107422429315212) (lf 1130537662458789992) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 8389566549)) (node (node (lf 9740205152083120300036) (lf 100062001127478) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 64325255864341) (lf 9297969756748374245422) (lf 64325255864341) (lf 64325255864341)) (node (lf 999917328870719638) (lf 828744800714293270) (lf 999917328870719638) (lf 999917328870719638)) (lf 210014103650366)) (node (node (lf 1220755) (lf 954855485616750608) (lf 1220755) (lf 1220755)) (node (lf 1564851) (lf 112156629106752) (lf 1564851) (lf 1564851)) (node (lf 843843) (lf 1062957271447437380) (lf 843843) (lf 843843)) (lf 3375425)) (node (node (lf 125906229469349) (lf 819749693805658142) (lf 125906229469349) (lf 125906229469349)) (node (lf 15503794375) (lf 1130512368188047382) (lf 15503794375) (lf 15503794375)) (lf 15638241449) (lf 3309935))) (node (node (node (lf 4630585349) (lf 92369916002344) (lf 4630585349) (lf 4630585349)) (node (lf 846771849111306380) (lf 9298113868637915480104) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 44535388905489) (lf 1152998479547695112) (lf 44535388905489) (lf 44535388905489)) (lf 1135041811574325428)) (node (node (lf 909820592747806859) (lf 6442999872) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 1499191) (lf 918829987938271278) (lf 1499191) (lf 1499191)) (node (lf 761939) (lf 7305793448880598712356) (lf 761939) (lf 761939)) (lf 3178761)) (node (node (lf 47832447049751) (lf 95661806960656) (lf 47832447049751) (lf 47832447049751)) (node (lf 1548461) (lf 1135024762163822678) (lf 1548461) (lf 1548461)) (node (lf 1876069) (lf 134148203937872) (lf 1876069) (lf 1876069)) (lf 3293511)) (node (node (lf 127005338443943) (lf 98960341893150) (lf 127005338443943) (lf 127005338443943)) (node (lf 48933166964745) (lf 1130531060959739942) (lf 48933166964745) (lf 48933166964745)) (lf 68726792429645) (lf 3539325))) (node (node (node (lf 13221666949) (lf 819749701120606252) (lf 13221666949) (lf 13221666949)) (node (lf 855780147877691534) (lf 7896017206044386557996) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 48933972254741) (lf 882780299661443080) (lf 48933972254741) (lf 48933972254741)) (lf 7986913385)) (node (node (lf 81604190059559036492267526) (lf 1135019264605519939) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 135802505322663) (lf 1135006070465888308) (lf 135802505322663) (lf 135802505322663)) (node (lf 1810525) (lf 1153055656032239652) (lf 1810525) (lf 1810525)) (lf 3227927)) (node (node (lf 1220745) (lf 900819985864507408) (lf 1220745) (lf 1220745)) (node (lf 4362592313) (lf 1130484879725854732) (lf 4362592313) (lf 4362592313)) (lf 15906676933) (lf 3424599)) (node (node (lf 2751782921) (lf 963882476215304222) (lf 2751782921) (lf 2751782921)) (node (lf 128106595147913) (lf 1130512371275055172) (lf 128106595147913) (lf 128106595147913)) (lf 139104127590573) (lf 107214061027344))) (node (node (node (lf 13355786375) (lf 963877534318641198) (lf 13355786375) (lf 13355786375)) (node (lf 1369119578441187344) (lf 7896107278036934131756) (lf 1369119578441187344) (lf 1369119578441187344)) (node (lf 9003002017000365523092) (lf 738667310071709708) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2056427)) (node (node (lf 5435957257) (lf 98959536406544) (lf 5435957257) (lf 5435957257)) (node (lf 11511056563710617616424) (lf 1135007169977516086) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 6510338079) (lf 1044936275599687736) (lf 6510338079) (lf 6510338079)) (lf 3195179)) (node (node (lf 352291) (lf 112156629106704) (lf 352291) (lf 352291)) (node (lf 97926681079912863791333380) (lf 137998239465486) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16577798375) (lf 3195235)) (node (node (lf 92919941079177) (lf 783718698434543656) (lf 92919941079177) (lf 92919941079177)) (node (lf 1679437) (lf 140754334302278) (lf 1679437) (lf 1679437)) (lf 140753462198504) (lf 6442737680)))) (node (node (node (node (lf 1204359) (lf 117653516083230) (lf 1204359) (lf 1204359)) (node (lf 15772016811) (lf 963862685005905960) (lf 15772016811) (lf 15772016811)) (node (lf 16040681615) (lf 1130537662727225452) (lf 16040681615) (lf 16040681615)) (lf 139104664576213)) (node (node (lf 13490004101) (lf 112155286831139) (lf 13490004101) (lf 13490004101)) (node (lf 134702322573477) (lf 7896026214343152943150) (lf 134702322573477) (lf 134702322573477)) (node (lf 9076798001593970114710) (lf 140747555405846) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3187075)) (node (node (lf 1220741) (lf 783720896249823248) (lf 1220741) (lf 1220741)) (node (lf 2056371) (lf 1135023662652096576) (lf 2056371) (lf 2056371)) (node (lf 1925349) (lf 9076861041537218084932) (lf 1925349) (lf 1925349)) (lf 3522881)) (node (node (lf 8412526040113757855906) (lf 954857684640038942) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 14430036103) (lf 1130533258909286422) (lf 14430036103) (lf 14430036103)) (lf 1925227) (lf 3252619))) (node (node (node (lf 2483200005) (lf 900827139132686376) (lf 2483200005) (lf 2483200005)) (node (lf 1062952877763625100) (lf 6641611587432091074604) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 1728595) (lf 738665111585325064) (lf 1728595) (lf 1728595)) (lf 7986667575)) (node (node (lf 11610988683) (lf 918844280247222339) (lf 11610988683) (lf 11610988683)) (node (lf 65424767508503) (lf 9298122879135705120814) (lf 65424767508503) (lf 65424767508503)) (node (lf 12765570287955020955674) (lf 891802892078989348) (lf 12765570287955020955674) (lf 12765570287955020955674)) (lf 3293449)) (node (node (lf 12282159251) (lf 963865983540641808) (lf 12282159251) (lf 12282159251)) (node (lf 4362592311) (lf 1130504670667014152) (lf 4362592311) (lf 4362592311)) (node (lf 7047258149) (lf 1108015258624950352) (lf 7047258149) (lf 7047258149)) (lf 3293515)) (node (node (lf 127005875364007) (lf 1135006070465789982) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535120437257) (lf 1130538757541249062) (lf 44535120437257) (lf 44535120437257)) (lf 16980484331) (lf 3441023))) (node (node (node (lf 1543577607) (lf 963864884029186092) (lf 1543577607) (lf 1543577607)) (node (lf 1071961176664227982) (lf 7527091331768779194412) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 102762974708232082422267924) (lf 891787498916200456) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 7986815033)) (node (node (lf 11745222795) (lf 116561319559252) (lf 11745222795) (lf 11745222795)) (node (lf 9076653869361651925142) (lf 9298077846437966217268) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6241820749) (lf 882796792335859750) (lf 6241820749) (lf 6241820749)) (lf 3440927)) (node (node (lf 101165137297544) (lf 100062001020944) (lf 101165137297544) (lf 101165137297544)) (node (lf 581699) (lf 1130512367516958732) (lf 581699) (lf 581699)) (lf 15369543845) (lf 3391835)) (node (node (lf 57727112241161) (lf 117654187327518) (lf 57727112241161) (lf 57727112241161)) (node (lf 1044945627757707400) (lf 1130533261996294212) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 1648378493627318318) (lf 100060054863888))) (node (node (node (lf 11208417415) (lf 878301994975412276) (lf 11208417415) (lf 11208417415)) (node (lf 92487031301390908245950482) (lf 9298077842039919706156) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 48934106488855) (lf 1153055654421626892) (lf 48934106488855) (lf 48934106488855)) (lf 1711436585662906428)) (node (node (lf 5570224147) (lf 112155286552592) (lf 5570224147) (lf 5570224147)) (node (lf 12416622761) (lf 7896125297933001785398) (lf 12416622761) (lf 12416622761)) (node (lf 1827031) (lf 140749837107256) (lf 1827031) (lf 1827031)) (lf 3244337)) (node (node (lf 1400995) (lf 1135023662652096528) (lf 1400995) (lf 1400995)) (node (lf 125907840344261) (lf 140754333843470) (lf 125907840344261) (lf 125907840344261)) (lf 16040911047) (lf 3228009)) (node (node (lf 128104447402121) (lf 783718700582027304) (lf 128104447402121) (lf 128104447402121)) (node (lf 59928551661581) (lf 138004682096720) (lf 59928551661581) (lf 59928551661581)) (lf 7986913395) (lf 138549404860432))))))
set_option maxRecDepth 524288 in
private def p26682 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17d466646518ca20b6464a4011998637940088ca700c20254300c6bf0eca1bcc3004653835a16b62d68245198d18060308175199a17cc663856d1c6103fe1ae80fe854b06bc0d4856d0b5a331a07fc03706f238bc22b80ff19920a9464345ad884a090c64045a9892632522cfc175035e15b42f98cc6802333042bc817d002232bc36881fd192a071c02f82b705a2025466586b709021e9c369813b01f60a9e0ac8c86802305f400882a71b1d11ae10f8322854f33042bc8367175219843338ccb1992153c3018d7b0a6a087c1f885ae848f373c392413d806e38ba07fc03706f238bc2298cc90a9e194a008c2b7198205f42bc83670cc2199c6668ccb19920b6416a82d70a9e180c64a853500be025435c86c10d6e1ea438a87a70eee1c943cc86d30022145c07f813b08f639641d180371cad03fe3018ba901f6321c23580fd091a124426a85ad06460a9c344862e81fb180c32540118b3e332c66486030a9e33342bc8ba90c9611ec2468491027a04ec00780fb01fe03f4643846b09aa16a466380110a3618043ce87af0f7a177c12384fd0d2911ae23586878d0e18b272cc57906ce11ec25183a306f2395e1e98cb89bcb37946614e5582ea15cc0d74e4d8af61b42723ce55198d37560ba82bb1baa02526f2ccbd00c633047238caf1c9a329c0be857b03fa071c1688de49c9b393465e4e558be63332729c2430359391e031835f0cc2199c04a8ccb19921b0435f85770c061c543b287390de639446538e5305b2391c64a4e5386be19446bd847b198e15ac1c84e5186be05d42b981af07220adc23d86509c9f32f466080631bcb332c6f28e489c9b018c04a86c11c971c5439c8dde9c930d7c2b7847d0721391e23f838c9c8b38b40494e438f4e390635b80929c7f1c5439c4e3d81f6321a71dc7650de538e620680c89c6f1e642ef4e359bba36fc3bd4e33806605346434e31848a06b2717c35d0a8e11541bc4e2d8d8238ae38a87391bb938a61af838c9b870d7c39a838c893b0d9c1ea8dc28937126c264849c9c4f111424c4e258c06156c29a4e2382ae321a710c45706f11dd61b287749c3f017c09d80050125387601b80929c3700d40188c769c3315bc24283909c2f1e040498e158eca1afa171c58300ee0e8a170c2e1062e0b8a709c0471bd938462a7859c9c1f019405380129c1b1e7c3644e0b82ea076c704c1ad1c0f374c0494e0582ea03ec15d81af1c0704ec37882b58f2a1b62098c19502620ac615a8311056138060b084f506a21a546ac816e9bff13fc1ca84949b0f020c6c34dfd824613a42394a5b86520c941938a5a8c6f0fac21546318c6e14843184dfb8c32186c58f40b5886210a405a80e29bf304140164df788ca13526fac6030c5d37ce301855b0c5d37c61a982da8f071c543c14def815a038a6f6c0ad019137ae339869a8ca7180c319464f8c9e14a432941c982fa16140e447138f860c3439087128f470b1c3df87098f461c226f4c64d0c960b6424b421982fe08640164de79bba37966e480949b97018c6e54de3857a06ba6f0c0210a69377e2b98ddd86be0e3a6edc35f00de0e426ecc2810645375e0be85810a6937560d78dd38e3e1ada3d6c3b30f5937466e889530c2e25326e8c6190c3625fa373c6e71b9f1ea435c46ff8f3e1bfa6e6c58f035a1ee638f877a8df71e9c37d47ad8f5a1ee40484dcb86be0e3c0488dc98e5e1ee63d386b68e9f1ee43dd874e9b8f0f2c1d88b429b8b185c5c64dc3809a0e1a304c5350cea182426a47ad86be05d4376872f035e18fc1c847a180261b943d3869c8d5f1eb435787690a051ac635887a09b830d741bb4dbf8f4e1cba0c5c173031536ee33a8dba9b7b0d7429e83bd06ed36ee30284d48167085c05980e29b7318a43464db78c4a187c29a4db5865e16ec34047578ede1dc438e448989121d5c36f468f89d61a3a6d9c6730d1a1a3c30185550a6936c60bd804b0aba0a8c10081a28d47004c35186a09b5f14146d6c6971b57355c3b34da98aa20e0a368c17d059e07f40e346a98d521b426d3c46308ce13526d2c0b3049a038a69ec289064533e614082dc99ef34f467a8cf70cba33e269ecda51a62198469e4da58cd2197c69c470b9b361c2a386c7950e19368e1b2817b00b200b26d0c385070e367e27284d48d9b1ea4366478d8f4e1e326cec55f00b20e12395c7650e55366e3d486e69b2b15fc2c382588db7365436d4d998bba097235ac6db0d6a1d9c2824d9782fa07226cac7bb0ecd049e08d81270059364e10b825c9b2313942384d8f82fa161c0e44d8d8e4e1b0e3cf86c28d9f1e5436747898f3e1e226c5c6730d1d36263d487249b0f161c0e347538f761d4a37cc7af0df136166af87688eb31dc43ac47578d621d5a6c1c4eb082d360639287a90ef91ec630c832d0cfd1c1638287a30f6135fe10b82589afb14743264d7b8afa19326bccd570f5535de1728261863a09826bac17f03020c8a6b9c217047935c66b283589adf063c19882369adb0da41b584d49ad711042444d698502359e10b8331064535966af87188eeb156c1c3471f8f4e1bb2359c6b30e3d1a7e34f87750a35358e080802c9ac311142394d5f8f5e1eb26aec7171ab71eec36d4d598f821b863b886e09aaf1eec3dc4d558a361dec3d387749aa71ee43dd87168a13058427b834302dd141e28484b50a0d) (q (ReplayFast.packedGroup 6 0x1a8438a87650f521ce437986c7072206c409b80d68da70d941c346539c760e42289ccbd1cae144c36983d90ca51b4e3698cae8a27144c3c94e579cae1e4a731c4cf0996125272bccaf197a0d7c0368e57194e15cc730c2bb198211fc1c887370eca1bcc0ea8e549cbb0c7412b4e57997a144c036835f02fa15ec28681c719720adc72b8cc08a2701b4657835f039607fc65381750ae60aec28981ae9caf11fc04a8e228f27054464a46fb8df61bb2369ce631982332c33385771c223322289c6f50e2a1ce41c8847f198114362bd81ff06ef0f641bb40958082115c07d837902761c8c044c7a70da5004666180110a1a0254044851303961e4a289ce510a26142c71f8ca700c2395c0494e3f83fa1e4e73286528a1b32bc0f68e3f011202545d4850d00c201746538c8102fa02b4211841d1cea194a3adc75b0f2a1e4c2ef450d81120254728850b0a1a024c36087150f3203ac6408def084a09042ef8cc69b87198466546898a26142c164c2bb035d05961b280531cdd025665e80950396018c0f681d701d632bc6538c8102fa15ec0e382d10d12332a07fce491c76373a04accbd175203ac0788c8118ee02546578e6b194e05f42bd81fd038a071c128824d059205941914095811232f40758c8101e231dc6608ba90cc2332c2bb8dc3194e05f404a81c5038e09340b282d4812b15ec66080630a6e2ea42cd8095197200dc2a380ff0125396e1f5842e9b9f05d46e74e519cee386a2d4c2bd057616a46654089811238fe0788c768b2f16842de40898b2e022472d4e0781f604ea044c57b02fa165c0e581c7056e02240f680eb195e320436882d1015a32546658689197a0d9c6608e5109021c8c3d386d3027603e407d8e6100591a262bd817d0396071412a8cc70ad209043448e71198a1cdc2d08e5c8b2f165c6658e3f197a15e4703806100be329c64a86d1195e398e3308cc09c13013c6b14e078b2e332c7318ca71c12386c73c8c951c0e15c40ba81af057a054c6574e099ce638fc65e8e770b2e332c7318ca70ae205d46f782411c1139e62b881750586381c0d74e639c7e32f40788c771cc639de2bc8367175200bc01b80331972321c2a883d3070a0e1c2058409074611947194e639ce638fc65e80f118ee05f45d480ad083a108c73a8cb901261ae43d48e63198139d61b3855100a60f4c1c28387081600b422484d49ce703ac6404e51815a15e41b38cc11ca232e402983d3005a0e8c211844d093138ee71d87369c7f165c665806301e231dc738872f0f4e1adc71f8063012539c62b78ddc9cdf10341c24e6d81e238fc63b45978d1203c463b85971c7f00cc71f4601891a13522cbc597194e018430080929cd305640498033190d38ce27f84d49b8739a40028dc31c6632526e1c061057611fc09d86d90f2a370a735ce6900660a9a725ce4b0de939a60308e439bbe390c3974e6788b23322730c04f190d165e2bb817d0b2e32f46608e61038e399416c8cb9192a00dc02f80930d721ea4731c7251ca139866608ba901d603c46408c771cc232e401b8e510e4a1ea435c809300be325416c84930c9d394601b835d01e2394463b4e618aa20f4c04a459782fa33142bb835f00c6165c0e281c7056e0b6464a8e6101260014660847f02761b643ca8735072215ac0758cc704aa3202730c2410d821c543cc80eb1902095466385a10ad6177a72cc56b1bb9165e031835f175203ac0788c8118ee33042cb859b012a32e401b80930d721ea43928e5186f2115c71fc163190d0256056817d06ca014c1c28387005a102c204844901290e3671f838c812b135427f8def0366193a008ccc3002202547288e5a9c5738ac37a4e51812a072c29b817d0af6071c2ce82b71ca2332c0f68caf0da2325472c86539972150c3294e5987a6330472c8cbc9ca315ec0be809503963982329c689198919460318e48812b1a2404a42d78c0e0c8a16ac2d505ae0c8a07fc0ff1991025629b85130a1633142a08543199232e43288e6519823944665809500c2398c6534095812a1afc3b286f31cc6194c6534e6383fa19846574e518af20d941e983a309fe2ea43018493091a325402f80950d7e1d943798687194e06bc727c2b70c991a1e301836502fa38941f885e109aa17ec23386868ca332f432885771c9d19460318cc50a82332466080970d821c5439c8e49199603fe30185110a161b0435f87150eca1ce437983911ca211ec23f8651194d004666180ff002139662b78e5881ff1a2407f4e198f521ddc28d416982fa071a07fce5b1c3203fc66581cb1cca32e4660857906ce33140be81c7038a07b415b8353195e1b441648c95090205a207fc1cb1cca32e401b8cc11cce329c03081db195e398c07f4e678af2072c0be8e619cc2071a732c57907a60dde2a8859c82d3017c5d4835d006e023c35c86b70f521e9c39286d306ee0de409d83ff08ae03e463b8c87009e00b40578169064539861688e609cc7091c0474e6183da32ba72fc00301b139762ef87650f2d386665e81ed195e072c70c8e5b83ae329a72cc06306be11fc72c83909c33018c1af817d0af61b440e38c95056e0b446658e19090a396639787350f4e1e5435b86d9011e001409d4e578d7e1d9437986529bcb331c2128c809bc705d40308dcf8ae2378a04bc0950002025a3cec2d1038d004666180110d13) (ReplayFast.packedGroup 6 0xe3a1c3c5850c950dee168864e85971b043c1858e838f1e0c36040a580120ee40f8872f00231e9c35b80931cda025a004c479038e30f43558011074a11e40e38c3d0f26330c1038cc10af2384466480090cb2332a004c011074a11e40e38c3d0f2601dc661820702b6321c07d800900d615e42ce852106ce0e8c23d80a51c9e04ea052c793198615e400883a506ce071c61e80770746123423c820702b6321c07d800900d604cc7328cb9008216742a68cc506ba149429081750daa1ea439286a106f6004c1ff80a50c9a31dc16580471bf1071e00481d7001201840ba8cc30f2615e41b38011074a071c64a808109260e8c7288ccb09fe123c6608571078632e42d6850d0d7a06b20e3c1c7056e00240308cc30f260d9c00883a517520b0c6658cc1078632e42a885a7002a01f41c38385190213940758243080e193c2488600880f10242038c771c363314046822d0d7e09dc3b287008b4f330c3c98011038e00241618ccb19820f0c65c8551056e01840ba857906ce0e945d483a31ca213fc2468e75190e03ec2d6850d011a1ae435f87a90eca1a8437981ad0a2e15b40098cc7014a109420d8c810c9a383c29985a68a1b330c2a8879306ce00441d28ba90a1916b600485ad0f251af637687a708cb1adc04641c78022330c730800900c205d466187930af20d9c00883a51752071c6658571035e1bb43d386b719820f0c65c8465192a02041d18e5109fe123c046850d81d603c46408c77083a014c26a840b0709119600883c3197200240ba80610ae206bc37887950db21bb43d386b70f260d9c1d28ba9090204ec00280fb011a321c07580f100ae320463b8387070a10242348465054b108c26a41c780220e9466187930af2002403081750926325466083c31972071c03e8c81048606a437686ef0de21e9c3cf87950d6e1b2436c850c838f00441d28793198615e42498c95001205d40e386d90f2a1bc4152449386ce020424983a28a1b00441e18cb9001201843c981c700fa320407582431cbe02320e3ccc30f2615e41b38011074a2ea41d1847b09fe123409d8e751c7900260048ca6801f177c28d878f0f521dda004c6bd187a11e466187930af200441d281fd1c223324041817d038e0b4466585ff056e07141208367074611ec3688c950a1a167471f8cb90bd215341ae8cc7198a15a42d085df0f1e1e443d4879f0eee1b5c28d8009001d1af63c98083198615e423c86d1192a017c00883a503fa3844664817d038e0b4466585ff056e07141208367074611ec732859d1c7e32e42f4854d06ba331c66285690b42177c3c787910f521e7c3bb86d70d7933360358e048b531394239459f848a379223cccaf198239ac6608caf1b86330c2a78ccd08f2329c3c98cc30af200441d283671b5e01dc1d18493192a01ac2ce81cb195e16a42cf85f31c8e38da73ac057070e0e1423484309b5f30f46d78011198639862a88cb9078633026d7c79308f2330c2bc8011074a08242ce468789ea36ba2d3ce7518ed11e63c98011074a330c2bc8caf08f232bc61e8cc11b8633043c98367198600441e18cb9074a2ea42bc8083074613fc2468e6b0aa205f43438e250b4e170426a84671b51391e2f985f51cc11e1e3d4878688630fac26a442d885a132c2184793997a0d7c0088cc30f2633041db83a91c8e30f465c8ca7040e0ddc03785730aee05540ad8ccb192a321c23e80fb058604ec36c87950e6a0e4a73bc0d90d8b1e9c3624e738f3e1e42711c22d0a860ffc2cb4e0380c603ec70146fb8df609da701c2c3090a380c72a4793997a00446608caf1ce6329c1db8c3d0f2607542b9806f08fe381471147998bbe1bd438a87989b43029406c437b8aa232e429b8da100820dea739ccc11c8f004466183b7075230f42868cb88e1f1eec387830c8d7b146c007c00f02750a9e36c87950d7900466618011054e01f46408077187a020c653805b03ae03ac04b86bf0eca1bcc729856d1c8d0e360ba80eb0486025c6e981a8854f00441c6815d054d399e07d84570082044a153c2a70021398666385a11989394e0ba81d71ca50a9e1c68153054e329c1c6805b192a30f465e857306be330423f83910e5e1e9c35b8159190e00cc0eb80929b4315442a78e6719710a9e1c6805b00fe01ec6408c3d197a03ac64a8c3d198211fc15380331b410e3665e838d00ea01cc02d8ca70ae632bc64a835f1cc136866d0808e9cdf142c6ee4da18d821c5439c8e28871b30f465e805b071a01fc653814d195e076c64386538066390a1c6cc3d195e32f402d8c95071a330423f86531b42329a329c35f0ca536866d08c3c871b3254657805b197a30f4660847f03da0d7c1c6465383b615cc32985129b4301ec739438d812e0e34360451385763952008ccc3002230f4289815d02a215e41eb8cc11b4216742a78e6e9b433254660857906ce0f5c1d1809d02ae07fc653806b195e16a40e584ff08f60f5c1b38ba9190e39bc73b8e050a9e332c28585170ada123404a8cc71972106c6d04e77839607fc653806b0ae23812737ccaf1cd7199c6644e5782fa361a71bc6f5198e1c542b682451c6d11e60ff859d0a9e33243338cc088eb11d4261847881ff01bc07f4e4b89821252363c06f1c96373a289ccc3002230f40ae85128d57055464a40d78ae601bc0ba835f014e090c70786ab0d4e))) (q (q (ReplayFast.packedGroup 6 0xf541eb8d1f1a9234fc20983fd122a17e40ec825519d538ae6a18ca10142035c1c5847f0936246471586011a9138ae05c83d91a3e34fc20983fd12e918060f781e51a0633546d881738cc6353a06bc0f51a7d00e63008ca11a86055c64880fb0072055c6488ca50136028404f83a501ce029c0328c2302e633543348d4907ae1f4469780d719d51f462bd85530f4305a40e281a30f060682353c55f03451806710815d0072328407d80e7014e01946a18d0302e6335402586a7014601dc03a8d2f19d6075430046a79a0632840e581f7040a33ac1708d490576159c3534173807202e40c1817303c208a4149823b0fa21e840c44e258abe0682710c1571921383617382e10576284a300c57302ba05440ab8d031942363c64842c9884a35320a7c567195e1df43bd8d890e3e350c3008c9102b6053c68182c9194136866a1815d198319a468147b98ace1ee2652c15d1a0510662c587931751104e20984c508311de62b9806f048a1e7a12ac2550ef1182e66087ac889f113c30581048b4f01b42d3473380d238a43fa87330f5238346d08ca49c3700f41fe8cc29c1f140c3568768998710f43a487471b1236fc6614e0b85020aaa702c585038937e60b182b09bef087c29a40dd84ba0c7410e802d020a036e26484cf085d001e06e800701b516ae12485de844711b41c440af8b5602bc1114de983aa144a6b4c43d1ad21eb26c6c543014e00f411680bd1b1a37026dec3fb1b7937961f5840e859301ac16447b98f7232da6efcdbf190d37562f485fa8f5b00f43d64dcd8a8e0de26e1c1af1c760e426dcc243035936be0268551070936a62f4842c9b4b15dc2ce4d9d808238ba6c7c47f1999361e15d87ba996307fc03a80a281fb15dc07e4ca582fa16040b4802d050e04123cdc79b196207646524d7788e2133c2084d698e221c9a4abc2bb12ad332e2ab87248eeb11b43ba4cc980ee1d921f7c3ef016d331e1a98d768fbf0c7417246a782ea1f7c0d786a70de533161fe8dc0998739bc6e04cc19b0232ba3dcc7b9195d32f6657853d00821df465ccd8906f132de03382430ace06b2657c53d0b1d32ae2bf83a28f77321c3d7ce3b19291eb61fe8dbc8f3f1e7c64347a98992133c21547a786a60b723cfc7390dea06b23cdc1ef03aa32aa3bcc58103891dc63b88cbf074e32ea3b8c3bb075e32da3b1c4c10ec51dbe2c383a28ecb15e41d14763898a10aa3b0c5710f59035e07380d68ebf16146f4446387aa118a1c6c1d707191d760308e0a8ea3076c6ea46ef8ace1bba3a5c5390ea1143602e850c8e8b0184729468980d61a223a1c3651c49144e03785128e4319cc6dc417182c205c20c4c173031106360b9818c86eb0d741ba416f82c205ba0d8c175036106a60ba81a887230d7c1c841ad82ea06b20d5c17503550e4e1af83928c030f0430046e38e421b8a37bc7710ded1c563b8876e8d831c5436046a58eca1a92353c7650d4d1cde3b287368e7f1e6c3a2473b8f361cea356c7af0d590c363d7830c808b1ebc022473d8f5e1d0a381c7bb0e051c1e3dd870687d31e7c1f447118f3e1d2a13fc7a904fd08563d482148d3b1e9c34e451b8ef2146a25fc763097d1c0e3ae84be8def1d8425f46ad8ebe12fa1f4c73d07d11a9639f83e8861b1c44186427f8e0609fa10ac6f704290116356804480271a94009469d8d3a004a353c6a70025329e0348e58992b01bc72a42e386ce0b8a328c3b70ca1321e0378dde8d1f19cc3474c8186ca36a263bc07b1b49183633a860c844705fc11141c582fa07120e1c17d038506960bd81a4834705ec0d1419f82f6067a0d0c17b034107060be81c087130d941c445af8cee16ba346c6730d190e8e1b383a288a30dac228419d82f60672348c6730d210e161b2838487070d941c144938b06124a61ec07f1c992ea60418d8e8f3b0d946ce423f863a0c6416e423b84760c4c11f4795898a10ba231c04d06ce156c24e838508ce118c21847938bd217e23c8c5e90bf9180602086008ddf076437741658aae05923c1c3531ad11dde03a81fb080d1bd638a86f48ea307bc2c742c983ba0b22397c4c31c951c961f584148e0315f432546ef82ea09146e646ed8f72163a364c5651c550026364815d00111b6671a858e8daf133c24f46d589fe1262368c3eb0851101e0be84068d7f1ebc3a8460186ba14f471045a786be18022cfc4691bed0de61ae8378835f05d40d742c982ea159c164437b8aca38b2052c0e5012100462b28ddc801330f466080110d920dec00481f108f6029465e86d9194e169c1e68e690012159c0ba81f10d7e1d94379859e86f71b2461e8cc1002200242c5820d00121b4423d80a5197a0dec2c380090cc633241c7c6030c990dee36b8008854f017c36a82a71c0d029600483cd06be159403180a50721004661e8cc1071e1b241bd85a700120f340f886d9194e1bbc00886ec8ddf00242b3817503e2167e0d6850d0b3d1b66004817d1b0e1b5e16886d086f71b240048cc10b160dec10646d58066024a1bdc00906f61b4632e8cca8d9300246608669195d1aae06f802c8d4305f42f481c48c0311fc1c845ad82ea38c22d3c0610b4e05f465345a780c2017c6538c95059e361a286c5671ca5124629e85630b1d12360788090871f0e3c65e44798aca38d2203c5850f390e3e61e806300120ee42b2835f014a) (ReplayFast.packedGroup 6 0x147c2d6cd490a9317cc6a8427f807231c41d9827f01221adc6df8e2908fe350a28fc03918e203ac003858103e21a8401c8c7100ba020c69783b90aca379a152c565077200d429f82a48a1f14bc28f8632814b00c402e80a488cf03c404b42cb80b21b4a15ccddd1a5d0a961658090800f001c2fc428f8f02385404b405b8a7a1b62003c03918e2001c07b8d3e800f0a3c6978da11a9a0a3c697805b000e1de467540078572347c6a6828f1a5e15ac01c8c71000e016c611807b054a335401a8dca854b0164152435780ae1dd215ccd4d051e34bc2b5803918e2016c01b8dca851f001c02d803918e2308c03e8d3f051e000402f8061194233ac6a183c9012e1ae435d83571b121c4468f82b919aa0a940288e3118f90ae669f803918e2350c1e4817d00fa0d9c662846718fa32440568e08851f34fc01c8c710572353402d803918e20a3c6488033011a1adc38f800d19d61aec38886b91b12001c69f807d18460d5c68f8e3118fa119c66a80510549119e01c8c710066152c06b8d4286af1aec38886b91b3634fc03e8c230aa20f4c3b2841d087a0fdc640879d1c56044c66a805308ce31f46a7854900750a3e0038d3f00fa00e46388c23059a0a3c0178035006e00c466a8d1f18fa154c1e986d30f3a1d94234840902250b3601c8c7105730f246a1428f9a7e016c01c8c7101221ae435d8d890e220a3c0b18c7c851f0a3c02a805719aa331468f428f851e10f2152c1f90fa10a3e1fb83fd1a3e154471540a9883a0a92006c56d0b59001e6a6803918e2321402e824901d60a3c36280d9014e31f40b18c85000e340c01c8c711a9a0a3c38f800d19d607f46df86c500ba03ac12480d9014e31f40548d2f1cae0b3415b857b010607141b38c3d194205f4044827f00b6324407d808d0d72362409d847b0eca0e941e980dd1a3e350c02880d70a963352147c0071a0609fc01c8c7101d6017402d846484ff00e4638802f006a00cc66a8c9104f3080c2a9822f8542068a003c03918e203ac02d8d4d000e000c6a1822f0d6e025c1e48d3e845f00e463880eb0492017473b40a99b42329a006c56d0e89002e14a8e20800f3534610805b049200e463880eb1c5e017471a86b90d6e1aec37f86c5000e0364006800b0152366c13b8279064e0d5c27e86950f7a1f0437c830d0dc208bc147816f031a0ae4287827e9c5f00e463880eb1a9a092402e805b0062029c7178e35807202346384e218a920632662c54b198903ce2b5803101e6372a6e9c129055d0fb61f685ae9b730a0416f408f8122374c0d6405b807231c402d8e211a9238d40478c7d00a236e271ac3a5039600e463881d703c633ac66a857b0aa61672047ce211a9200bc01c8c7103ae07b40f180f119d6340c66a8c3d00b2328468f805f011e1aec3888d3f1c6300e463880f107fa10f2717ce770d6d38ae1e983849c4300e40f88c709bd3161c0e24dc98ad6018c01880f31982377202dc03918e2016c6dcc1e319a9368601c8c711b3b0ecc69f405b807231c46ce8d0300b6075c6754d9d807207b4638405b9a9a34fc0e5803918e2308c07b81f11a92154c3e881a300b6020c03d82a11a5e321464883b30066329c660cdc9011d32961d8858e8453377c675403b807608a40c5495780820a4c0c6439388f60e4a399c06b057606ba374c55d03451806140835305bd118e260849888270cc46b942c9825235820c4c1891a8509360a0810483f7154c0d0414f82e6350a089c4451c6503e603785730b59035e22b837880730544650803918fa011c06b8c8500ca03e469780771b4235241eb8cb10eca028c675847b0396081c1218d03057606a437882b51c0e388207ccca101ae321401c8c7d008e350c1c5849b029e03e467580751962028c6a481fb198103e6032857302261ce437a80f88227044c69f414f994211fc6428065074a09346a4856507221ce437a814f19d607646dc414f9a7e09341d28ca108fe321407785f90bca02840a7424d874a328423f838b190a019469f80ef1c521ce421686f50aea03e467581ff029f01d41c5842d038a055c120873281f337a465240d7807231f40238ca11a8601c406b80a3074a03e4675806b029e34bc23f857307221cc439c8d890dea37a4681815b192237bc12081ad039a180466a8d491b620f646a78d9d1a3d053e1d283d507ae347c6a481d9029d03e6038803918fa011c06b80ad02fa03e469783670b0e395c01681c506a60a1c0ae82de81f301c406b82551a9a00e463e804701460e940568ca11a86308c036847f0ad60e443988d8901f235241ec87d10af6347c66a81c50a96010c6e0824d07ee032419b823881f3162c2fc40d78142350c01c8c7d194a01c402381cb015a328461182e70cd2199c6a48d4f1aa207fc67582e100d60aec06b86f10de60ad439b85f31a9a15b469f81131a5e0d9c3b2847b084604ec23180f91a3e00b47158890822711fc1d7839081af06a464a8245059234ba01ccca11a8600e464284131c5e035c089820103ee08146818ceb05c235244ab8189878e34fa089c0d71c5e072c05c8cd5047600ec11489271c56347c652804d02ae0b9c66a8c9101f60a4c490818905621ba42ad86cf0da6114c0894e2f80e202e4051804d0096347c66a823b045238ac4f581e1194938ae1dd8d3e882700e464280710172028406b8e2b1a5e)) (q (ReplayFast.packedGroup 6 0xe842164c7d837a37c2638c5cd0b8614d2382c4f90e09308e1a2869498430cb430e867e97530a0c155474f8882128c31d845d0e9e1a523e8c5570da51bde37b87b48f6718e409982e08f4b13f413f429b865a0a6c33f46df8e121b7a3bac55b0709070e2c081c28eb3112408247518d661e923a2cd5f0cfd1c1631d86948df316c434046d982420aba35ec18f0d7a1b3634282388d7b063c15646bb8c3619b2329c07b005916b625385068b3f0d4434a85499ab205c229fcdbb0c650a6e382829a8a3f1ef46af87b08a1b0c7411c448f89c2185c33f446d9af219fa234c66d08071ac43df42b98c8a1a5213fc34b04f318f434a416b8eb21f02087c55d033d040e3d9873f08050406099863905bd02960d982568077154c0cf40398aa6012c0d0402f87ae3322003c2b904fe0294003803918e2308c213841f007600bc01a80370066335468f8c910aa6167c369403b8076001c05284251a5e00e46388d3f076609e4087846c8077001c05284251a5e00e46388d3f0766107c213827904fe04040878c230d721adc6cd8dbf190e3774675850b02fa01ec0fc81fd19aa340c01d8035031a31f414980ad1922013c0b58d6d09aa040c01642b984f209fc080810f014a00e463883a505720d941e98d2f1a8611a435c86b71b3636fc6438ddd1c5233ac285847f02fa01ec0fc81fd19423354681803b006a063463e8293015a014c6b18c9088db03dc04844699a7e0e94087803918e2102e07b8096857300e46388d1f006e09fc0808599074a09e408780a5000e109c212841f1a7e34bc07b80911b961ae428585731b12366c6e0837919d60ff422981f903fa31f466a8d03031a002c4ab828d1a9e3244319816b1b7509e600380a5007209e4638427f814a001c01c8c7104fe09e6031827884ff02940038279007231c415c802f006e347c0198c91006231f40ac827f19aa040405280070072308c107807b015a0d940bd802d0206046c350840b0812109c26a42b9807231c46a483b90aca38b40878039012631c213fc03918e2352413f8d2f077215940318035057109fe0528425000d04060528007084a0402114c53f0b1d040613f803918e2040466a8035000e02940c18ceb00c2043c72082291a5d0ae60878e44845308a413fc0a5000e00e413f8c7082030294003803918e2040413fc4251b3a34ba080c007014a040413cc4251a5d09563c0858e820300e46388101192200cc00380a5030633ac030810f1c85053e22c8dcc8203053c6a4800704aa00e463880a5030633ac030810f00aa09e413f810104521adc15c8092871b11ec15b8dc28453001c05281830451053e1c68c9102e6053a1c6c007014a060c675803918e201840878652857300dc0188d1f18fa02b46d14255814a01e403e8d2f007231c412a8d49077209fc003818319d60ae401c8c710772043c03082a10ca6324215cc03918e2029403e8d2f04aa35241dc8015000e060c6758061021e068c29b855f0aba347c1ef8d4f006e281404986b90c3632e213fc007014a060c6758ca1021e361c6814255800e02940c18ceb00fa34bc2b98079194200e463880610aea154c12a8d030b3a0e9469f80f70ea1095605280791942001c0c18ceb00fa34bc01c8c7100c2043c69f80f704fd043e05280070396060c0878cea830701ec12a410f8072075c63840a58572056468180a5007231c4642805d021e33ac0c18ca105760e320c1c14d057102960528d1f007231c41df8d3e814b0ae402b818301490b36360809683070ae40878ceb007231c40e881db03be335468182791a910296642803918e234fc07682cd0df2043c675803918e2321435b871f014a14346a440a58d6e36fc0528c7d0572015c0878ceb000e308c2a88d3f059a321c69783d31c561b4c20484210b3d029615c8057030635240528775029d02960878ceb007231c40c18d490ace32140ef83a5014a1adc38f805d035e11b42348d0288db043c67582b905760534650446982b20ae20c1cc85007231c40728031021e33ac02e8d4308da34bc2b983b708d233040c144698572154405c80570da60e1423484150aa20ae402b83eb070911b62a882b900ae38ac1f582b90aa2015c1e986d308d238ac05c8414883301440d042b999220ae420c8d488597157c1654419821e33ac01c8c7103be00cc642805d01d61af465b42b98a92001a152c05504f106260fc81a2830700e4638805d07a60e9415c417380aa157415481a2821f00e46388c8501d6017428f81cb0b5a043c69782a50db1043e6a1817303061aec63e8053031200e463887450d7219a43318d031a9e07d42ad8cd5071200d4229846d1922043c07d8ca1059e1062087c6cd021d05ce35d8c7d0312060c1b281cb07ee10242058d3f091e0dfc0b98d428e8b072c37cc039012e31c20b9c007184610842f084d51bae18140b9448f8106001c01c8c7118461dbc21085e908f610f426a8ba90e8e1d3424782b701121b0470f8ca08d77062401c8c710062072c04886b91b361aec36cccd503ea340c3348d428d7714fc01d46a18abe01641c44183839600e46388d1f078a00dc04886b91c2a36243c08caf0aca34bc69f81830f5a31f20c1c0070b16060c66a81f51a0619946a7855d06ce10842f0841b1bae059c6dd4183800e00e40c182110bd20bf45d445ad8b5a001a28fcc85000e) (ReplayFast.packedGroup 6 0x15740bd818f109214d475a81bf1afd01ee0908345042e0cc4194807b031e35bc7878d7904720aac06187ab0f6e15542e18181062e1acc74e835911323a9c413407b8662048477a8329142a28cc27189911e3219fc03d860f062e1b6278cc3451e3101ee19881211dea28cc27188470d0219fc2d8860f1d761b6418f828500f532e666a8cb91cdd01ee78788491e3e3ad42d8807a8df3357c37c4f1f8d023c3c2718a329e3b048477a4ee194923b84140833102420aac0c789fe9dc33b845244f1b89fe396a78ac7a513453b7627e8edc9dc33b84194826d154226c478a8f198f561edc78bcea71da13c5609083291e1e27fa789c07101453c3e198818f1e1d3bd60638ef49e23063c2d8860f0a193c3e15582b11d2e183c2d8867c861711146fe424b8616092c1624f0d869a05c2355c0e10d553c2e09082aa9e1304ac6e64f0185ea3c02783cdef002a37b2762c37d1c6d08c619882311d893c1631682ae9e070474095802c80f73aec03d4f0185da285276cc4e51db13b562cd8ed49dff0ac46c384749acf116465e47a1832e0284108460d850a1832209c3f10b5d01ee10b83311afe0974209823902fa02b403d818f03321e846b3852b1dfb0a0c0164d758662359c6ba82850a693bee538826715553be653882ff1def09c45104ef589da05b2779c16d1de339ec1594eef899e10a2776c2591dd20972775c121056537de6ba8df706452926136827314913b861a08ee0880f01ec2034ee980f605a24f8c27504e627c2773caab04d62882772c38907c93b8e0ac82b29dc30cfc5504edf850a0c8a76ec0d102e13b6e029838893ff09d413689fe9db30df42074ed7825e05b276ac1b30142083a769c21b07d93b4635983589d9f09cc52c4ecd866e031c11e4ecb866e031c6b94ec9843616ba763c13709f605ba762c16305553b0e2f085e50a693b06090833302d93afe0c782109d7b13fc2174ebb8662066c75cc21704713ade1ca849a9d6b178c2f385349c370e9c70d4a098ae62822736c5671cd9149e03085269c9f0edc727445d89b21172652c5651949182e1de860a8f730ef43dc43838ab60e0a665c3eb199535ae2798d6a9d5311146a1408d806602326c6c0e71b191b6619986d89b930ecc6e440d78082035a10ac17704290fa61b083e88d4b0d843524e2589fa3aa215cc34b057130862708c20827b0f0c09e414f8082053a341c32f0d0506262a98188996f076465b4daf8ab236ba111c55b0445361e02c8e248edf13bc6c34039840a00e2041c0830edd3ace339833b0d2217542e284d5089614d2758c3511ab6355c27e8eaf9d5205bc31c813309313ab6096816c9d57092466a4ea986a21a526f8c335025218a41574de7836637c215cc4f905710e0e1c184ed1bcd3a9e27e8d5b1aae05bc15f86949d4b13d42814ccb99961042751c217066e08dc11c80c3017e00b40da820b041217bc038825a9d430a0c3294e9f836e179c6bf4e9d82420bfc15882ab0c0e0a0c29a85e70ca51226244816e9d37140c74ccdab0d2935ae2508d6a814b0d4c0524e97863a0c440c782388ca7096412e80ad0ca51436198850d05593a56194848e9d27174c11e4e8f9d1e10ba748c6b502e13a3e6f7807d08513a36155811d043136be02882330349088e02b8222886300bc27f83d70aa212746d784e5088a10c2745c4e507d6044a504c5a71c761cca376c299141106b637681ac9d1301e40a5479f80de1e7a743c0430a96062a6f0c0231bc11e7e2b9879e92af152c4ab4e8580c21bba741c2cd0e593a0629e8e7f8ace163a73ec53d1b8139ee0288559046606821bbc57706ed39e61ed80a29cef032c2154e75854211ca737c4fd02e139b629c81df0b1d35766ae83589bd3020c6f446fd8dfa09da735c097038e1d2a079c3b301e51bee12286fb001939a616d81d5057627d2730c565195d397e2f482589cb318e42cfc4fd0b3d39560a3815e9ca714bc2ed4e5180c60e422d2c5a51bad393e03181e70125149e0ed8092817b149c2ed408d80be0232053c0a701ce02f2726c4f706a2370a6c6c3ff1b191e2e3c5872b1b811bf66cd86fc9c9713dc6e14e4780be381a722c24901ce09da721c57b0bf11e663cc81ac9c830d0c1ac472189ce0cd439045cb83660bf410745c18b82172c29a4e3f927a12ac49c471b8e121c6a71ec17f02fa095a71bc44508e138d610e825c9c630d941b4840e9c5f17242df85349c5b188431385349c5713d413c8dab0a053886294851d0c6509e61a582789c3f0fac6f3840e9c1316441cc83da9bcf156c1ab86d31b9b03140b644cb899e132c24c4dc382e236d636d85029b47355c6ad835119aa05c42ee80cb08651b5e27f86d70865368622284ff072a37fc24b8d9d8c7204cc7004d998366096a6c5c1b905c1361e19d868c992313bc6484d7982420ac26b1c55d034935460da820884bf13fc1cf843284b7097c18c825a9a9f17a412e4d4d8b9e103a6a4cdbb08a1350e0918470847f06cc11f82588d771a5420182f10d7534fe35984be9a5f13743d84d1f822e340e2268104838301ec0e04ceb9cae10b266ac35109fa1a5a664c3f3016d33162ac81a08e2718f413e87130d29330633684030d2932e60658d98994f13642568500994315742ac869084f313d413c445d895a1172341c5bb09c61a0a648c33b1b1532162718db49903)))) (q (q (q (ReplayFast.packedGroup 6 0x18f477e85e90b3e2c8406584ff1e7a384c79586851c5e0a1436c4f659b220bfc03d88b51172084c76083351e8a094c648876f0c42189c3478eb51c2638ba7b1c28105f63d7a6c8c2531b213d860b18e7b05613d7e0b184189ebb13f41a8816e9eb70cd431484e70d213a9e1a88ea69cdf0d447374f599e9e012c1554f3d8bd2396a77cc39907c50fbe10e80c107dd3aee1ca884989fe21226c8c9f11b21084e109825300f63be26c8cef714e1353e2ee80cb04b533ae675825a8d0711142e5c37d1b21084e1098f4504a601ec538827114420b061a9828103660b746f385cb0db1084e03d89cf15ea084c18e86831a9e3d12109cebb1e8a17a436c860f1e8a1a0c7aa83330582094c03d812114e222e457a89cf1e8e0cbc10987ab091e19f458e85b10c463cf47a84f579e3e1a5a341c317063201ec4e7807b164a094c538832f066604847a386d90c1e2bd445a88b91e8a1e943de8d5f091e1a0c33e8b1d162e16c42f486231ea20fb479e47458e8a1b727aac17f02fa096271ac6ab1c693d4e1f881129ea30ccc4d1812f0831152666a835109fa15227a7c2ab1e8e068279ec5350e1f164c2fc446b836e096a160c67708d5084e6ab8f3d069205846ad8d571cde0b04065870f0426097271ac25b1c6a06f401642c1869613f471282c102dd3b7e33a8ede9e9b013c02882b08c23184434f4f0989da0ccc78445fd8b3617f26bec6031afa18b27a5c16b090d3c9622684d482570ccc0958f249e9305ec0c082ac88333d1c20c82aa820313f41a88d5b1aae0402760c4ef1d813d1e155855d055d3cee31c849e9e431cf435f8401097a116a77dc3eb085e178479d4a4994923bea383c4eb0b9e1a421a3cd571c4904960928f2084970d1c6ab870704961c3a7a2c2531e8a099c129807b14e13d165248aaa9e87160c3264f418b0a193279dc42f0bca14d42e0855b081d3cb626884c708e13b9e0c78d789d3b174475c4d978c7e1104244c4fb091131f60688f2c8287050c63e4a15863a0a7c11c49ff93fe3b9a0ccc33103321e322f1c63902663a72129c5e305fe094a2f1c5e3062e0cc478582538bc628546cb825106a6395c129842c9b2f285403d85e3067a273c1a98af51e76365a79fc1ed03e2075c66d4f3d8bba335279dc0cb0bd2096a785c18f1e153ce631d859e9e3b31c4751c4130a69365e78e8e6e8bc7365c03d88b511722854751807b116a22e450a85e3142a01ec57a89cf06a213f410b825d019605c478ec6e10f821e9274bc3311e3928ce1a884fd14663352746c63b1609365e50a85e91afd2a261a88a889ab30a0416d4a1580f62aac135807b142a0bfc5104a1580f60cc445c88b5142a3b9c0c78d97050206e4155812b1ab1365e03d8a151dce063c45a88b9066204846cb82ab04220a1474b857b18e1285603d88b511723a340c78209142a02646acc18f06623562746c07b1dcd365e0c7817d066201d450a8d970a5635666ac8d6f063a3a3279bcb3f03de2d2279ac62d05593cce1f58432816702cc6f7823c9e5b18f42cf4f23872a3c3e27f8428942b063c1988049008e2852423c84718913bbe27f8eee9e0315dc326445188a2135277ec4fb06a20ae409b8a329dc30d3c3824ed799ba31240f38cac9ab3030c6ac4ebb80f62c9234cc6390d313a8e0df87830cea19dc2e685349aeb03442cf4a89842e095c6bf80cb0bba2a247374d4f8c7a167c0658d4e8b03097412b858100ea05a22f1c5cd0bc6179c6ba8eb49cb3055c1554d758cea35d26acc33102c602fc77e82aa83930844105807503912a266ac8cd48b9b173475d478d818608da3c2c78d0f0928566b7831d0555268e2748ed69323031c276872490931ea424b48479882074c6374693865219fa03dc27300f61a4c52489f105fe268c4318867068a3a8c31086271d6a211c38b884905020d4c6cc81b30196396416e484993460d147878a650f7e0bb431e870906b23cb42cf48479346356c6ab8e6f1e1e032c6cc469389de04847918ba90ce604847918783066a09d454486210c4e3b843df87c10f861c2437086b30d2609d41a28f011092211c50a899106b23ad431e8e6f1e5b0c0c16280cb034e096a770c3350d263b82791c33513fe0bfc349c18f0d260aaa709c1b70b26384c12d4ea382420cd4277816d0db235e43b78691062e0c7402885cf0be237b412e4ba9842e0cd42e88691054608e2544c121066a3cb251ec6391c4923ae2ee8f228d27174474b424b84961a4a03dc07b151201ec47582ff04ea28f2475c121066601ec47788eb04ea09b451e8ac1031e2ea47514f3182520ac2797c6390bba1a62796c4ef1af205b4119869099030e5c1ee45ed8bda00b43558c809e571a447948e2c9c27384c1074f29843e104a777ceef092d3c9e1ca83dc9e4b06541554f21832a0ac2544c27315111a3e2e7868e80f73c8403d4f238196396a790c2e706520d141ac87171aae0bec17f82751dc328543d2899080f701ec7708f2105020d4c36c89f10366379c16e85cb828e03f40a885ca9e4301ec13983450652299478782ed1e3f3b443e14f15872a10b2787cf1514c93a8672b849a822b05141cd849a82230c5c18e8ea0800b045400281109d3b3894519cd5902dd0406712810102dd226615580bf0186170e0c08efc80f70cc47708275024201ec14083530f061b6415586750cee) (ReplayFast.packedGroup 6 0x15e424d8d5993ee04744ed8e91193b136c26c8275145d313e0a982fb066a13bc34886271c220a8c6d285790af6126c6228913130e34cc1158008942b051c6ac49db887610e42568b26922733947dd8912932309e44c448d9866a13ac38385cf1c3d233e2a785530559108e26c8e2a883b137426c8b1e872f18fc64e401f803e166c1f1801f0b3617e420e8423072a1a6c3458685072e0bfc36c411d894e12b44ed401f803e3eac08e869b0ba20cc462786910c4e2644088445186622852201c4db09b2233a088c38907b9007e7d5811d003e0f7c34d84510bf1007e2ca85910bea3eac08e81fb0b160ccc627869b1bd61a44310812102da37b41f58e3108523c8c2648f630806057c7a7801f03020442201cee90c1e0ccc173829d02a6041446c89f7188a100a46ccee91fa20d543558fed094e12b446c4fed988a20be4178273106d3f466fb890a9f5704741f1811d189e17d42c880171e521a6c79fc01b003a3bce19a8ec99c5a1a42627c4c11fa1261e4f389ef1dfa261a623c4f51d35310e79f8c4703b207bc6214c479e7e311c0ea8c4e92132454484891109b63eaa729c4eb081d0e5e14183968ce3148472944518b92173c1c44397863e0a14228411d872a0e5c211841d02420ccc1b3811d0bf219c434d8ca989de17442e78ded02d919c6090801b0d360ccc71784ef0d0a0a14779411d86660d9c2fa8e651a92006408e4403921e09e42018670988b32a462281cd187d32a60f181d71951059e276840e823b0ccc34d8d4909de1a44015811d02da38b476481669a931a6c7f584ef1a921a427f5c69b1bd613bc26a4fe382f63f8a427c84f0faa09943e7484f84e609b4427424d8506093205ec51d01793fa6479826f1f8d3f9e26e84db12f1005e00b801501c527e621c8b08927327e449c827504d62a8a49cc96304d224e24fcc91313f209b450c4fe58d7e116a7f1c17d04113f866908d310772318a76dc5571db538fe173835893f72c2c4fd8e3f095a09a448b4fdf80ee3c4e02580a28db71b6c0b74db589ee36d40b74ee380963c4a672c43b086a2452667cccf19ca074c0f58c4499cb30fc0ef8ca8999f333c63481d119c9278e05083de9327264c4f1450d8662066c2a782390a1a0c747714fdd894e12b458d4fdb84e6261a494c93b04ca24a27ecc4dd09b627627ebc6df15313f5626e86929f8b1b7c4aa4fb984ce2aa27d4c4dd09b62c624fdc26d04ea12b44fd496f895a12c44b749f7894e12b44bd49e393323f144d4490b921627dc7d48fb89217278c4854f3582f6060479a4fd38ba626427e8c4c5085101e603c807102bd3f3e2c686709e6b14cc2928f349f9b267c4d28fbf1ae33a541948d7093273f344c9826d11e53f36132827311e93a4627b83431d213f2e1398fc9895a24027e3c98b133209c447d4fc584ce23ea7e1c34d1c953f0613989929f7f0bb44cb4fb99f7227a2557c43b08722aba585c4b1095a2c2a7deca671d2a29827ddc439144927de49b89f704e2290a7dcc26304ce24427dbc4ad12552cc626e84db09b22cc27dac32706b23b1c139834311f13ebe13a8fae9f6710e458a4fb1895a27527d5cf0504e623c26e1cfab1f6229745378dc313313ec6782827511e53eae137827112aa25a447d8dc389f60d246e14f0589ee0d0c6e1491f855e180c7a38f0492173eac48f826f1215278e139826d04ea278a7d7c327065224c27d6ca43065e2ab27d5c26504d224227d4c26b04c62492754c4e71b6e1a3259ac12302d92bae2ae862e95c72b8c59a8aea95c718645714e8989d23aa263bcc7705a91b9e04986e703151e360108fa90a69059e0b3840f1bd9007e00f8e88804b06443c6401f804a007c0714fa99bc200a407142c786920b1a7b4c13f1ed11e8e09b87a29f4f0cdc77a4ead89d20cdc0618eac9dbb0d3c76e410186a60402571c61715c53e9627f8eb09f470c941938a5889770ca4340424b865a355c12584bb04fd3e8627481128c13160c3044f9f88823e761b7845a9f37174c7664f99819610b2663c0cb198d178e1a981b306a213f46f385e305b91c6e13e833f1d8e1c6c1624f9786720c8a7cac55b0c650086013802101c53e4e31f84a30cd93e466f98472966b186c59a4f8f8c0e18ba7c6c1331c4d3e2e1748ec6868f18f41a34f899f122b541768ac89f130bc41758af49f0f0a2416e4f5783660d4c544479589821e5263dc1b306a635fa633c3451ead30de63380f501ee30da633cc7b01e2319a145c67505160c8a65ccd5b1aae32e27c2c3251ef5092e13e824a9f070e541f14f81813a08427bfc17b02fa082a7bec567035d092e31e824a9ef70d147bcc2f106b13dde38b8d570e09358e1058d63041d331e09986390bba331a7bac4fd06a2356c6ab816f0e0a389431e813a9ee715e429a4f7189d6173c3924f6f8c0638843264f6d8366331a7b5c0a5063a379a7b4c2871bcd358e0258d628f470d2c32287a305713d9e0288f658aa6068a080cd5b1aae040418e8cb89e8b051c713c4ff1c4d3b1e19f835899730d4465c46df86923b1a353c1eb1a01016602c86a6858f04dc27d82c70dbe05ba760c23d04720144374404f80a2013c1554e8d8c7a3a321a3c3470e2d36462cd82108583058c77842538c7a11a2109ceb5022101ee7b28d9105fe01ec4e788b51172084c76084ef066a3d1412982c115ea)) (q (ReplayFast.packedGroup 6 0x5ec1b2855f0a6a15f46fc4e038cbe2efa6fccdd31bb719a432e8bd29ba72f246cfc65f181d34ee69d8bc50cd22faa69dcd3b179e19a46054d3b8ef22eb43348bb496ef2ed465b8b76835b14f429d8be280cf019c0ec8243035934e61d383fb0a8637740008dc0835b159c0d64d23868a137469c4d1d895a136475246a985da3b1a344c3eb1b3d00fe07d803f021a1b2c354871f0dd61a240c646e78456078c3734c61806e07cc2b28e17195d28260e78a0898b7316c68e8c609a273b5c0ed81cf188134366898d231a1a0eec6964d1d9a1a0f0c6964c5b98b631b41d68d1c98b70ea41db8c5a9a27344c68e83a71a75344e1c583af1a25370e15b871f1929123601881d7091936b603081d70121368e2b98dda8f170ffc01e878b1c45344e68983a91a4535661158e869a933c7c61149a389ea268a6a1c0091a820a5467d4d3986523a9462387690ee6357c35986930cb60d62672c28105f6374a1fcc4ad0c2e138c22084f3194e1d9c3b486bf1abe116c33f867b060a0fe43814213850a084a661c4b10a0d06160c28008988b141c3ab8f7a8b8b17141f645d58baa18943484c4386a21c1261ac3251ef130ce27984a70a052ea61a78c4693f713a46a149d385fa3b52484c0351c9d1ee60ec87b891330bf47b445eb8bd63ca206ece3d01b920e62778eb28ca73d54329476389da387a3b0c4fd1b451d3e27c874e8e270d2c38946db874e330a369c1331c1902561ae80948d7701bc3b045c9868a1aea297c4f51b5a140a286cc57077a31a2217c32f0cfd109e15c89c0824b38ac52e411982320492210c6e10f8209e220dcd5704f10716266842a838703447e1411d8d021ed438a8ea481b713dc1a88e9a815f0344786407d81d6039c0778c3480571334269842e804313fc24b401f815e0084198801f024200ac75f815f00fa17c42f485e50bc217b406d87630d363bcc01181c51886047206dc5e10bca17c4210841b084d01f6198842d0f2a17e41b3808102da08cc44c402b80420cc40908ef505fe0bec34d829d0ba213bc4e98ba90bf205b415186270bca178401581c301861b4c4fd807c815f008400f85f3085a1e541b38579015d02ce07b80f5186502be19885f50bda17cc2868a190a5e3bcc34d4021815e007c01081290f2a036c23986290d3502be2e480b3015e17842f285f10666048434d84ef13a63cfc0b686270c4200ac62280c9004e00a4761402b87c60e54210841b0055183636d85048b9320e405980af003e242421680db0f2a0ccc090815f02da124c34d833306ce17242df86851ec23d24306820f199f161c29a4909816617e241cc0b3003e1e541f28333024205b448585f8816702bc00f80b30be610b43ca85f50666048434d815f02da020441c84ff0ec902ce2f9801f085a15e41b387950bea02bc2ca859b01662422654c17101de1412484c33302422422059c1810165313e23984710c56014c1c24c4586660fac2768e1f081e1c941658df89217103476d40b3863a0a1475140af921617a42f8869b066a13bc090816d015e02ca485c01f05fe0bec48545af89b613645174221844216ba50cc53504363c724fbc27915f9242e675890a93a70cd434849a39d3214124c3c4f5184524e64f98273123924267af816c80571a6c19a84270056352241cce5b085e10b41f883f30af23cfc06445ed82f62422213c8390d35107e2778690804317c42f6401f803e109c2f085e5083e17a42f8869b066a008441ccfeb09de0dac7644833868a1a1a3e6c4cd09a610a235ec4dd09b628d2208cd87082117b67ad869a88eb0c741408eec825f0ccc4d1401f803e04bc34d4355878a343a14ec5d11eb504be19989a3025e3d6c3148ca900a611d2126cf3703da07c45e5411d907220cc13687cc80fb333c4898c631a1e34c41e28938803f0474198801f0d36174403e83eb09d61c1c72984150c4e014c369423189ea1412059c2fb06aa0a7203ec11d02420cc434d84ef02da030c056801f0ba21a441c184510c4e37ac065807d04620aac03c86bd064605ec05982510bf216742bb852b0bda15e4092824d1ab22c2a126c24d1a42338c67a8c631a1e34e415e81d5075a1eea126c24d1226136c26c840704ea2c4a03ec121023a0cc434d84ef003e1744348862705fe0bec0a98ba905460704059807d0bf236944fd8939188a33940048c6319c6326c6468d391a42078c701490982fe08e247ec4db09b22c4a478c4db09b22aca46ccfc711b209d47f448d99fb623c2345c5590bb5093646c8909086a23f47828962823b007c345811c824b1134126411d8d36047419a82ff024213bc0b68ded1e0e384c00e801b024a1a1479549099c9a23fa46cc43b087239344e9411d803e0474345c8d90d35101e26d84d912e50b062568916823b047434d8335024213bc0b684191ec637b47838317063a3d3412c8eed0d0a390a14ec3350ce613bc191829d0d21047634d801f189e17e4345868512122c2c0ac815305f60b9c19a80cb195205b400b82c1062e0c7412c84071cae126c4fb811d13b632e4748871709b613647da8a7a9213007c34d8c4f0bf21a1434585f902b2054c17d8335019632a40b6801705820c5c18e8259080e395c24d8dc31226261c4848fe104e628626e1cdc309b613644b9827114f5313e2fa8c4f1616054c19a80cb09de1a443138e111b4a) (ReplayFast.packedGroup 6 0x2f8c3318bda891b2fcc32b8bf4835f06bc1e5858e835f19dc26984cd098e2fa46008609035b195c601400d80c2080c0e581ad07960ee465b800d17fe2fa42128b74835b083c33a86730f76072c0308203035e06b43c08e15173201840e58203035e1dec0068cb717c22dc42128ddf17ad06b60d681cb1cfd11e633a86730f7506be03082030ace083c0e5800d08f22ffc07b81af05460a846138b8b0a7600cc0e3c58f038e36b20d7c061001a157c1b28567035e0adc33b84d3099a131c0bd848d185218245f8809711271adc6df8da308f6193a246c061001a19d43398657112511e61018df90396018410786750ce615f454d837b091a2d8c23c8e6d0cae2e845d18daf15d62da25d1c6750ce62bac60f4ba18abe19dc33982a3031e307c5b4840d0bb511e6101820f00c211e454d4b638816300a54dcdf90afa15fc33a867317ea195c3dd8bf291272bac61347bb85462baa101c20f040619cc34d8c1a8ebb0efc5fd452787662fea1c6c2251bf201842bf8c1517f603dc37d420f8056083c2c9838c872718ec618438d82f6154c5f5838d17462d8c01586770cea37e429a839317ae00dc2938573877e2fa2293c1cb0cea1eec5d88bf51bc61bcc70a852687270e4c01b83ad153615cc18f831b05ba166c31e88928ae72efc2b9875d186209142f98c28953719d43ddc64b028e19323d7c7af1b450e4e0e58675175e15cc1c98be50c96193423d82b71536325471d8e5087272ebc2b981cb1bc61bcc39b80630c760e441d98bd8871b2e845d1802b02f62d242a98beb16860e4c6fc838d16810e4e59e857300de072c190831b063e15dc2ba82dd16a209645a68dcf057a09143798b910e6e0e4a1c6c36d17d62d0c59e87bb16a22a6c2b9806f039619d4325838d0c991eee5a18b3d03960af43dd8b43074e2d125f5c6770cea0d9c7b94bc98cee134c26684c717ca2f5c1b38608974b00c40198b5697472e8c5e18df91742164c5e54ba38056083c0158b3f17462f141d68bad03962e943bc8bce974b17cc5ea4ba38cee19d40bd836717422f2c2a98f72974300ac2c5820e973f0ffc6e04b99878a38725cacc0707722d1a5b1c02b041e164c5b14b9386420c6c12c8bb117e20af41228b918c762a7a5b6cbe7075a2d4a5b1c17b063e0c6c16d802b041e154c17186770cea37e429a820f099a13441b3849f063e0c6c16d859b16c62db45c88b5117ea0eb45f24b91912a0af41618b9296db2cf45d883ad175d225631d889496c713342688367093e0c7c18d82db1126231c3228bd3177e0aec5d24a9b95362d1c5f583ad17b52a6e54d8b41076e2f5a54dc3a907862d0a171c6751e0100ae33a831b063e07dc100815105b600ac7a182e28d8f1b1c5ed83bd17f10b8e18f831b05b6133426884970c9d06ae5e483b5178906a654d8bc4805706ac0d4820100560b8a54dc66517e50b8e1718ddb17d500ae0fb831f063608040a882db035606a41d2820500960c8426684d102f60d9c03b8499195609640158157020a00b40568cf7078e2ed45e48c0f18162d8c15e824501ea24d2363c3c1078e2f622d3cbd50cbe30c2171c3b51ba50afe15f83ab076a2f6a15fcbeb07822f5a0d5c151040a07dc5db820117962e740e581ab17da15cc0ab8c071b1e2e1a0d5c20503ee2edc0d48201039605440d58bb717962e741d282bf084a30542b68157180e2e1c666847b09020b8c60c42bf976e2f2c5ce82bb063e0c6c16d832104ae00ac1b386770cea131c0bd857f1bf214d45fd8bdd0ab2379460983fb153906ae12282be835308140fb82010356072c363871f17962edc0d48151173906a60358513057600345f681a9057f38c460a41ab8d8e36fc38f820103ee072c18d831f1a761df46c4815105b60afc2b38cb7035601ac399800d16de2f3c5e485a7084a2f120d5c675099a13445c98b6d173606ac5d28a9b172e125c0378655001a15f45d04a9b8cee134c26684c702f60d9c2c186091bf215642ae8b95173e2e8c1ba8b9883572e6c15e80ff03562e5c122842517410afe0fb81510d8e36fc5c882bf1c3e2ec40368ddc857f05440fb8b9104022eb418f831b05b613342688a9b0b062efc5da849909020afc0508af895370d9c33b867502f614d42ae8e228f3f197c32e8bc88d8f1dec391820103ee08140e58d3b17962edc54d8bed0d8e08140fb81cb04021dec69d8bb70e462a6c5f6879f040a306454d8bed03ee2edc0e58675048a30543dd82b71af537e633b867502f60d942af853486eb150422a83fb06e92a6e10281f7040219dc26984cd098e05ec1b38df917ba2a6c60c86090a6e15642ae8c071826305c22a837507f62fea54dc20503ee08041b38bcb0cee19d418d831f02f618e416e8a9b0a6a157432d8c169c63090c2128b7895372edc15e8321063615fc12c8c15048a028454d4df986ce2edc5e586770642134c33a84cd0636131c18f817b0abe0f54304853518320b742bf82bd04b230541228a9a9a7719dc26984cd098e05ec69d83671c62157c3048df89c6338c45d68e81178538c61b3867709a619d426684c702f638c430485350afe38f432f8be49c7b124432f8c289c6315642ae8e170ace388e3328bbc9c2f1d2c706c665183d34ee69d8e0d1c3e385c5e28bc30a7a32945e34e1f8aca159c5d84e178e9632bc5ef8e138be22f9a706c6770cea))) (q (q (ReplayFast.packedGroup 6 0x2e3423b83fb145e28d430e8a06882336fc33b8675107e14d42c28c87175d07762ae81dc829f053c5ee440f8cea0ee62c282d10c99053e0a787231b7e0ee42c28c87176d0ee633a864b0c9a11ec1688da3176d0e365168a270c3a2812166c15516a508be02a822e8467306c32b8c2e83b7076c6f141dd800219d433981731e5a18b20d5c1d7178100ae1d281ab03ba1e74015823307660eb45ec4233968a0e9c5a0402b83560e940ee879d00562d0c2b98bd683bb0e940ee82cb057d077611981dd000201540948f648467077400084c709a208cc7b3847303ba0e9400085530b3a15d42bb857b035600ac266831b063e134415182dd092a0b345fa8b9317890b361668b45075e2d1a166c3b3076e2fe215fc001046639ec26984c7081d08ce00084d3098e104419083151d2507760ee81ab00562d245f683b7172907760d5802b1b8e2d141dc8be8835700ac000804b03563d9402c81dd057e2fb20eec001035601640258f650056077415f8bdc83bb0eac16641ab846601c42668023005619dc269867502f60e340d58bed0aa6149c29a41ab846601cc0158b9700ea2ec40388b730002134c266831b063e06ac17381dd05760b6c487898901a227d42f48432871b08cc146831b00e201cc03a800106420c7c1c683b503560b9c16d8bb503ba2e6c28982bb0de2243c386825705ee09b44fa41ab80560e9426384d1057e06ac1658db11ce90e361198071099a01cc03a802b0002134c1c6850b0a4f15d4219450b86360c8412b8b79176e090c0ae8b9d176e0c6c18f8e6917950e3611980230cee19d40bd8df90a6a154c5ee82cd8752301a119c3a500023c4a015c3a5005608cc147c0011fbd00ae0158011051e2f74154c01102f6157c2338bb70002361c0eb838c851f00ac1e583cd17b60a3c32b879f08f23002147c4cd06ce05ec263867709a6157c3048c0284ab197c32b8bc308f22f8a119c0110d922d220d4c657169d00365a68b3d06420c6c12c81d9001900ae015836d0d8d00ae0088bfb0776301a008c17b0aa62faa006c24513e90006015800d03f2004400085871bf206a4119875d169108ce1e283bd168906a65a08bdd07962f62000c011000200340fc802b16862fb41e58be8802300040d4801117d106a60bd800d08ce157400881f503f22fec5e386651801025e2c28bc503522fb2008c001001a07d40fc817b012e15742338bc517da00445eb8df90b0a06a632f8bf4802305ec00680970aba119c00081a917de07e45f6801101ee072c33b867304aa0fdc1fe85db04662d7a12ac53d006e3a0c6e041a9801a07e4000817b012e1574233802b0cee134c33a84c70b6206a420783df17ae0fec4608dd70bf106a6008800d000205ec04b855d08ce03dc0fc8bed03ea2f140e58df90ac239aa04bc011001a07e40bd82a903520a3c2c38df908ce14dc0e580f7059a10f404b83fb1c2a09545ee42cd859a1d32147c1a90b620aa40088001001a07d40fc81cb178a0a3c5f64429806e36f20d4c4290552004400681f5039606a42ac8bcd051f0a3c70b41a98852000400681f502f606a4233c6770cea0d9c6674429800200340fc86770cea05ec5f68c1306ce161c23342a98022000400681f503f219dc33a817b0ac237e4154842917da304c1b384678ab214d2214c00d03f207d400080110ac237e40bd82a90cee19d42b184290ab214d41b38bf10be22fda214ce0d17990aa6154838797862f743328be28553142c02dc03707f63704393871101ee10f2008c001001a07d40fc802b0cee19d40bd8b49167e2d0c1b385870a6a15743328b4e800300ac02d842916822d1400681f90056016c5a4853d070e15940e58ca50c161df43bd8b391b1236fc69c80010ab22d2a000c5650cee19cc0088d3900022d2c73e8233055110a6006838b0cee134c33a84cd06ca157c6eb8428870f00340fc802b00b62d241c58b7480b700340fc805b0a4e00340fc805b03ea2f2c1c38df90b0a30643308c06870f00340fc805b00c62f7401b83870396024a1c3c0630d6e36fc1c38e7118310e1e031820308f638a2154c3f70bb5016e006805b1bf2161415486691b3d0aa6006805b1bf216140fa879f17a5016e1dc856500c600340fa81cb00b60aa45e18bd1070e06540c78caf006e1df43c08d891c2a39f404883f701e203ac5ad8ded16dd0aa615483b900c631821c3c6750ce62baa154c05b17c60ee42b280630396377439c87370d821e0404984670e9600cc5ae8bdf17020aa46d7420f8cea161416c865480b700340fa805b0cca2f0a02dc1cb07721594031805a840719d41c3400d8056072c101800d167a309c5d783c51746387c657877d1b1200340158b3d184e2ebc1078479196e2ef25d1cbb506ce19dc26984cd098e05ec32e8bbf0c1215745d14cb7827a2ed2613c00d041e080c6138bb1195713341b2817b0abe131c33b84d30c122efc23c86571779309e015800d167a083c10181cb17412e8e3318bbc97432ecc23c8bbd0a760ee4652828f81ee0a3a5ccc6751e852dd66e38b448d932d141e38b46801b00ac00682030d922a6e5a787bb8cc62d1a364c479041d0036101800d0f760ee403086c88f77003438f877b0de638541018567041e072c33a867315361eec5b1c55f06ca19dc26984cd098e05ec0d7853b17e63034304865d18592a6e23c80611732) (ReplayFast.packedGroup 6 0xff43d687271b121b0c3be80a716e6066c0c18bf1092207bc0a78bc483372ec470f81dc81eb066c0d680f483bb076430541ad86ce0afc33a817b03ba06b4331865d183e30b4034858318e106b61b3867709a61334263817b181230342ac86570c12303a07ac19b06ce010415f80010cee0c8433a831b02f6304c5ee8e7b0ab22d94233853507fa2edc2bf80f5182a0964122893a83370d9c020802b0cee19d40bd819b035a08b45ee8c150afe14d42ae8c17180e0dd439486cf02a2055c0ae8b9d170e2f2c14b8e66845b08b45ed815d0cd22f0a116c22d0b6217e400085e91bd108b602085b106ce00ac33b867502f617e42bf85350aba08b45de8663176908b60ec856707f614e42c7877d0ef61dfc6c4871f0e2210945bb8375087a03bc5be41ad83360d9c33b867502f62d245a6857f0a6a157454d41ab815a00b408b81510209066e2d881758bba17e20b9c5610aea15dc2bd8bf117ea2ec42d085ff02ea1a7a0a7c7771b621232074c2471b59023e0eb80f100c2023a06cc255179101060018be900222fec020800317d200445fd83670cee134c26684c702f6157430484791806197c5e340698cee19cc34540419802198c5fc4003800601a45fd804101b230040f881ef03b22d145e38bb30eee06b206cc1f103de2d146d88bc680d30e2c3e680030be63012001c19b008200ac000834b00d217bc2f980d907f6000c5bf818303562f045a981d502ba2f5206cc17303062ee40eb81d5169605745e640698336000403483fb07fa03646098e7b16c903661a5819b00d20ff411940698696000407480691cf62d940a7822d16a901a61a5819b00820e2c0158001054a304c0018b7903062edc0eb8b4907b63b8a001c54300d203bc21e86db0e921d1c00187871b1236fc3628d3901b2145413185bc854b0d2c07482338716134c266842b045b01041c58001030608b402882a503e208cc59e42a583b20102119c0711cf108b60ec8b58829f0e2c26984cd1ced03a60a7819b01d20d2c015800101ea35a433a8c1316f2150c2b981830e462edc6df8da308f618ec3808c18829f0d2c2f8855906960104000822d1782075c5e0804103b22d24020802b000207640ea8bcb1b6208bc60b8233170e053c60c40e980d203a470d422d8716071626984cd08b1066e1a581730002060c5d7804103ae07545a0815d178505ce1c584d303890106020819b170205cc0b18b5c82e702e40b980010082066c5c0805500560a94112822d198a2f7a152c321062a2f9c152834b13d617c411e42a587160f6a0cdc04103362f7c709834a8337041c02082bf0056000433b86750ce605ec2d8817317ba159429c858f0ef60a9441f8a2d144a16ec4f585f9033610446eb8be507fe2eba0cdc02b0002131c33984d10aba066c23b838d17c511660c1842a886709545f243ff9b7e1c7c64a86451b450a961c583db02e701040b941a18aea1f320b9c38b17ce17cc3e64041857e00ac00086770cea05ec15280410aa6151c020855302e6041c015800102f6068479686750ce618b20d0c1070cee19d426384d108ee3004363845910860ffa020c2a502e6010408382bf0056000426384d10342157423b84330aca142c6b38c008a1736f46c08e6088672fec60b83fb08b228ba0d0c2a50a8605cc020802b0cea19cc0d085650b1e32f43be845308b236246de850a83430a942a1817300820afc1c5802b000219d40bd8bfb07f628944208dc107be1c9c0258789034208942cb8ec318290a960b9802b0cea19cc2198bfd0ab20a945fd8565197a114c22c850b8c5a3002219c1dd02e6041c796838b00560004219858b07b6289c22b8459181910ce0b981071e5a0afc1c5802b000210cc2ed8459144e210c1ed850b000219dc33a817b1cf615641ff8b64886700041fe8a2f08b2307c1a585ef182d0a866eb87cc81fb304c07e800682e7000426384d1086605cc23782a08bb7000460f8e7b16d1151e1fd8a2510820ffe2c88534854300042198173057e0e2c0158673054230042ed854716c20ffc1ef865487ff00040b98c010ce60a945fe83ff146a185c5174547800205cc6008547057e00ac33b83210cea0c6c339817b1cf62ff430985530d8e1b2442685350af615d45d9825917fe091450046c98cee19d42c885350c2e210a363c6730cab289c30b8a2c8c270e2c1af867317f60f7c2b28a27107628b4512858f0c2616cc6aa45db854210cc0ad800102e630045e3866717f115ce01e8b9e854b17d460242a1800210cc0b9838b054a0fec150850b0bde1f32285c5530056000433b867502f6307c28585350af615d45dc85278ef23072285c84308aa3022150c3fd07f600040b982a10a162d6c5b4866516c9142e00081731cf62f347068c12854300040b9838b005619cc11782a10ab2307c1ed838c854b10cc15f8001054a28ba1a5c38b0f990a9600082bf0ce628d42708841005628941c586770cea133418d831f09a205ec1ed8553054a14d42bd857705ba1254508861714620d2c3a74433857e00045c2850b1e5a10cc51780010ce628d423c8dc48a1700041fd83fd171239ec5ab4433857e2e1421986750ce618b45c2838b0056000433b8675062a19cc18f817b171a0abc1c681a3003a012c028853516760f7c5ab80f30aea2e2a219c001062a131c339831f09a215642ae8f471712)) (q (ReplayFast.packedGroup 6 0xefc685406186ce0d9468783ad1a41017627b83490c19016e03782450f3100ee01d836706ca016c62983af18a9016e1dd83a918b900ee1e1803a80b30bec50a404182ee05e4186403d8ffa01ec445403b86ce0d941e483b71a1100de2a286e680633f8c41b402b98d2079461f401d8c523392003c04306f1000e11581e1031500060038bf9000637e4000805900562f1c1518c010cc6196400e402b8cc219a400ecc030aee2fea008c47f174d00365ea86691835001e0018df9000e160c2be87cc800f00440038ddb006e30240068c0b0be23042003c02b000e000c2af8001098e13446d8801c801b00c40068006806317743e6402b8006157c003849d0f9a000c2af83650cea05ec7614011800e00dc00180010abe361c26384d100220f64609802b1b6208bc23985d30d4100ae003800300220f64603800d17da37e42af8365005619dc33a8bcb00620a845db4011800e003401b80031bf2000402c8d8700561e7416580110076174c5f7403b82520c54266831f09a20abc01d8577092a174c07e8bcd0cc2302201dcbcb180e00c45db85850cc23062018c1d501fe1de460c857d1829004600182cb0f3a001c000855f09a236c411785a8801b000c1ea828e800f00dc001855f000200f4006822f0022001c15480031bf21584015800117de2fb45c18e7b0aea15ec0198b5f17e2029c5d8400780220004001855f001a08bc02c82a3007a00dc6fc85611b0e08941b2802b0cee19d40bd800717de2fcc5c18e7b0a7600cc5af80f703e201740d78bb10efe1e046eb86ff1c2a2fc413b8e45011a09045b98b97059e0702003c17b0006157c233800d1956000c6fc800100b200440bd855f03e203dc2668365098e19dc2698609001a0a8c01e80370ac200ac0308007012238543c08b62802300040018059001a0a8c01e8b43169e00443dd8b48801b00f40018df90abe0d94000867709a6133418d84c7063e05ec0188b43167e004423386090afe2d2459e82dd16a20af40064031807a000c6fc80310af6161c04b403181ee00f400080031b0e08946fc803105522fb45e28bb10aea07b403086fb17e100c607b803d006e000c6fc8561005600042c5824d00b639ec01d8b5f178a2ec4018808f0cbe09145fa857d17e100ee2c580f7000637e42b080011b0e08942af8365005619dc26984cd098e05ec304857f007601040318bcf014e2eb2031ce0300c2197c37d8c2880b700040018d87044a37e45f78bb90afe018437d8c1c807b0e2c33b800306ca19d42af82a10056000c6fc803d00b603dc01b85610002018c2ba857d18262edc73d81d70082372a031c0370002018c5dc8bbb1cf637245ac406381ee00dc0018df9000200ac0eb8779183a305473d857700ce30a401886ba80b70e2c0d08b48807b00ac01e805b167a2d340ec877880b7162c1c580031bf2162401b80010056018c0f8805b00d203dc048803100ce39ec29340698d6e370c44940678ef22d9a02dc03700022ee45dd8e7b01e62d6201ec0031bf215f401e81f100b62efc5d0865f1759016e0018df90afa00dc0038063005603dc02d8dac800f162c001855f000200cc0208e7b000e2e2432f822f1799016e015837a8083000c2af800100622e94117803a807b000c6fc857d000201645a8865f167e0a8c0d440378b6200da01dcb6516d6197c5ad4037800637e401b80110afe17e201bc0031bf20684001855f06ca19d40bd8ec30bf100761178472800705ec00e803708ce14dc0018011007a0104015803b00b62f7201dc003007a0104015803b08521cb436081f1081500ee0bd801d006e119c2ae8011070e007401b80011cae0b44219403780060074008803d008200ac01b853900762ebc033806116e21bbc2128be080770104001802b007a00740088037085236243be8e6d174500de5ee8bb7006e150c1fd80f701d23702001c01d002200f4020802b00062f7c60980370a7a00ec5dc805d83be159c07b81c68077000c0bd86750cee00741b38069183a15fc29a855d183e00f45ef8037008200ac000818300762dec07b805d01221ae46c4813d181101a6001801d002205d2001c087003a00441b3803d00820afc01580010cea05ec73d855900d231c4233857f00060ff45b28b6716b214f4742400382f600742ac8011000603645ee40a7848a023a043c03d010e007400883e5057e00ac0008a25007700740088367007a0afc33a817b03e2075c6098bb700d2161c638401d807a021c02082bf000600ac0008bd7003a2fb41ef803b17de39ec5af83fd03e2289201dc00317ae00745f6853d008200f404383df06ba0afc015800109a6133433983fb08522cac45e8a250e4607cc0ef8bc5176211e422c8bf317e216842b18610803b00f40018bd7006e010401580a717de150c1fd8dc10e4e1e2400e82250b2e03d45f8401d80062f5c02080a717de0fec01e80370056150c6e087230e3e154c1ae80010cee19d40bd803b03f6007429a85770af605cc5fa8bb117e6076c1518bc4807b000c01e80110f9a03d62f98bf6814f000c00885f517ed00f600180f5168601040018bd717da00f45f783fb00960afc0158001063e13440bd80a716be053c5d881d90f7221045b980710355053e3e680010389029e29e878b1b1a066c5f8818316e500f60018bd700820afc01580011cf601a45af8225007a) (ReplayFast.packedGroup 6 0x30bc5c782b300b61bb2006c00b001a05745a9400d89262e9c0058c1100022eac01a81eb00be0f3404986b70e3e103c5cc8bc1056e3df2005c00b17aa00341718c310cc23042006c00d1821002e0398b530016306c0e4817d03ba2fdc233800117562f5401a8665185e156c5f383c50aaa30940418147174e017c01b400b839205f40ee8bf708ce2f540008bab00e62d4c0f380350a9e15446178be700161bac395813d1821077600181c902fa01cc5ea8001175619dc1908675062a0c7c0ee8c1b0af614d42a785510a9a233c6178b6d184a08e414a822b14a107761c581c90cea133418d831f09a207743af82de83bb072416c85a683930adc5ea8001175601cc5a981e706360c7c5e082dd05b6124c5fb8c950de638544848c1080e72f540008bab0642133418d831f09a207840ee807100ea01dc0398b7f04ae2f045fb8ba705b6090c15d81c91862127c2428a9e83bb077460881ef17a907760ee8bc102fa079423381e903fe15346ea8e0483d307745e081e91822306c1e38c0483d305f40f28467182200340008bab17aa078418a8673063e07fc2a788cf145a30bc30c8a0483cb19d426684d103ca1d7c24a41e598222fdc0f281e917aa083c0f7c661186107a65fb8c1117aa00045d58315099a0c7c2688ba7092e11fc0ab8b8f05560a4c56c41e5800605f433b8675076a0ea460d8be70af6154429a41dd982200045d58bd502a22e9c0ee8bf703b628220eec31b063e069c16d8b99174e069c608800117562f540f084cd09a230c424c84810eca082c36941db875e30120e4c0010cea27d478081c8838300045d581c103c22f520e0c0011756078c0ad8b52836305b4238847300a6156c204838483530e7436b40f3863a0c4c155403d92163e54348402985023c2a011c30306b1000e01180030c7203ca001c03d0052000a0cdc325188905d617d8600804700a4011800380062052011c023007b066c2cf40238a5614c43258029038200f4011836706d205d431d88c70962348c47486730fea10ec28387670ec2356c2848e6f1dba076c09980cb035221847b68783108a0bd40d8402980460d9c21680cb00523ce4014802306d23c8c0e08345007a07740f284a7188d00a601183691e4600a40e0884504ea1fd20f2c03d09b20d941b589fb1039077631d882083b709cc0e0419b8196066a0eccea5038f1d9c6ab81c589ea18ec61141c190220d941b581c113f622aa0e0c351007a13640118367095a392c6da8c47019604cc31c863b0dae22ca0d8c34500461d9c3b98d570d6609e41ac827304da09d4192885510d621fc63d8834835f18e46b541ad890a30c20d5cf05049214ba0d4c4ff10ed03ce27f80f2834312b4715419b80460d9c216406789ea019a030c06104f1062e30b842e830713742174179908e07440f58ce881c707cc0f48c4080771e6c0f081e5039a336a014c36706ca166c4f14023807a0d941b589fb004600ec2ee840310661a1c1a88810804713d401d85dd06ce008c1b4802902f21fb426d85e90fae0d3c34b87c10e2a038c21584ff18661fd20bcc03b087217a4438826d114900ee1b483650076059a0bbc0cb0a9100ee2e985b1007605dc3e086e102f220b44008edd0bd221ea0bcc1770f821b843de8d5f09ba1a0419788050fa63b742f4885082ef13d42ee8cd50d2e0d3c2f4880682eb18f444a405b88aa016a0b9c00106420c5411c40f386ce0dac24a40978e7e1db2048c75706b1021e2e78c90807b22e401e808701220d14079403b89d600ea043c03d02e622e4477809706d20d940ba84d709c623542e9808682eb0bc430c83290f620a6c3db83071da105ce43387fd04e622e20a7c1231f4d03fe6b28e4081d30d1407440fd867605b207ac335055d03ce27f88e501d30c947bb8f7a814f09f417587a2812f22e4413836b06ca27ec46f809711de1ff401e81090216029a06cc5710361029e192809109e20d0c3e2835b05e2390438b8d5b02e2033c0668013056a3dd204bc3291d2a1edc3598e4105e200f2048c67309de35b2047c345188d023631c849a810f031c20b40698ed2357c610406788721412031c639130d01866d5850080b7115c649403b86d20d946a64003800612c4001803b0952239201dc36706d60234010400380760d9c1b280630396000c03381ff00d2337c68680670be617d4030805b1a2d01a600183a700d234cc1b2806706ce021a034c0030076018c1b2806703fe0e9c6718207011e081403481cb1ab21b9438f851302a2326a047ccef074e33d202dc5a10ad6016a046c1510075000e1b383651a1600ec031800319c207fc0468d2480070d9c01d800302ba33ca001c08f00c600ec1738367197e069c1b28d0b0396082c001809104e634b474385f302a21b946948c990e3e15b4399409182a2055c64c8c8b0576255c149870b05ed000e1b383651a16152c0218d2d0be617d46948d27048a08ac37e8002811f0d9c031803b040a34942b3820119e6072c295853102a2055c64c8c8b199a11ec32f864b1a55018e1d285230a560d9c031808f0b3a3492047c36700c60d94685808d877a3482043c5f51a1901a61b383650ee20022031c36500c6019e0338d0f075634c2033c3b1074e3452031c3a50a56148c2ce40619a6a0e9c68c403b80760d9c1b2806118ae317c1d38c6280c30d9c1b280610766))))) (q (q (q (ReplayFast.packedGroup 6 0x5f412b41778b6205dc1a283590e32357c414881709c612ea0bbc5b105ce08bc0f087bd1abe05dc414422f89ea208a0f0c2e7184618e411782ed101505de0c0817b0cfa12ec30784e3055a091201dc17b04ea0acc3ff83290f8e05f40bd817704ae0c3c17381d503c217b401d85f519590a5600d82a10f9d095e14a8e4082ef05f40bf825904ae17740bb42bb9d5639ba13ec27d0f450ace19c8e9c855307c419c85d10bd90a960688e908547056423841f183e20a86417827504e2216214dc2f105da21f2059c2f9016508ce0c0817b04650a5638b8d5b1aae009a131c6b30d51095626e80ff86520bc407f87b0844f36146194219826e0862013ce6f1a9e335200dc22705fe07c412a82270fb2149400d8533004e0bf40ac87dd0c5e18cc00587c7067613bc053816d0fe23a2c064425584c607c411382e702fa05ec17e82ff02ba083414a82550ede0cec27785f50d210a5e25681ca84ab09541ac87190fb21fe43ff8d5f1a5d0a561a1833f10150a3e26e850284c707c43f14255864a0c9c42941f1844e0bfc0f84249800e3a2a0f8c22704920b9c0f8885910ae214c431833f064a0d64126c41b0e2d07c6139822704920564292801b0a66009c440888f116a203405388af049a07c43178633067613bc6488e891c7205b20f8c30b0ede37ec0f888a6849b09244478227101a220405388af02b2149400d8533004e37ac126830f0d3613bc0b680c91d1618cc383424d84ee0952124c2fd044f06047bf8fe302a2028411382491bce213a124c1510b1605f412687dd0f9e1f9c19f82ed064e1fe42588cd9192e0b0c124424d84e6216c42b82ed10c612c421d8cf4844f3f8c296817b02ae14cc0c08859049a223c131880d02c209dc18782ab0c9a220427e822684ef05f40bf8e5e84c71f8c12ac26710d909363f18fe302a205f40c082e11bce203431c8d7510d903f627780fc84930d643a8866e844f18f419582eb0e26089c6594247896238aa122c619110508ce15581291e6908be0be81810f4d08b631482c8816706cc67c407d80fa02cc61d80f118e908ae31e895e845313fc1ca86368433128c6cb42139aba05ba107c28105f60aba103c5d91d99081627086ac8407087c2e2420189de045c0b641fd894a10ec28341fb895e0dbc26f846083e7212421681330bba28ca0f8c4ad1a8906760ce818483df13cc0e541eb89ee02ba096c33b09de04b46e641e989de1764063872483cb176476541dd89ea13643578c2083b70e5401041d3842e02fc06f8cc8839b027c04d802c8397136428141c9863e19cc18a8001055618d20e0c05312160e242ad86908007000c10941ad800628620c6c0031de5056e00185c282ab000c754413d80063c0a093c0031c6904760018efa81f3000c76140dd80061aaa06bc0031bed025600186528127000c2d24083800631c2040c003107101de0018eb480e7000c717406f80061702036c0031c5901ae001812680b7000c06e404d80060862021c0031b6d00de0018db2806b000c29a402d800600b2017c04d00ee0f541d1849d1d160e12008c4dd023900363598f8a801719d4263867309a218bc318855b08e1001e6f58001175600345fb80111836001c0e08b8f005e2f9c2a58c110752035c3918dbf00162f040378da31c9211ec01a8c308017002c0068bf70022306c0038c1103822e3c0008bab005e2f9c2a583a901ae1c8c6df804316a6115c26884c708e230f401b8777174e06b4596404380022eac0e886511782103c618402f800600345fb80111836001c0e5800b0aa23694618856f03822e3c0008bab0cee19d426684d11822125423e8043005e230c39a8535056a15ec5e081d100de2d4c0aa8ba70586381a003c007008700345fb81db182100d633a85770c95001e003847b006a2f041018392806b004460d8007006a30ac2ba847b0cea192c1c94035801a1de45fb40078022306c0068bf7001600d40038c2b0ad600bc39c86f5006e03e45e04037899a134401b402f9b460e445e0806d187a2e9a003c003006a004460d800d17ee002c0008bab0cee19d4266867309a215d4017883d145a384429a8c2f0a6e15445f380070e62368c5e08037987a103c24f4007808636246cd80070c3a0632017c001005e2eaa01ac011183600345fb800b00022eac514802f83fa081c5e08b531b4600d439c86c11b5a03dc60240119822004432e8c308023002c0008bab0022074c0f58bc10eee2d4a008c00d17ee30441da800b081e2f04017864f056e0b4c00887ae805f00345fb8c11076a159423d8da300022eac39b878104510036608800d1862133418d831f09a2016c5f38037174e1264240808317820b941618af907820f0c60d802f16a500de02d8be7001600dc1e182cc806f000c040800d1862197460d87650af219dc33a806b006e14d2035c54f0cb230ba02dc00d00b615e40358c3080b70034618805b00d7197460d405b80060034618800b0cee19d426684d10aa2378429a83a3093200dc732820700b500de31e81471121003600586750b06124c5d3800d1836103c171864b178211ec035803700e60bf47324073856e3044005800117562f9c2a5809502b22e3a01bc00b081e2f040008bab039a304401b805b96a60f2460240378016003460d8c110b0600045d58315098e0c7c26882071cca38440ad8be708de) (q (ReplayFast.packedGroup 6 0x206c3f783a906ca0eb613981e910b90eae40f87f311b60ea426d88d1029e09cc42f4305876e0c1441583a909b605dc46b4305876e13d4339822d076a0c1426d83ad09ea0c1426d844507560c947208fa50e2d0ede40d83b707510ed633983b50752136c1db822d05e20eaa1dbc7ef06ca3e9c139885c876b206c11682f110110c2627a835d06c613640e58309011d07061af81c0874f0e7c36b41c191c607041c683a385e222da1d0c22d074e22da1c6c88900f61fea102c3a30ff609cc7e988648383209427e88b7038223b41ba8329071a1c5c63388d31ab6177473780cb1e35070645b81c1104a081438b84fd1aae308c31e889705bb18e47a242059c823e141938889053a21920e0c825116e237410281c111d9081627e816106c60d841ba82050e31070645b87fb00f62224192882506a20d7416e8cef03820d6407e8c790e2e055c6ad8c4d01ca39ba16ec7fb00f6222445b882509fa05841ae836306c205640a980fd0172070464482dd0b6236bc65d82991a361a1404388d306ca0e8216ec8b700f6222419288dd104a13f40b0836306c2390438b85c90e0618e41b284cb1ca5070603d8889064a0cec27784fd12160704164840907060b74633406f9d160fac33a80071db201bc1be8e088767242c16440a98152127a1d8c4ef1ac108b6277822c875f0cfc01d43ad9d1620621d5c8871d1622121d4c36306c2058427b8e0e874f0bc444443a389ba138c46943a18e061d04202436586ca237426f88d286cb136426d88cc86bf0d7c1b2880e86130c143b4865b1fc90c161b183610a060c243b383050e05089e26e82270f610c261b1836100760c247074393867613bc0e080fd00ae088c1c4855705910e462408e24871b05841b1836109c634fc1ba43878e2e3e120b5c4f90e0a05ac1c34381870238da1afc34506c60d7c27c863b1e961c121c3c36306be18ec245437b82c20d8c1b084bf0dc605ba1bcce631e450dd61948e4086d7356c37087170f8239043308c2286d305841b183610e061ab43d587bd0d26196471241f3872a07ca1b3c63f069204dc244436589f605841b1835f0c76121c3aa8315061f0c3c0b58c4286b7117c25b8460869701ec4b5433d80f62612190cf5b0c523bc2188c21706220a1c11c8d7300a200b2165c3530366096412b831d05ce178a15dcd5b1aae0aea096c3eb06760af409684e70ce6135416580770406112401a80dd07de3ccc1d0802c81eb0a0407a431b89c6019a18ac36106c61ab211fc353047d0c3e25b84b50c76121a0f8c37d09ca048c4fd81f11aee1124223806f0182006c640430789ba147c13c42d7868a0ca469184dd06b21984333846d130d098626d8066839b0c5c130401b80360732001c01b000506b600d81ac831b006c0c641558036055209ec01b0279047600d811c81f3006c07c40dd80360372041c01b0105020600d808080ef006c03b4073803601ca037c01b00dd01b600d806c80d7006c03541df80361d0a021c01b008500de00d8036806b006c01a402d803600b2018c2d70d19006e01881df0036216413887e283e33b6426785ca8063006c1378030803707c40ef801a83e3077c0f887ca83bf089401841d19a26337465a81d118a105e60bc8847195a077c66942d39aae356c27e82d302dd0bde21d8cc285c711b462142dd8bba3c8a16cc1331e750b4e3d98e2485a306d4070825a859f03ec032869c859b0a1c68142cb888e1a22164c33b083d0b0e2c6808b095e31a215fc2f10075092626d8233122a08cc26c891702fa19cc11982490c5224340748e8b12310a8619282a0824f0d4c09341c98cea072210cc3490431092e2cc824a803b0cd400e42bd89d61752156c54f1be90aa62e38ed285430ba438d429b86663d7a093cf55024d06b607c81ac852b0c5c23a424b85fe1e82124c17d06761c1a122c44503b508ce0be84db096a08cc122824914621114744830b0246156c31480fd1436281c029834305e20c941c282130266076a124c2450496092213bc43b0962066a125c17d0ce63a2a124c2450466287c0a7827313dd091626c8a1d09b205f42d7827303d227b211ac4ff1e7908ce31d822f01de167a117c5ad03c336ac621418182021c5a0bfc16501f905f626e891d09b228dc35e812314463e9c13989f282ef36841244091842e3e6a01dc0910a0500c614a81e100760a540188177061e0cf42d885d10ba605f443c886f0652138c34087b70d660d6417382f1046621a20bec26d0ffe1fac19484e30d021edc359835905ce0bc411987d882f719cc7cb41778b6217442e9817710de09b43f5417782fe06040bb8337064505de003834502ee21e43ea832909c609d434088310f6e166c3598e3f1efd05de13682690ffe1f2c19484e30b361a047bf87b705ce3b42018c03b052a05f42e8823510da16c445d80c71142138c3f1817704d61eac41b803105ce0bf417f888f04962202018c8370a4a14cc0bd80311efe08cc05085f5110218bc44e84371a8505f614a817f02f608dc19b829480770a5401d817d03c30cdc2f6417d8fc60aa445d817d0b62174c45084e3066e05dc3d58d5b1aae009c4064177830205ec340867b065a183c775888080770a5401d817b066e05dc19483250566212c44682ff046505de0bf817b066e08dc06385ed056605dc13b835303c20b9c119829a83c3) (ReplayFast.packedGroup 6 0x1be43c9409586ca05cc04a8275031228e44ef85e918f62c1427e8204831305cc04a83650122085c13a831b09ea0d1426e85e918f61a6c1fd83df0312141421c80ef075a167a0c4c4dd066e1d9c3b48d5b1abe05c47ea84bb01960ff42d8825b1d5a3ae40c485f687bf0cdc10b81210b9a0bfc0c781991ade000c155431b868a0ca44c78a3106361d9c3b98cb90d660d4c1ac8ea7142502561b2809102e62c8404a8b1486cb05cc1bc840302e60f7c1368275157a26bc4fe84dd09ee3f4c55a84390a0a1da43b98d5f0d663f541ba860f05ce3b9c1b243df82e62c8455489cd03d61b746ad8d5f0ece2c844e684f702e613741ef8fb30a09100e523826d14dd0ffe63d898e87fb186430b8ae087f708144e2419d95a629bc0ce8a1e812b10e404a8a6f07de09fe27b89cc812b10e426e89cd09ee14143b387691aae357c3d88ad3066e09fc04a43df9d2e053c1ef43ef89ba14146c28c8487bf2b4c6108b1a877b18f453143b7865e0a3a1d9c63d17210eb631e8afe875713dc35a81ea8747177c739838c874319d469e42cf820a00b2031c063059d004e0318012871b018c28d438380c638621bdc0630d45025604a8af2801f018c197835109ba141434387670ed2355c6af8e25085e1a042ff85690a8216d4007437984e63ee21b4c1010ecd0d963d88a9286bf18f44e243159aae28f2188c08306210bbe35787b082e705cc481428f891e361414b41a18e2e1d9c3d58359051e199c7ea41738342253c0b9893f05761c5c7c28968840f00b40268cc8834305cc49f81a1125a09944b441a182e624fc15d876709fa068414e8981052e25ea0d0c98302e624fc15d87ab0e2e0d447e9897509c625a4194826906b212ec349891905ce3c420b9c2ef02e6253c0d0892d065625a41378919040e25741748257034e0c2631e82a0840f06cc0d1c2f104ad06860b9894f067617441598981059235cc028855d034625a47c28f570e2e106c4ae4173834224b427e896904de0c9c48c82f902e625720d0c673042e1e0c103895d053a26044bd840703410bbe4c182ef125a0c244a7832f09fa25a4137891905e2081412b81b312b90c2627e896904de2464102895d05f30a0417c85e285df260c184894f065a0cdc10b84fd012225d4271896905de257478c82e918421a04633825712f616c42ee8ead0472062434d85f685df085c1a883531eae32e448c871705de0d62184c33709fa25a4102809512b90816194817384fe354c3544095842e0d4c3c18a891dbe05cc0df808281270cdc0c78eb9042e06646b7812105fe0ac4155831705060a142aa8a89012602520e0ce250c721b747ae813319aa0e0c737417f8c720de20bbc60f19c905ae2228fa4825b196433f4107872a0fac787406380c62094031817709fa041c47688b7040a0da2083c063020e05dc648812d119212a425788e311ba3a24091817e825b018c1d288b700c604b41c6806302ee237425188e3020e1dbc6488555051a3e14319871708963e92096c06309fa041c0bb85170a32114c39087fb111203a41d183250381041e031810711da19cc096816b11c63a2c184416b825a018c4128351020e23b40b58137112e22dc00e80e911110c26031812d08a6209427e810711da05dc28b851908f611141168889024637f41d08e89116e03f431287fb00a60e1419283a5038309b4633875b096504b6031817711ba12bc46484a311c620941a884fd0ff622dc03d88891f0a1c5c6ab8304820f19e434d40978172041c07e406382ee025c18481770382025c031812d062a13641b283ad11510c560bb809709ea0eac1af834502c20dec18a81330f7a1b747128cd51cde18e41c1c5dd01960de62658ebc860b0e5434b86950bba18e41bc40638fca025c0bb8063060a1fbc25583950fd1018e04b8177060a0d1427a87ef0f9213640b0837b062a04cc3de80630935080619d80fd0402047c01640578676015c1c183b301f90e1e0a2836106c7053407e40818ce613bc1f584d5089a112c19d8395073a0e7c040838306c203f46c181210aaa18ca1b0c0c1018a00b21aec54f0a9a0b22096c4ad11c1025e0e08177025a025c25888cb1b4220aa04bc177038204b4116867309ea13a4258812301fa02e41ae8161012e3a2c6d088be812f13d41b1836109b6025c38187e5070e1f6a1aec8130f923b1404b8818825b0edc09180fd017212c425388c50fe6207c27b809711a2172c7d384c910be099c0968874812f0d741b084db0872100404b8504876f129c47343b589ee13741d4c34319510c2625384ad11b507060bb84a70382207c458816106121fca182c7f309421fba0e0c17703820c141d483ab895a22a21d4c30902c20d7e256881a86130ca41a284f509ba0d8c28b85110a320d8438186ad0ece1eac3de826d06361a0434b82730bbe1e142cb4305895a1fba0e0c4f509ba0d8c1b0830b0c1e07043e487e502c21bdc34941c18616183c22281c1101e13fc18241c189ea13741b183610d261eac0e082730e06053c0b08802860b13d426e836306c205841a886ad0f7a1b7475741c189ea13741b183610f561ed4381871502c21f2418d881882ef0d7c0e0830509ba13d428187730d660b5c0bb405780ae0d5c3e882c8860b0c140e0835f02ef22c440783a909b61364451817711510c160e0835f06120eac182812311c2))) (q (q (ReplayFast.packedGroup 6 0x355c4c386390232085c15a8117033335bc12f819907bd0ad60a3817485533a5c13587671aae261c31c82a58232048407e80bf018607740168277873e126a135c2611f623a9212fc2ff031e02646a841178ece355c13a899081cb1eac3da8d5b0e2a0ed2045c44b1bfd001e19b800709ae022c22280e51d11022e003808b1fa6136c26c8adb16623e1413687171566355c20489f6800f0cdc00384451d1213a4072c14f02463ab4185855b02da0e14063c0bf009b07740ed400789fe097c07284ed018e3e9c1f5811f02ae053408b83bd04d60e7c1ca839d005a013400380b709aa109422582a919961e32072c25f011609dc15a82a5095a0394782860f01a20eb4167cd23152d0a9654882a515b503961a284f5095a0a5c782808f0a5e36d43b4876d0196034431c85dd02661cf435f873b151e1b5c21c838b072a039454642a588720a9213bc25f0116085c15a8277068a13d41678329040a06841478cb906a62b1a167cadf15ca019c25687671c5632e41a98aca856b0d1427a832505e23e1401d82130e3a12b425881330e2a0ef41308395164d09de0e983370566100c028816303ba03f406181d30bd21744159840505921ba4225860705a20b3a12fcfd304bd09ae19b821703a603740168229073e001c24d8021010a0b542258f4084bf022c135825f056909ae12f89bb095a0ecc71584091369097e1a284f5064a0bc47c2803b0e3a12b438a8306840f0c947c541dd828a09aa045c41101163a240a78ead0616156c082cda10709022e04584dd09b223f40f48b1e811710441a8808b018e3e9c08f814d022e04147258c470a5e032c31c85dd0996097c103410596160e541de408b88220d4427a841b0a06392c623852f1b6a1db406580d10c721774099873b0dae0e2c1ca808b15a22b3c1bc8a8b159a10e47ab836f140616341e7408b89ea104420d85030ed2357c1a88e4b01a2311c0458aa70c7a1ec45788409163d022e20883510836311c72580d109ea140c3b48db5026618e429785dd01961b5c1ca839f07161db439d86bf0e7a0774045827703a608040b180c3020909de5518aa5155e186c072c36f07a2116c072840e81170d9413b8b1916223d5c21c836f07a2022c511441b866e2c2c1ca83ff077a130c2268145029a105e0b6813b817e04ea208c33708223a24274814f02460c2c1b689c902da002c21c84db00ce02e43b4873d08020f9c0894411936e13d44e5832f09b20a5c30d81dd1c561da44e889c10d7e051c20489a9175218e420581e91391102e26c840a881f12f4200440b89fe126c24c8395087e3e744e34409866e085c1a983a1080b174415982c90aba18ca201c5d11ae50416016844d020a0c5c6c943ff89fe0fec75883950ece276c11843fd850e05ea1fdc4ff0042367424a43df817e00b21dec49b0c72167c065884884ef2cc45568a8b154e09dc55243b39a4627644df843903350eb62e882c886f32b442118ac286cb2cc41afce2b15ed08de10b8236865f12b44e5431b89b2136c4ea430784c2275215ac26d134d09de6108d8500cd09ae0a0802c8127024c326425d92fe2534183895a834709e431e82eb08d106761ca83e0816b02d40a28eee83130cdc785410f8c1e1c1a079c4ad1c95031607986cd056100a60148b2102e600344ef80c504e62a12062c4ef067601ec57385d10d223e141368717157a355c1598d731c4a0144374863d1eae2c12015c3eb1b760472014c173001a00ac01480c5021e173c27585eb04e609d43c989ef0b36164c0c68a5704ee29da087c173018a09aa076c4ad1501031600681e9005300ac014817304d6031426d827314f903162f4827304ea29f44d089ef0872098474887670196355c6cc83bd130d00a6015800d02e600a400685d1059205cc2f485eb018a09d40768439087617e4518859b165103b62f4800d067217446b980bf05920acc2ae8051042e13d428287671ab6355c4c380ed1d2232e4284802701960c5c1a98133021e1ba416881b7005a06b408b86050209043e2f483df19d503b61ff835e818b0ce42e88d730566014426d80c513ae0a7402186e915ba06dc19281a280530ce41368189156a09843b387731aae1acc4c38f8507662a4c17d8028818b136426d8b2e805700340b9825d0b9e0cec0f4826b139a0d4438384ef0e4a17a42f58de5018a156c0ce843b161a0df458d8fdd09b238ac6da8c471c962bcc0998639019603b46cc8175085a287c087849d1cca00aa0cec2b51eb6010c387819c856b0d4458d8fdd09b238ac6da8c471c962bcc0998639019636640ba819c84bb00340b98b1504ba29bc13087671ab6355c4e682671cde33547128aa90196177431e8af31b3209c450f425d8676174416482610ece356c6ab827915e627347378f5d1dba335471280cb02662aa42ee863902ea3db410b8ec08277030c016409581ba0972049c57707c1004e09d82b50025003604a8173164609cc543826d157e09d451d800d160e3d5c4f0400d812a2c8c59b817304ea28ec1368abf04e62a1c04889e11666024c1308ae90ee60c9400642cb8c7a2bca135c379080506260c48a1f04da27f20c4c27504d62aa204ac17306ca02542f48189065209cc13a89a1150a27bc27b82cb040a298a0c4c241164222b453789cd09ea13741978271001e0d4450f843b01de2c340b8859b0dba) (ReplayFast.packedGroup 6 0x93612686a8876b10e41f743b38bce11aa1d8c5e90bf90eae6ab8d5b1eba009c0998ea0874f0d4c6ec439d83661f7c05241d78002075a129c25304f10e1e21a8439124d040e26d810283eb0e5416c406b8ce63e841f984e703ea0e741cf804300d50b666ab8d5b09fe1d847ae8e25099e0b621c0c4e707010c86193832914fd0a2e2f0828a85270cd419041b1899e06c20c4c2ff031107be25081ee828305041c3403f852600fa19cc3390805084e003802881670d4c05941cf8686084a0d8c4c5036100fe0e7803e87330ce42e8869087130c9c01d437989ba0ca401d41c18f7a07020b7c35102dd0a2e2f2828a82df0e5427f8d5b1aae05c40b780cb02663c543d485dd0d32127a191c33500da1a32035c06b076105560aa828b808617c4164428995ee321452e410387de32142dd84b90205018627a806084430fd411041a5827a03f202ac1a500aa014407e4049808e012211bc4ff022614fa0f6c41300d9075e10b828883ab075466e81d718a107560f681d483eb19dc7a9413b9d3e085c0fa81b5046e3ae409d828b0105063e0c7849a8623038c63740c782a6126c0638020851306f41448322843706fc10d4289851206fc18841138ce6139c08942e1873215dc24d42df82a23aea166cc8301d6312a10dc64905c1063e225864c806b0c7410d82df0c8e00d2062c18f018905260a482cc83ab0754624436589ba136c55c4363879a0f0462a435b9e4a0372183c1290d050b96256803a85ab077c26542bb8962258a158c43907550aa66ad8d571cde23ac66a42a589ce0fc41f9804300d611ca12ec3431869064619b802d0276047c0b64115828a050409d8362816b0e5405a4085895a2a9a031cdfb15ae185c5684007810a001c756844509de19cc1d6811307e20fcc021839d03ba0082003c0851fa60e4c00383ad00c625bc08a8fc912de0e541fd844b0c660d741ed4175895a25ca08ac4ef0c4204841838015028a04541cd809b02be097c032c2fb0c99018e0038fd3080e018c0428ea50ee61acc0ba825d00ca10240c884071d4a1dcc35987671f0a0aec47b425d8c7a023a0bac063000e3f4c203808f0c720a9404240659f0a2512031c00700c623ec03284b11b42258a032c0071fa6018c47d835112ca136c7158c4705ba2552031c00711f60d440ba894712ce3f4c4b284db0fc213d404283ad0c1e12b471582971c9636d42978c4712aa1da43b680cb00ca04cc2ee863908121afc39d89370dae034c1c5839512c610d41b7835b079e0f4408580630b1a11920bac00711f60d444b38fd312ca136c04283ad0c42189c2568e4b1b6a311c29780cb026618e42ee81a9035904461a287671e2e1dca046c96712da30844a340859fa6021416a808c81270ac4744408d810a024c34d80071fa63f9c4b784f50a061d9c3b487731ab6355c6af86b304d6389466a8f5d0c72177409982a902220bec0ba828105c206246f486d6810b024c19b808d09d23ab474481230616156c0b680bf03ba02146f98f8f022a340c09d40859d5a0cdc274812302da02fc0ee830b02320c1c311801b0736045404283b902bd023600382e506f209741ca808d06c90de61ca82e5000e0d9431c81150e5e0c1a1b2cfc91c0204cc1de42e5800e3f4c27a869b1fce140c3b387691ab6355c6af826b1c4a3d7431c8133022a0b9418381118c620442183c3370242046420b42e58986118a154ce2b12aa0b5c4b040939fa6024c1548e891d5a0c2c2ad839507090aa606580071fa63f9c15483950127032c0038fd31fce024c15482d59d123ab4158c77506150aa64b784f50a061d9c3b48d5b1abe39bc135c90111f63a54483409381960cdc049826b1d1213a40918ead061605b46f980bf03ba126a135c00704d63f242cf8639093609760a384ad04b909ae318869b022337446a240939fa60cdc04980bf0186058c08c81dd0036126c0af82fb02220c2c1c7857707c50446061825f0c9a1484088425f8a3a15dc1c483e0812704bc090816d0986130424b8495028e05440a98d7d123e0ac414286a1012507ce1a8808f11f5066614082e483233e14499411789ba13644bf40c7889635ea033c43b13f1005e10b80168093012407e40258186064411d4017866e0092003c00702423a5c19b801709ae05b405f80c303ba031c03388fc818f048422281db189d019e0038e97002e136c26c806704da2aca033c0071d2e005c08c81991939005e00381211d2e005c22284e91d5a04bc0638c4e802f001c00b806706a213d474b841b0a06392c6da8c470a5e1d9c06580d1026618e42ee8d5b1aae045c13c86d715320a0417d82d3031237a208bc119033209aa033ce971392019c3b486bf0ece355c4e58121066e0cbc13c89c1028e0a0417d820f1e8e183c0e4878313522ea431c840a802f045c00381211d2e0cdc154825f04623a941ff89db098607cc1ca816d002e0ef405f81dc84bf048419b876704be356c6ab816d1cde335406585dd0f29097e05f8119018600b40ee825f0ecd0aa608b80070232048474b8337055208c475283ff13b6130c0f9816d01860372154c11903321d9c6ad8d570a1239bc7128cd50266032c31c85dd04d705d436b8e57004d097e6ad8d571cde389466a80cb0c7217741d34117822e001a0ccc2170331045e74b826b0ee61acc154811705ae09b44d941178ece)) (q (ReplayFast.packedGroup 6 0x1e40af8133017a0054116801f08160e4c2d780fd0ede324414d86270c4201cc18b831d00ee096472b857b18b60f84507898d1226017200ac015017b19cc19982810286055420c820080f304840af869b029601e40a2824f0bd213fc0ea8e57017a05a2071c57b01c60c4462840e381c61a9c65a40e383ce038c669424f829613d40e480790d3617a427f824f063a0a5418b85e904b2365405ec57b0da202f42fb424f853630da0e4c90f1222081448e40798242057c0a58015866600547a78317050601e20a5c28106a60ccc09086d91ea23d1c7a781c90c5a247c78483a71f0e19c4127869b0bf501fe140814302aa04f203cc01502963d3c03c807f1cb903d607a896c8513392c782834905110f062568b12877709c413a8397895a29b21c6c52f188e392c6638db48157058428187671ab61da41a8852f188e39bc7ae80410b4215a43208483071a383c05583e8835f25845338271142d06660df819882b704cc0d740df81be03840ad435b89fe0fac1ad420387a231b20c6c3350b9e1c1c27586270c4201dc10185f90b2606320d2ce590421056e0d2815b0535063e0c78496864304dc1cb42cf9dfa2c0a147c9cb09b2068213bc11d1c56299a118c4db046210e427a8fc90a0503e6256897e80cb12c453a404f80520b3c027808f00ca0a3c090821304ee111418584e9025e18ac31180f9189d09de26d82b104ee09947db428f859e013c0478065051d0b7e25684b1164d0a3e109828f045a09b47f3812d12f10a3e27b82df064209b44bc828f12e50b7e090839301fa3c1c0dc83bb05be09b420343bb84da25ba16fc1c3125106e61ca82df07b9013e032804f03720b3a1b2c16b0ecd06e6094844509d204bc6d08c4e809f019404782cf11fa013c1b282b1042613dc07ac925076e259a027c8fd009e2c7c25681c312d9013e08c8007009e12b44b3826714d9013e09080fd09de0ccc1a681c31c56255414082fb01ea0a6c027862103710d9647e8b13095a070c4b2406580ca00a213bc34d035504762568a8280cb04641f584ff066613b4784812102da03041b08e8f03ba0e7c2f28637092e09dc03c844b00c901c61f584ff0ce60cd420585cf09d63dc47298707003e3c940298621023a01c4056802c86630a5c58f4307895a267a167c007132509de08c833309da3c24090816d01820d840ee827684a7137426c89dc8443014c0d4c0c901623e82047c0851516021449981a9147e084c25382cf010a023a0ddc4db078d06a60428273151503e627f80f90169043e0f08c32810b043c26e812d021e06a425384b1010a104c5518307154a04bc49b8213017210e41e041a9821e06ec27b867909ba140c3b48d5f0ece355c6ad822104a6183c21781a91485094e199830b19ca3f5c0064221824219e41988aa71f4e084c49b83f9154906ee26e812d135106a66218212821f043c0d481bb094e12c42568abf1562368455d41bb87fe08b404284ad045a001c0dd41a99366129c25689af045a26b2087c10f035208845568abf06860f1c1b28411029e0eea110c22104a6136426d84b700520d9c20288f11d2e06ea202c405003a2a72129c22106861022110caa903f21d9c61981ef09b62a9c2028aa483f3355c62141a9935226cc4d78345078e136c26c89ab080a26b2087c417021e2ab400383ba821f06a41a1822d066a046409084ef01fa001c08781f905020bec107804f083218840dc84d9037724f41398a44837313dc281852f0ece177416981b9037600b40398221031907e652082731269043e7158253021e23c20d4c22d09ee2a9c26c829706a238ac623852f1c9636d43b38a990c72177409982fb05a60bec6dc828101960cd409080fd0db2001c7058621053606a40f681f900e617da20bc9a911ea001c7e04413894e2aa2208c4dd09b22aea207c329051d0cc64d484f70661102e19a868e86632a9c5568fad051d0316390812906620bfc06242cb8c760b2a204c029078f129c1e3428985122bba1fcc43907f1068625381a0880b0cd4202425385da094a015c4eb00561c1a047c93304e628fc10984a70c76023c26d81e9151d1016314870683b3129c0ec440389ba04b21ffc4a700510f1e31d8c468777250c1398a4a80330d8c1ff4015803200540a5436387760d8c1e143bb87760f1c1e48c5887ff143463142a382b23e4415143fb95c634121d5c5d70c4a0b2216dc319063a0bf416d428789ce187c1cc41ad835a03e4387402380ee008a08dc28702361d621cec4ff05510b1e1a88d5b1aae39bc7ae80cb0266366479782c6856b18e415a431585e20fea163c3530739015619d84ef194201520c0c18106b10abe18a83aa84f709ec16341ed866a0c5c18c82af0d0a07b21fec2c70606073a1fdc2f514150fd630c832d05c50fc631e836f19e1096e1f38400804713f41a1863d05da167c61180cb0f7e1f0c12d87090d66069c01182c481ab3b8406a43ef85ea35c21a3c3471f0903567ae8e6f1c4a03ec06a863d00250f8e2288ec08787344469883c318c90f7e10b835307f90f6e26e84ba824f17a409343d183c633420aac21d074d02960d9833b014a096c1d9821f02a90f3e3078fd486270c7418982ae8783040c52142d7990a25820d0c63b175104b6194834509ea348c16b81a10e32355c6af812d130d0ef64ac827314bd0ee6193832514a5) (ReplayFast.packedGroup 6 0x1462538078804f0014314812900060bfc0988df11e620c4c18b82850506065c03b8094802b1d9c6ab8273057223e2007c3b5139100160078015000a0484199800305fe02cc028800f000a005400180890666048417f80b3067e3f3401382531d49009e3b48d5f04e609aa00ac00f000600540c6831a802b005401481d90009007e17f8333050222640aa8143025600b200ac003000a003c00a801f031a009c028c99704e623e2013ce2b060e3ec401387570461009e19386a8803f000c00a8005001e13644cf89c3064e0932002c00f00060cbc4e582ff09b2007c4e68c330ece1d4c0028064803f136400a8064801f003c0148003003e137426c80271e120634253807916062264093402789b61364253807905f22bf200fc00f0052007c27b83ff038e140a00fc003001e00a427b8fdd0a061d9c6ad86df1fba0be406c400f804e003c001801f09b200541938273049a256a00fc00305fe009c007801f00ba09cc4b7859b049602840288ee480b7166c05083e4803f000c013800f068613dc2818f051b6a032c00f87691abe09cc0018015064e17a478d804705ae0ef200fc13305fe048400f4051832a3e02007c02709ee000c02880f5002a1074007869b07622c2a007c69b09ee090428187670ed2357c2f484ff0bfa0d7c64282a909ee019c44f800e80a3000c03680c705fe048402d816906a2014202dc2ff0232048402d8b0b013e166c050839307c9016e1a482ff024201466da8e4b0266032c00fc3b300be17a4168801f03da012402d4027804e000c0288071000603040144071804e000c038805181be13dc028850305f21da413b8d5f065204447de4071804e0e5c06e40278006009c01480c100e2136426d818d14f501c61a183c6804f009c26c84db00e229ea02fc4ef192216fc19140278242014405e83431b6a04cc27b85030ece000c17f833302be355c6ad82ff00be009c18b81f703fe0692060cefd05f2297202ec11902420ccc78484ed02da03041b081dd00b902ce140891f0165027e07e814106c2017604c815e80a3048404f805d00060bfc050815f072e04cc0a385090842014206fc4dd09b22a0a06ec41d06a2049415a8c46817b000c53682f909b2049204fc4a701d901fe0878a6e80db0cd417d867300fe083c31082811e8e0d4c0a3821b01ad019671589c080bf355c6ad8cb9004e087410f81b7036a01b409e8312802b0d4c00a405982220b9c0808a66808f098c3b9403386a20c1200dc1f5161500560d98058800b0a04059815b1bcd000e00280030ce60cd400a812101fa057420c8317063a160402480de802b0a0417d8046800700140018033002a00147ee8b0b0232027c00d839509fe03741f9842a80bb12b40324051895a2982025c0f509ee23ea019c0050066000e0948002806700540028051083a0d7c01984f709ba140c3b48d5f0ece355c6ad800500a2005402e842f0c1e017c08c815d00a204841998f591af20c4c18b804b01ba160202fc0290dbe036202ec7a514b90146090833305020bec7ac404780fe3d62019c01513a213d44e583b7133100560028121000600cc00a8fb704de0b02019c03302420014001c15d1dfe18ac097829b008e000a019c8d909ee09d413989f3081e27b200ac8d902420ccc00280150492057417a869b19fd005600a8f0505ce032c7ac8317063a0a042c0401589ee140c3b986b302960dd449c4005802a0ccc0028033045a017402f80bd16160bec00f805080bf01740028033045a017c07d822d04ea017a06dc5dd02fd017e25689ed04e6245a02ec01505f6001401988d9045a017402f8e2b018f01c447e405f95e2255426c83511c96007c0be405d802a0bec002803311b208b4173834500ba017c13a826f084624aa02fc4f70492140c157876680bb017427b82490712279a019c015000a054c17d82e70052193c06384a711b200cc02f832101b32bc426c82cb01b5031e00f872080f30d2409b8367096e36d202fc05d068613cc09b8db5039e136419382751255017613a826f124500ce0198a0d04322872019c4f304920d0c6da803b026e0172002c01502b2054c019812f09d20014253800d088a09140378c4e800b0a3400a803308a61a6c03c815902a60bec1208c6d191e327c02f80050d961c7c46c80c71d12361c10140c78c9e00346a38137090a34b472b80d919cd00ce00a869b00f20ccc17d82e701c600cc028810d1615014627f815902a6076c1ca84c30896031c24d818f02da3d0408382e104be01440bc410d877603ee1378fb681130cbc7e5830680670054173828d05f6038c23d869b02b2054c6088c6d191e327c07d8033021a1b2c0448e4709fe38ac26b8b311e120d6c79e417d81d631b2071c00d094e038c46c84dd09b20b3a0b4c4ad15e1052e27b83431f5e00ea09cc137039d038e27988d90a061d9c3b48d5b1abe1b7c0718af115ee062c52e40e386860de40d74079802a05640a982fb05ce1a6c03c80e3025e129c0068e8900a6091408ec06f0125038e27a81c9017a09cc0be812d023901e627a81c902fa0a346368c8f193e140c02f80fb00661d9c3b9810d1ab61acc3658079011204e4723834901d6392a05ec4ad143901e603c8a0d0dbe262a03cc8d91c821b7c02ec32713cd00560908079002a03f414d8285003e1dbc648829f00e6038c0e840158242)))) (q (q (q (ReplayFast.packedGroup 6 0x266c07e83810351017e001805f1329018600180e91329009e03684f700c2009c001808d064e09741a187171ab605c406585090266355c1788c6701b6261a046c27309b613dc04687170e3a356c38a85090a0a0a5c0998435129a09144a4408d86860c9c13286a904de023c4a2890d13a606cc4a484b1071901b605e8061004e000c055833b0ce63e1438b871d1aae1c5427f823109ea048c1858e891b4e0d1418281b080c3009c008800300da023427b806106163a246f980af04e609544a540af864e2b7c1788f8d039d01e61a184f700f101b601380110ce601840918e89044203f2030c0af0686009c008800300da018426c8407186a1c5c16c839505be2c9c21d819a80c3000c036806104e605d2057c0110119029606480b1046d023613988fe803713cc00d406d84e6252a030c34309ee0c9c15f402784e600440018029004e0784015804781d2252a015c4db1865009e00888ff09b6076200dc4a7057d0046015802900361d9c013801109ea0a5c0378a6c8057006c3b38027002224940f781fd14da07c4534401b804e00444cc8351124a13d46ad8d57015e05c452180cb046a03ca008c06d00de01b4001802709ea0044023802b00c21074281801b00c60cc43d5818280db000c0138011008e00ac01481fd011a07c458884dd00d902360018027008e00ac014841d186501864e884dd0a0a140c21d89c703e20cba015c01109ea0fdc3b387691ab6355c0308161015e39bc7ae8e2519aa032c06685dd0ad201c4015806f01e500ae20e86ad090600aa038c5a30bbe1a943cb40618ed2357c4db8d2f13a1011e001802700220184023808d00de01c2046c33b0e0e00a40f78c330c7616b4253830f0b3e10ec1c580cb01a202340f882bd0c3e2a8c03b842c811b36a45534047808e0182038c33b0e0e173c27683eb01ba1d8c1bf816680c3000c013801109ea018414b89cb03e20bdc4e34061804e0cec38385cf09da000c02c80291bca156c06e40598ece355c13c89c10ed61ac400189b70c1e129c31d8ee10cda19ac4d482e705e6162c4c581b31ac5004627a88fb00b225b426e80110f561ed46af8d5b1aae1c542818071038200a2008c96d09ba251c19583f7011a10bc0f8860f12c60c2c008802880b323ec0438059052e259c0f882bb0a0601bc14580290c760c3c2cf838b1f31016647d804786a21d9c6ad8d571cde335438280cb0bba00ae78d8028804f011c0158059004e07c4060800305ee2942013c02b008e000c3b387730d660294037802680b3011c0018921018200ae03080470006016405984f701c600ac06f80d906d6140a015c04700b202cc1a184f7067603b438b8d5b1aae05c4065802b09fe03ce621802881db13dc12e8003052e2952071c3251a3a295206ec3eb046d036627b80df075102ce4cf84d9060e3a9202cc061008e1d9c3b98d5b0d6602cc0f580d901be04b402c40d99ab613dc1a181710196011c19d802b09fe009e01483431aae000c61a802680b31dcc35987670006296c52580591c8102ce3b986b3000602967c2899480c3011c479892b09ee0d0c0308fb70395018600180611241011e2018273008e01bc02380b309ee00a40f08265094e09bc281824901023bf41a184f7000605c406580e912a62514052808e818f07e401440818dc21f04621404781660c9c00180d9008e03741ce8716808f0d0c27b87670ee6011c6ad86b302e2390406582e705b208a427f808112de258408b80c681bb13dc19380031c820b9c13780dd0006072c07c896f058201540508d9081bb3e144a640d9805207e43b381ef01d22532063c34303563a941b4894280d301a40f740bd84e6100c48340b3800609cc47b80b3017a2404060c06f01d200a205ec2f1064e136401dc4f5007502ce7e484a700de00a2055c27311ed00ee1a2803a813f048c744840d01f90256566824715850226568835101e5021609f811a80f30bc41724011894a0042038c3911eb901961a180618ee61acc61a405f864a13d41a282be80a3323414c8d36809f11141528112804f0714527401d8c360bac7c9401580c22bb2008c0110b7202aa001c00313260a34001804f094e00740018085002a1374013826504ce25b2013c93104da29ca00ac01d051a000c042834d002a013c27981c30a0636d43b481371abe0ccc013826512da25540bb842e804f248c4928931079e339200ec015051a000c0278085004e0994028801d04ce2552013c015051a0074001804f08f602140388051003a09b44914015802a000c4c940158006021400a84d9004e0994133896680bb034479c4027802a13640018085125609b45364015851a000c0278085001f0d341e34005825a2692001c0050252000c00f8065001e0174014802700be005426e8273120d005625384f3002a140a032c00f00ba00a427980270006017c0028129134a1374194801f094e3efc1d78996801f017c00281290006003c013800d13a2007c25384dd00c9003e002806f000a017c4cc822d11f6274427a800e80e329740288a6e80bf009c00281290006007c02e802900be30cc26e84db0b5a129c03c8b0112c207c421d8afa80db30cc014405d800a04bc0948003003e13a417f84451d120c2c02e80531bda313c1d9838f1bfd017e01387671aae017c621800c80bf0d94002401f86660bfc00f80011c15) (ReplayFast.packedGroup 6 0x1dc01d404183a617a401dc21706a60e846bf81bf03ae020c11c402b83a613bc10b833706a60f7c1d0817b032201dc0de80e103990036015803b00a200340308fe7094e18ec0f983c6801b1a6c02884f30006129c08b85030ece3044006403b8056001c001805100960cdc1a88efd00b20d4c01d84e9006a021405f8191037a2a2201dc117078d00ae01d8673000e000c02881e5001a1d9c020829d0056252a020c4a7080e3a92006c0071ab6355c0068783188623da01dc03b051a001c001833b09de17441cc82870756085c0d68ec080770144146806703de1d9c6ad8d57000e17a419d84ef0006003400ec5d10732085c63d8ec0801b071403240078006001c006808f042603a44d4400f936e01a44e5400d869e003400380030426003c001801d00c200ec109834f053a01040dd89b88083068426d80e9139100760018fd3003a000a01dc26d13a100761a7821306360f1a006c007069e0034001400f89ba0f1a006c21311f603a41e388f709b63a5c47f4007800e003c0288003000e00340a7801d010207aa00ec34d1fce0f1a006c007001a003e047800300c2084c00780e9154a10e4117400f81d224da006c00d03d61b843e080031dc2084a006c00700060184109829d001a136c0238964801b000c0078212800f011402f8063000e0034035801d011e2cc41a8803b156621cc5538abb087203941ed8fd50d0e268c2db85b30c2a15a41d1403b811e0d4427b81610082110425080691c1e392c6da8c470a5e2ab42d181350c86190401d406b800e0174006405f808a001c0068117021d011602f804480cf25340748966808b001c0148351008a017447883c6808b0d4420383c680830d4427b816109b212842208c471c9614bc7078643019a01c201dc0cd019e09843b484db06a20584192803b0082039c07585ab0f1e0dec1c1821506e6061c1868291008901967e288fa80c73f4c0014061829e000a02fc1e90005001e003800280b73ea40a7841c80b3089c4b040518426000a025c227120d00d62748b348067077468f802c80630c741f1401f8242007a010c08f152900761128002802b13fc05a401389fe02a2008c3370275002e18c8034801319d401840058c72362a001c003002200140048a6b1332293c26d84f70026249421c85050ed21cf46af8d2f14e6002c09180fd0172136c0104013800a00244cc84f7002229ac26d8003149e29b41cb861b0016249421c82b1194e290c3b3876b0d6204941a8838d03660b644f4839505e63f3c534400b800a00244cc801114d6136c03f40098006004c0918009002a13dc00e84db006602ec21c85050ed21cf4253800b005100ce00280130012005415d84a71b4200a200ec0150012004c0028011094e12c40148da11611005600480130246001400889c911f602ec21c84a70962040c01489c713a20e0433981a901f9002600981230006005426d801d017610e428387690e7a0024005c30b1d12002c1b6840107ce3e82004c015003a002421c80610a0d0086744836d04b6044a004c015003a10e405d81030026048c0028011000626dc4e880fd001200a41858e890c1e189402983850346236405089c105fa3952004c0050026005400e8003136e02ec21c810313a20154283812300b20144004401d802a136c009800511f613dc28187671aae310c0b58028802b004c09180050022000c4e4805f01fa0054014830b1d1218940298104802b25941a8863b078e167c18780cb01a20e2c6d48aa48027001400888fd00263f74585832f09ee0f042568967087200542824013800a004447e80030066004c025863100c602ec21c81030a0e274458f87690562357c7908aad04e20dbc5118b110142274c63580eb0511004e0198003000a004447e801d072611ec27a80130a061d9c0fa805b11b100560b787668027140c3b487671ab6019400989cb056209c45538a1d1c560b1c5784013887202ec35f806700d6186c0108f2106e20dbc44d8015056e3d7473780cd019e004a035c2b1012a023c044827106a214bc0658a030bba3662033c9b7138e186c1b78f2080cb1afc4a3896712c6186c21a802786de07ec04b8f208043186c221810908b90076002801111fa008428187671aae00a40198003004e310c01085030ed61ac401489b7139600744e0861b051e26a431d89d30cda0bcc4c5402791fa008428187690d7e1d9c6ab8029188626dc4e38027139500ce0028011000627244b28b1300be13dc14b87671aae019401984f716260a5c3b38d5b11fa070c552800300aa2b3c03383511c561a1c7378aef0bba032c6cc81851435019627b8b13052e0186063876680bf3ea44e48acf163213dc17740278c363e7a010c4f304fd006e0ac80fc800b00440018027000a006c01080608037001427b802709b6017c00d802900d60194282850308720e1c7db8923028e0912035c32500d9006e19284db0686006a02fc4db000a0d0c27b80270006248421c82b10a0a023c3b38d5704ea279413c8a4d05fa06cc1694021800a13dc013801100060ee4529805f05e2073c09980e900521114035802080db136c1a184f705d2081c0e787170e3a04cc6ad871502e214140658ebb070d0186529825514fd017e00183b914a629ec26c8078800b009c008899d09b600140138011133a136c33980610052017c18384b10246)) (q (ReplayFast.packedGroup 6 0x17cc1ae800500aa00340148e891c4218cc010844b0c0608240d3800f047e005c00a8141008200f200ac5f50029009600385f5059200340148591004a0f4c01681450282013c1c9402d82be126c091850f03bd00960068f270051001e0018005001a00a4012804902a2055c07e80071f12009c0a4809906c237b400180271f123dac0074007805a009402484ef0ce60034014805100ae1114003809280a300b40128049000a015400680291d12003c02880a311b2011403a8047808e095a028c003001e082c0d381b3002e010456a8b1d139e2c3c57a861b001712bc1a884fd00150106001827314b20c24532403d80062b5458e8b0f162e00f430d84af06de0e3c68d403d8006010458740178006005a016c02502ae03f40a88049067613bc002800d0052026c02883d5093600b40568848805b0324016837d089e00f2028c02502ae0284013809b01fa00340148005009a23640228345008e390438b8181055d01366f781b8804b000c00280550676003401480250246111401a8e8902be014c099814703ba3e240588feb09e20844025c8d9008a011c0e74025800a01540128211004d009619d84ef001a00a4012839300ae05040af81630b9e1c1c77c84150a1e0b52012c04b000a0154108802500320d8c67e83c519dd012e006819d0051011e0018fa2808b000c5388ef712d501060018b1d15ea0fc458b403b800633ec6838c5101ee08aa018cb0f14f209cc4b8402780060c5456a82f3144100960018b0f14f209bc51540218bea0d741648e210b3900560018f891bd613bc164838f0026005400bc95112d6257c11582a0801f000c524800e802b0b3407780f71871003e001800e8023000c4a882f112d5003e4b5892f04ca2502002c003001e1a6c0028217001a00a40e98091008217a47c4801515c618c46828301002e0b4401983170022096200ac4451d5a0134049400f800a07940068029022a085c19b81d3075a174415985e91d8200942ae82d1003a18cc3038032801718f466040059fa6003c002800b0096000c0078005001600540108ab700622b0200ac00f000a09b4005c00315562b545928b17139e0cb430c84e30e8a3b72002c1e900060014007800b008a09b40018021068e2a82005c0031556273c63e8af4800b00340148115000a3ab400e40058006003c00282fd13fd001600183ad1c42003c00a800d0052045400580050089002e2e8800d0052045419b80270aba002c11e40278ba208ea002c163018602fc0a4802d073e009c001827504ba008450580d1000a167a013c2d90e2d0056001800f001a00a45558b17139e03441d6860f1dba167c36e86e10c721afc3e08f4519aa2c742ee84df002a2c3c2578437004d003e001800d005225444a0896b120a0d04178800f130a03fc6b884e312fa01bc4bb400f800624140f4800f12ed00761228092801f000c4b5895105e225041a083250fee003401483ad06b2183c38b87191ab6355c0fa816b0d7e39bc4b8897d01a607ec08580d4801b000c00e807b0006007401d800f008e00344b5890500a20d0c140801f05f63d4448d83ef12f9011e001803b003a0ccc0068217008e01a400740518006019c4b5403b803a0484146800d0cf219cc07e805b00760144140801f05f60a6a028c003003a19e40328673007624bc193805080770074032828d001a1e0c02c80628063138c07f401d803a00c40018ac9137a04dc27d863f15aa3e241fe40318006007456a8003003a25440188ece805700ac497401d81d20072018c04100190076001801d065a19e400686190d3618ec0188b17139e0b8c71284e10f7e2c7435881f1161e12a4335858b0f2100c600184e307ea273a00ec031003a03a402e401d81d2000c00e800d12d6273c31d80030bd229c4001859f0196366477b401d800613e423d801d1f1200ec02f832500d70d146a4405f80062bd413e89ce8063000c0748b24803b0cdc0068353042e0e84277817b075a1744159801d0062064c03b405d80062bd405389ce801f000c19e400d80060034007802100f62502007c00d00ba0164007405d801a000c02d805d05020194132892f04d2062448d405d8006254402e89bc801f000c007805f00d3018403d806780060ca4028c90512be13ec1768138801f000c02d805100ca018c0074065800601ea031c003024224144c2895f12fa031407e82ed0c7e09ec149406180060d2a02fc00315aa0146001805080b7000c4b5807b15a9016602c800300f6241410c895e80b3000c56482191379014613689508097000c022c26d136100ee0018e8c801b03a4006402b84de246a007c265125d003600189cf12d60174555400787d638ca001c00d000e000c0158091001e0d14028803b1fb20f1a01dc0030076011426d831b053a26e2022c00f068a0f1c028403b801e03a4028400f8006014401d804500c23a5c00789d0808f048417d8e0b00020e9a022c051008a27242138dab04c100ee001800703ca001c001804b09de0cdc1598399067227242ae80bf087200ec023404b89b62722023c05109e614143b38d57084d00ae003800301220144001804709b6136426e8efd00562bf45808aef053a03a4562402b801a00ac0238003000e3d5c13a82328057001c001804700b623f41d5802a808f043c02840458006001c020c337008100ee10b83530742) (ReplayFast.packedGroup 5 0x31cc6a283cd00150046004800702a60034014801b19220044744809f00a60072008c0090ede32442aa8007067613bc0a9800d0052388428780128013002434d400b800600c2004c007001a00a4277801b00120c2c744862500a6002c06e80928017001c00680290012054c1224009800e054c006802900120d742fa80250591002600180070036057400280090592242c00883e500610026003800500aa0574173860f0012005417e800b041a069c02080168017000c58e89cf161e002c57a4015802a006400189f08033000c0154015800625ac58e8b0f05862882004c50f1c42001c0ae800d005200240ef819c802300641b1801107860efc68a401187960d52004c007001a00a40a98eb6800f00140068029000e00440a8815700120054013809d01420474001863115c6324c6a28ca30cd2352c01c81ff19ae00fc6764015801200440a88007001a00a45ea801506163a242ad8df30c5e126c294802e802b000c01640118006001c0068029002a3e24008814702be058c091863115c6002463f80f118e500560018007001a00a400480150012001c0068029004218c4156812302be051c01d4021806618c47448df319fe0084680403380060052016c63107f5008632e8d06802b0c2c1fd40098d36001e001800d0052001c3b78c910aaa00247c48027028e021c00a815f009202840498024802b000c0038c91001216fc00680291f12051c3b78555067613bc00a40098012055c07e8049000e1dbc6488555000a13bc0068029010e0292004c0070ede32440068029001200840a3814d01fa05947448f6f0075008664885bf0ede155419d84ef001a00a40af801582463884009c037099608da004c007192216fc19d84ef001a00a4004859100e600dc0454009801a00a4004814d01fa04cc002805509de19cc1088013088a0e040ee80b109aa13c40254013801a00a40038009029a03f40a2808707261e440264009800e32442df80870ede15540028055067613bc006802902be047c0b181230446388431983e1006e181c1cd84cb00660844007821d001202dc12888d9008e0112003c003001a00a4003835d002a3e240088027028e166c2f985f50b260b240098025008601240ff802d0125004e0068029028e001402a833b09de19cc0af81630246082403e863318ee112c0094015800e0d74339800d005217d42f982c9002a01240a880211962009474480930862126c2bb838f03be0ddc016c2db07d90096319844b0c061b52010c59107ae0f6424d8e89071e191c3194015800e17d4164835d067600340148025002a015c1ab803502be014c0a08384802b009400385f50592))) (q (q (ReplayFast.packedGroup 3 0x240c4801f001d0096030800480430d4c32481988007000c115401d80063e2200dc00313fd0066001895e802f000c4a04015800625aa009c00312f9004600189048017000c49740098006246a003c003130900160018005001a00a4003815902a6057400480130022005400b830b15c631cc6a2800b0792350200bc00d0052001c0a98013002218c41568e26802b000c1d285950b36067c18082b7002a0c2c5718c93194631cc66b81e3054d005631882ad1d120f4c24d401380060024003815d000a004400a80170c622b8c00940178022001c0a9800d005213a422282a30da90056003815d001a3e0c01440139a96) (ReplayFast.packedGroup 2 0x4a001c0110006001c00c82050029004627e8010801b00340b940038032000c0078015067e001400884fd1c4a167c03587bf06060c9c38482c50016090c1d680170c4e1884011401b80ca0012004c01b002a005c134800880030c7c00082aa801f0094007801d05da019400c400f800a0094140806505ea)) (q (ReplayFast.packedGroup 1 0x1b640a380011e8e003c003862100120d4c01080d6801300140018281002a005c132800b03120022007c003001a004400a8345001e0ca46b8806b05ba) (ReplayFast.packedGroup 0 0x6c002833300060a0400682fb0242))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26682 : (runProg 6 (evenMask 217) (s26682,get4 s26682 0) p26682).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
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
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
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
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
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
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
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
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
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
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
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
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h24 h60 h63 h64 h76 h78 h80 h103 h104 h108 h120 h127
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u14 := (R u78 Z671 78)
  have u16 := (R u80 Z777 80)
  have u79 := (R u80 (R u78 (R u76 Z804 76) 78) 80)
  have u72 := (R u80 (R u78 (R u76 Z814 76) 78) 80)
  have u96 := (R u80 (R u78 (R u76 Z815 76) 78) 80)
  have u112 := (R u80 (R u78 (R u76 Z816 76) 78) 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u124 := (R u60 Z3052 60)
  have u61 := (R u63 (R u45 (R u29 Z3121 29) 45) 63)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s26682 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4044 u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1029,Z5338,Z1029,Z1029⟩,⟨Z1946,(R Z6620 u104 104),Z1946,Z1946⟩,(R Z2916 u61 61)⟩,⟨⟨(R u65 Z129 65),(R Z4426 u96 96),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1281 93),Z5488,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2199,(R Z7087 u104 104),Z2199,Z2199⟩,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R u65 Z434 65),(R (R Z4777 u72 72) u79 79),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1461 u96 96) u124 124),Z5678,(R (R Z1461 u96 96) u124 124),(R (R Z1461 u96 96) u124 124)⟩,⟨(R Z2456 u64 64),(R Z7722 u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3550⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4889 u72 72) u112 112),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1753,Z6196,Z1753,Z1753⟩,(R u113 Z2614 113),Z3799⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4232 u79 79),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u93 Z1088 93),(R (R Z5368 u96 96) u112 112),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u103 Z2020 103),Z6681,(R u103 Z2020 103),(R u103 Z2020 103)⟩,Z2979⟩,⟨⟨(R u76 Z187 76),(R Z4518 u96 96),(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1347,(R Z5527 u112 112),Z1347,Z1347⟩,⟨Z2243,Z7390,Z2243,Z2243⟩,Z3319⟩,⟨⟨(R u78 (R u76 Z497 76) 78),(R Z4800 u72 72),(R u78 (R u76 Z497 76) 78),(R u78 (R u76 Z497 76) 78)⟩,⟨(R u93 Z1497 93),(R (R Z5738 u96 96) u112 112),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2508 113),(R (R Z7769 u104 104) u108 108),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3620⟩,⟨⟨Z932,(R Z5216 u79 79),Z932,Z932⟩,⟨(R u103 Z1810 103),Z6280,(R u103 Z1810 103),(R u103 Z1810 103)⟩,(R u49 Z2682 49),Z3860⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4280,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1148,Z5419,Z1148,Z1148⟩,⟨(R u45 Z2084 45),(R Z6805 u64 64),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u63 Z3011 63)⟩,⟨⟨(R u78 Z282 78),Z4556,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1376,(R Z5579 u112 112),Z1376,Z1376⟩,⟨(R u109 Z2313 109),(R (R Z7539 u104 104) u108 108),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3359⟩,⟨⟨(R u76 Z542 76),(R (R Z4821 u72 72) u112 112),(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u29 Z1555 29),Z5992,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2527 49),(R (R Z7816 u64 64) u104 104),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3671⟩,⟨⟨Z983,(R (R Z5247 u79 79) u96 96),Z983,Z983⟩,⟨Z1832,(R Z6448 u64 64),Z1832,Z1832⟩,(R u120 Z2763 120),Z3885⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4348,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1200,Z5447,Z1200,Z1200⟩,⟨Z2162,(R Z6855 u64 64),Z2162,Z2162⟩,(R u60 Z3062 60)⟩,⟨⟨(R u103 Z345 103),Z4667,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1410,Z5632,Z1410,Z1410⟩,⟨(R u45 Z2335 45),(R Z7598 u108 108),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3465⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4847 u72 72),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6072 u104 104),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,Z2575,Z3739⟩,⟨⟨(R u24 Z1000 24),(R Z5301 u79 79),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R Z1868 u108 108),Z6556,(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R u120 (R u103 Z2816 103) 120),(R (R Z4005 u72 72) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4203 u79 79),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z1036 u88 88),Z5345,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1957,(R Z6636 u108 108),Z1957,Z1957⟩,(R u113 Z2933 113)⟩,⟨⟨Z147,(R Z4451 u112 112),Z147,Z147⟩,⟨(R u93 Z1293 93),(R Z5501 u112 112),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2212,(R Z7250 u108 108),Z2212,Z2212⟩,Z3197⟩,⟨⟨Z469,(R Z4784 u72 72),Z469,Z469⟩,⟨(R u29 Z1475 29),(R Z5708 u96 96),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z7733 u104 104),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3575⟩,⟨⟨Z904,(R Z5196 u79 79),Z904,Z904⟩,⟨Z1763,Z6216,Z1763,Z1763⟩,Z2626,Z3813⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4246 u79 79),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u24 Z1107 24),Z5376,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R (R u103 Z2024 103) u104 104),Z6696,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,Z2991⟩,⟨⟨(R u1 Z206 1),(R Z4527 u96 96),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1353,(R Z5536 u96 96),Z1353,Z1353⟩,⟨(R u60 Z2250 60),(R Z7494 u108 108),(R u60 Z2250 60),(R u60 Z2250 60)⟩,Z3326⟩,⟨⟨(R u76 Z501 76),(R Z4804 u72 72),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u29 Z1504 29),Z5755,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2512 113),(R Z7778 u108 108),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3637⟩,⟨⟨Z957,(R (R Z5224 u79 79) u96 96),Z957,Z957⟩,⟨Z1820,(R Z6372 u104 104),Z1820,Z1820⟩,(R u113 Z2719 113),Z3868⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4296 u112 112),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 Z1158 24),(R Z5426 u112 112),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u109 Z2116 109),(R Z6817 u64 64),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3045⟩,⟨⟨(R Z296 u72 72),(R Z4571 u112 112),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1388,(R Z5593 u112 112),Z1388,Z1388⟩,⟨(R u109 Z2318 109),(R Z7543 u104 104),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3385⟩,⟨⟨Z554,(R Z4828 u72 72),Z554,Z554⟩,⟨(R u29 Z1565 29),Z6008,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2531 49),Z7835,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3690⟩,⟨⟨Z988,(R (R Z5259 u79 79) u96 96),Z988,Z988⟩,⟨Z1836,(R Z6508 u108 108),Z1836,Z1836⟩,(R u120 Z2771 120),(R (R Z3983 u72 72) u79 79)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4370,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u24 Z1206 24),(R Z5454 u96 96),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨Z2180,(R Z6863 u108 108),Z2180,Z2180⟩,(R u60 Z3072 60)⟩,⟨⟨Z357,Z4688,Z357,Z357⟩,⟨Z1414,Z5641,Z1414,Z1414⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z7622 u64 64),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,Z3493⟩,⟨⟨(R u78 Z714 78),(R (R Z4853 u72 72) u96 96),(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6092,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u49 Z2586 49),Z3759⟩,⟨⟨Z1004,(R Z5316 u96 96),Z1004,Z1004⟩,⟨(R Z1894 u39 39),(R Z6572 u104 104),(R Z1894 u39 39),(R Z1894 u39 39)⟩,(R u120 (R u103 Z2823 103) 120),(R Z4011 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4212 u79 79) u96 96),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1041 u88 88),Z5354,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R Z1972 u104 104),(R (R Z6652 u64 64) u108 108),(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R u60 Z2947 60)⟩,⟨⟨Z164,Z4474,Z164,Z164⟩,⟨Z1310,Z5514,Z1310,Z1310⟩,⟨Z2232,Z7285,Z2232,Z2232⟩,Z3209⟩,⟨⟨(R (R Z482 u12 12) u14 14),(R (R Z4788 u72 72) u96 96),(R (R Z482 u12 12) u14 14),(R (R Z482 u12 12) u14 14)⟩,⟨(R u93 Z1485 93),(R Z5715 u96 96),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2493 49),(R Z7742 u104 104),(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3591⟩,⟨⟨Z921,(R (R Z5203 u79 79) u112 112),Z921,Z921⟩,⟨Z1789,Z6244,Z1789,Z1789⟩,(R u120 Z2660 120),Z3821⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4258,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1127,Z5384,Z1127,Z1127⟩,⟨(R (R u103 Z2028 103) u104 104),(R Z6712 u64 64),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,(R Z2995 u124 124)⟩,⟨⟨(R u65 Z227 65),(R Z4531 u96 96),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1357,Z5549,Z1357,Z1357⟩,⟨(R u60 Z2259 60),Z7516,(R u60 Z2259 60),(R u60 Z2259 60)⟩,Z3333⟩,⟨⟨Z505,(R Z4811 u72 72),Z505,Z505⟩,⟨(R u93 Z1531 93),Z5800,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2518 113),(R (R Z7797 u104 104) u108 108),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3644⟩,⟨⟨Z962,(R (R Z5230 u79 79) u112 112),Z962,Z962⟩,⟨Z1824,Z6416,Z1824,Z1824⟩,Z2734,Z3876⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4316,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1191,Z5433,Z1191,Z1191⟩,⟨Z2133,(R Z6838 u64 64),Z2133,Z2133⟩,(R Z3049 u124 124)⟩,⟨⟨Z308,Z4599,Z308,Z308⟩,⟨Z1395,(R Z5601 u96 96),Z1395,Z1395⟩,⟨(R u109 Z2323 109),(R (R Z7551 u64 64) u108 108),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3418⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R (R Z4833 u72 72) u112 112),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u63 (R u29 Z1569 29) 63),Z6024,(R u63 (R u29 Z1569 29) 63),(R u63 (R u29 Z1569 29) 63)⟩,⟨(R u113 Z2551 113),(R Z7848 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3708⟩,⟨⟨Z992,(R (R Z5266 u79 79) u96 96),Z992,Z992⟩,⟨Z1840,Z6524,Z1840,Z1840⟩,(R u120 Z2775 120),(R Z3991 u72 72)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4388,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 Z1213 24),(R (R Z5459 u96 96) u112 112),(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨(R Z2184 u108 108),Z6876,(R Z2184 u108 108),(R Z2184 u108 108)⟩,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨(R u24 Z365 24),(R (R Z4768 u72 72) u79 79),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u60 Z1426 60),(R Z5656 u96 96),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2382,Z7695,Z2382,Z2382⟩,Z3503⟩,⟨⟨(R Z748 u16 16),(R (R Z4863 u72 72) u112 112),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1730,Z6132,Z1730,Z1730⟩,(R u49 Z2590 49),Z3763⟩,⟨⟨(R u24 Z1008 24),(R Z5322 u112 112),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6588,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,(R u120 Z2868 120),(R Z4026 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4219 u79 79),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u93 Z1076 93),(R Z5363 u96 96),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1976 u104 104),Z6668,(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R u60 Z2959 60)⟩,⟨⟨(R u76 Z175 76),(R Z4496 u112 112),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1327,(R Z5521 u96 96),Z1327,Z1327⟩,⟨(R Z2238 u108 108),(R Z7363 u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R u63 (R Z3237 u61 61) 63)⟩,⟨⟨(R u76 Z488 76),(R Z4793 u72 72),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨(R u93 Z1490 93),(R Z5723 u96 96),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2500 49),(R Z7750 u108 108),(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3615⟩,⟨⟨Z926,(R (R Z5211 u79 79) u96 96),Z926,Z926⟩,⟨Z1799,(R Z6264 u104 104),Z1799,Z1799⟩,Z2670,Z3825⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4272 u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1143 u88 88),(R Z5403 u112 112),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2045,Z6737,Z2045,Z2045⟩,Z2999⟩,⟨⟨Z247,(R (R Z4536 u96 96) u112 112),Z247,Z247⟩,⟨Z1363,Z5557,Z1363,Z1363⟩,⟨(R u45 Z2303 45),(R Z7523 u104 104),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3352⟩,⟨⟨(R Z534 u12 12),(R Z4816 u72 72),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u93 Z1535 93),Z5956,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2523 49),(R (R Z7801 u104 104) u108 108),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3651⟩,⟨⟨Z970,(R Z5238 u79 79),Z970,Z970⟩,⟨Z1828,Z6432,Z1828,Z1828⟩,Z2752,Z3880⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4326 u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1196 u88 88),(R Z5438 u112 112),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2156,Z6842,Z2156,Z2156⟩,(R u60 Z3055 60)⟩,⟨⟨(R Z323 u39 39),Z4650,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1406,Z5611,Z1406,Z1406⟩,⟨(R u45 Z2330 45),(R Z7581 u108 108),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3427⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R Z4840 u72 72),(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨(R (R Z1629 u16 16) u64 64),Z6052,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R u113 Z2555 113),Z3722⟩,⟨⟨(R u24 Z996 24),(R Z5283 u79 79),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1860,(R Z6540 u104 104),Z1860,Z1860⟩,Z2780,(R Z3998 u72 72)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4414,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R u24 Z1226 24) u56 56),(R Z5468 u112 112),(R (R u24 Z1226 24) u56 56),(R (R u24 Z1226 24) u56 56)⟩,⟨(R Z2188 u108 108),(R Z6985 u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3158⟩,⟨⟨Z406,(R (R Z4772 u72 72) u79 79),Z406,Z406⟩,⟨Z1441,Z5666,Z1441,Z1441⟩,⟨(R u63 (R u45 Z2394 45) 63),(R Z7710 u104 104),(R u63 (R u45 Z2394 45) 63),(R u63 (R u45 Z2394 45) 63)⟩,Z3528⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4874 u72 72),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1736,Z6148,Z1736,Z1736⟩,(R u113 Z2604 113),Z3769⟩,⟨⟨Z1019,Z5330,Z1019,Z1019⟩,⟨Z1930,(R (R Z6604 u104 104) u108 108),Z1930,Z1930⟩,(R u120 (R (R Z2889 u88 88) u104 104) 120),(R (R Z4030 u72 72) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4195 u79 79),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1030,(R Z5341 u96 96),Z1030,Z1030⟩,⟨Z1948,(R Z6624 u104 104),Z1948,Z1948⟩,(R u113 Z2921 113)⟩,⟨⟨(R u65 Z130 65),Z4434,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1286 93),Z5492,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2205,(R Z7120 u104 104),Z2205,Z2205⟩,(R Z3183 u61 61)⟩,⟨⟨(R u65 Z441 65),(R (R Z4778 u72 72) u79 79),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1469 29),Z5691,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R (R Z2458 u16 16) u64 64),Z7725,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3555⟩,⟨⟨Z883,(R Z4892 u72 72),Z883,Z883⟩,⟨Z1759,Z6200,Z1759,Z1759⟩,(R u113 Z2615 113),Z3800⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4234 u79 79) u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1091,(R Z5371 u96 96),Z1091,Z1091⟩,⟨(R u103 Z2021 103),Z6684,(R u103 Z2021 103),(R u103 Z2021 103)⟩,Z2982⟩,⟨⟨(R Z190 u72 72),(R Z4519 u96 96),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1348,(R Z5532 u96 96),Z1348,Z1348⟩,⟨(R u60 Z2245 60),(R Z7396 u64 64),(R u60 Z2245 60),(R u60 Z2245 60)⟩,Z3320⟩,⟨⟨(R u78 (R u76 Z498 76) 78),(R Z4801 u72 72),(R u78 (R u76 Z498 76) 78),(R u78 (R u76 Z498 76) 78)⟩,⟨(R u93 (R Z1499 u77 77) 93),(R Z5741 u96 96),(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,⟨(R u113 Z2509 113),(R (R Z7775 u64 64) u104 104),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3632⟩,⟨⟨Z933,(R (R Z5217 u79 79) u112 112),Z933,Z933⟩,⟨Z1815,Z6284,Z1815,Z1815⟩,(R u49 Z2693 49),Z3861⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4288,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u24 Z1154 24),(R Z5420 u96 96),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u45 Z2090 45),Z6807,(R u45 Z2090 45),(R u45 Z2090 45)⟩,(R u63 Z3016 63)⟩,⟨⟨(R u78 Z290 78),Z4566,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1380,(R Z5587 u96 96),Z1380,Z1380⟩,⟨(R u109 Z2314 109),(R Z7540 u104 104),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3375⟩,⟨⟨(R u76 Z546 76),(R Z4824 u72 72),(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u29 Z1556 29),Z5996,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2528 49),(R Z7825 u108 108),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3672⟩,⟨⟨Z984,(R Z5251 u79 79),Z984,Z984⟩,⟨Z1833,Z6496,Z1833,Z1833⟩,(R u120 Z2764 120),Z3886⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4350 u112 112),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u24 Z1202 24),Z5448,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2170,(R (R Z6856 u104 104) u108 108),Z2170,Z2170⟩,(R u60 Z3066 60)⟩,⟨⟨(R (R Z347 u72 72) u79 79),(R Z4675 u112 112),(R (R Z347 u72 72) u79 79),(R (R Z347 u72 72) u79 79)⟩,⟨Z1411,(R Z5633 u112 112),Z1411,Z1411⟩,⟨(R u45 Z2337 45),(R (R Z7605 u104 104) u108 108),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3467⟩,⟨⟨(R u80 (R u78 Z708 78) 80),(R (R Z4849 u72 72) u96 96),(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6076 u108 108),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u49 Z2576 49),Z3741⟩,⟨⟨(R u24 Z1001 24),Z5313,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R (R Z1869 u104 104) u108 108),Z6560,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,(R u120 Z2817 120),(R (R Z4006 u72 72) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4206 u79 79),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1037 u88 88),(R Z5347 u112 112),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1968,(R Z6640 u108 108),Z1968,Z1968⟩,(R u113 Z2934 113)⟩,⟨⟨Z160,(R Z4452 u112 112),Z160,Z160⟩,⟨(R u93 Z1299 93),(R Z5510 u96 96),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2215,(R Z7258 u108 108),Z2215,Z2215⟩,Z3198⟩,⟨⟨Z479,(R Z4785 u72 72),Z479,Z479⟩,⟨(R u29 Z1477 29),(R Z5710 u96 96),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2490 49),(R Z7734 u108 108),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3582⟩,⟨⟨Z906,(R (R Z5197 u79 79) u96 96),Z906,Z906⟩,⟨Z1765,Z6220,Z1765,Z1765⟩,Z2628,Z3816⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4247 u79 79),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u24 Z1108 24),(R Z5377 u112 112),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R (R u103 Z2025 103) u104 104),(R Z6700 u64 64),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,Z2992⟩,⟨⟨(R u1 Z207 1),(R Z4528 u96 96),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1354,(R (R Z5537 u96 96) u112 112),Z1354,Z1354⟩,⟨Z2253,Z7495,Z2253,Z2253⟩,Z3327⟩,⟨⟨(R u78 Z502 78),(R Z4806 u72 72),(R u78 Z502 78),(R u78 Z502 78)⟩,⟨(R u29 Z1505 29),Z5759,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2513 113),(R Z7780 u108 108),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3639⟩,⟨⟨Z958,(R Z5226 u79 79),Z958,Z958⟩,⟨Z1821,(R Z6400 u64 64),Z1821,Z1821⟩,(R u113 Z2720 113),Z3873⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4306,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1161,Z5429,Z1161,Z1161⟩,⟨(R u109 Z2121 109),(R Z6831 u104 104),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R (R Z3046 u124 124) u127 127)⟩,⟨⟨Z300,Z4583,Z300,Z300⟩,⟨Z1390,Z5596,Z1390,Z1390⟩,⟨(R u109 Z2319 109),(R Z7544 u104 104),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3412⟩,⟨⟨(R Z564 u79 79),(R Z4829 u72 72),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨(R u63 (R u29 Z1566 29) 63),Z6012,(R u63 (R u29 Z1566 29) 63),(R u63 (R u29 Z1566 29) 63)⟩,⟨(R u49 Z2532 49),(R Z7841 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3691⟩,⟨⟨Z989,(R (R Z5261 u79 79) u96 96),Z989,Z989⟩,⟨Z1837,Z6512,Z1837,Z1837⟩,(R u120 Z2772 120),(R Z3986 u72 72)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4372,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u24 Z1207 24),(R Z5455 u96 96),(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z2181,(R Z6866 u108 108),Z2181,Z2181⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨(R u24 Z359 24),(R Z4702 u112 112),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u60 Z1417 60),(R Z5645 u112 112),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2363 109),Z7625,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3495⟩,⟨⟨(R u78 Z715 78),(R (R (R Z4854 u72 72) u96 96) u112 112),(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6096,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u49 Z2587 49),Z3760⟩,⟨⟨Z1005,Z5317,Z1005,Z1005⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z6576 u108 108),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,(R u103 Z2829 103),(R Z4014 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4215 u79 79),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1042,Z5357,Z1042,Z1042⟩,⟨(R Z1973 u104 104),Z6656,(R Z1973 u104 104),(R Z1973 u104 104)⟩,Z2952⟩,⟨⟨(R Z165 u12 12),Z4476,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1321,Z5515,Z1321,Z1321⟩,⟨Z2235,(R Z7291 u64 64),Z2235,Z2235⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R Z483 u12 12),(R Z4789 u72 72),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨(R u93 Z1486 93),(R Z5718 u96 96),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2494 49),(R (R Z7747 u64 64) u104 104),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3596⟩,⟨⟨Z922,(R Z5208 u79 79),Z922,Z922⟩,⟨(R Z1791 u39 39),Z6252,(R Z1791 u39 39),(R Z1791 u39 39)⟩,(R u120 Z2661 120),Z3822⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4260,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1140,(R Z5385 u112 112),Z1140,Z1140⟩,⟨(R u103 Z2029 103),Z6713,(R u103 Z2029 103),(R u103 Z2029 103)⟩,(R Z2996 u124 124)⟩,⟨⟨(R u65 Z232 65),(R Z4532 u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1358,Z5552,Z1358,Z1358⟩,⟨(R Z2264 u12 12),Z7520,(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3339⟩,⟨⟨Z512,(R Z4813 u72 72),Z512,Z512⟩,⟨(R u93 (R u78 Z1532 78) 93),Z5805,(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,⟨(R u113 Z2519 113),(R (R Z7798 u104 104) u108 108),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3645⟩,⟨⟨Z967,(R Z5233 u79 79),Z967,Z967⟩,⟨Z1825,(R Z6420 u104 104),Z1825,Z1825⟩,Z2742,Z3877⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4318,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1192,Z5434,Z1192,Z1192⟩,⟨Z2136,Z6839,Z2136,Z2136⟩,(R (R Z3050 u124 124) u127 127)⟩,⟨⟨Z314,(R Z4603 u112 112),Z314,Z314⟩,⟨Z1396,(R Z5602 u96 96),Z1396,Z1396⟩,⟨(R u109 Z2325 109),(R Z7556 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3422⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R Z4836 u72 72),(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u93 Z1590 93),(R Z6028 u64 64),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u113 Z2552 113),Z3716⟩,⟨⟨Z993,(R Z5268 u79 79),Z993,Z993⟩,⟨Z1847,Z6528,Z1847,Z1847⟩,(R u120 Z2776 120),(R Z3992 u72 72)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4393,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 Z1215 24),(R Z5462 u96 96),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R Z2185 u108 108),(R Z6882 u64 64),(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z366,(R (R Z4769 u72 72) u79 79),Z366,Z366⟩,⟨(R u60 Z1428 60),(R Z5657 u96 96),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u45 Z2383 45),(R Z7698 u108 108),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3505⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4869 u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1731,Z6136,Z1731,Z1731⟩,(R u49 Z2591 49),Z3764⟩,⟨⟨Z1009,Z5325,Z1009,Z1009⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6592,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R u120 Z2871 120),(R Z4027 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4227 u79 79),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u93 Z1077 93),(R Z5364 u96 96),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u103 Z2015 103),(R Z6672 u64 64),(R u103 Z2015 103),(R u103 Z2015 103)⟩,(R u60 Z2962 60)⟩,⟨⟨(R u76 Z176 76),(R Z4513 u96 96),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1330,Z5522,Z1330,Z1330⟩,⟨(R Z2239 u108 108),(R (R Z7370 u104 104) u108 108),(R Z2239 u108 108),(R Z2239 u108 108)⟩,(R (R (R (R Z3313 u96 96) u112 112) u124 124) u127 127)⟩,⟨⟨(R u76 Z489 76),(R (R Z4794 u72 72) u112 112),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u93 Z1492 93),(R Z5732 u96 96),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2505 49),(R Z7751 u108 108),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3616⟩,⟨⟨Z927,(R Z5212 u79 79),Z927,Z927⟩,⟨Z1800,(R Z6268 u108 108),Z1800,Z1800⟩,(R u120 Z2673 120),Z3830⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4273,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1144 u88 88),Z5406,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2048,(R Z6740 u104 104),Z2048,Z2048⟩,(R u63 (R u60 Z3005 60) 63)⟩,⟨⟨Z263,(R Z4546 u96 96),Z263,Z263⟩,⟨Z1368,Z5570,Z1368,Z1368⟩,⟨(R u45 Z2305 45),(R Z7524 u108 108),(R u45 Z2305 45),(R u45 Z2305 45)⟩,Z3353⟩,⟨⟨(R Z536 u12 12),(R Z4817 u72 72),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u93 (R u78 Z1536 78) 93),Z5964,(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,⟨(R u49 Z2524 49),(R (R (R Z7802 u64 64) u104 104) u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3656⟩,⟨⟨Z971,(R Z5240 u79 79),Z971,Z971⟩,⟨Z1829,Z6436,Z1829,Z1829⟩,Z2754,Z3881⟩⟩,⟨⟨⟨Z88,Z4330,Z88,Z88⟩,⟨(R Z1197 u88 88),Z5441,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2157,(R Z6847 u64 64),Z2157,Z2157⟩,(R u60 Z3056 60)⟩,⟨⟨(R Z324 u39 39),Z4651,(R Z324 u39 39),(R Z324 u39 39)⟩,⟨Z1407,Z5618,Z1407,Z1407⟩,⟨(R u45 Z2331 45),Z7582,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3460⟩,⟨⟨(R u76 Z605 76),(R Z4842 u72 72),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1659,Z6060,Z1659,Z1659⟩,(R u113 Z2556 113),Z3729⟩,⟨⟨Z997,(R Z5292 u79 79),Z997,Z997⟩,⟨(R (R Z1865 u104 104) u108 108),(R Z6544 u108 108),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,Z2785,(R Z3999 u72 72)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4416,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1254,Z5474,Z1254,Z1254⟩,⟨Z2189,(R (R Z7015 u64 64) u104 104),Z2189,Z2189⟩,(R (R Z3179 u61 61) u64 64)⟩,⟨⟨(R u1 Z408 1),(R (R (R Z4773 u72 72) u79 79) u96 96),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u76 Z1442 76),Z5670,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u45 Z2395 45),(R (R Z7711 u64 64) u104 104),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3545⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4883 u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1737,Z6152,Z1737,Z1737⟩,(R u113 Z2605 113),Z3793⟩,⟨⟨Z1023,Z5333,Z1023,Z1023⟩,⟨Z1936,(R Z6608 u104 104),Z1936,Z1936⟩,(R u120 (R (R Z2890 u88 88) u104 104) 120),(R (R Z4031 u72 72) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4196 u79 79),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1031,Z5342,Z1031,Z1031⟩,⟨Z1949,(R (R Z6628 u64 64) u104 104),Z1949,Z1949⟩,(R u113 Z2927 113)⟩,⟨⟨Z139,Z4435,Z139,Z139⟩,⟨(R u93 Z1287 93),(R Z5494 u112 112),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2209,Z7165,Z2209,Z2209⟩,Z3195⟩,⟨⟨(R Z455 u77 77),(R (R (R Z4779 u72 72) u79 79) u112 112),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u29 Z1471 29),(R Z5693 u112 112),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7731 u64 64),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3566⟩,⟨⟨Z894,(R (R Z4896 u72 72) u112 112),Z894,Z894⟩,⟨Z1761,(R Z6204 u104 104),Z1761,Z1761⟩,(R u113 Z2616 113),Z3810⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4235 u79 79) u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1095,Z5373,Z1095,Z1095⟩,⟨(R u103 Z2022 103),(R Z6688 u64 64),(R u103 Z2022 103),(R u103 Z2022 103)⟩,Z2989⟩,⟨⟨Z194,(R Z4520 u96 96),Z194,Z194⟩,⟨Z1349,(R Z5533 u96 96),Z1349,Z1349⟩,⟨Z2247,Z7490,Z2247,Z2247⟩,Z3323⟩,⟨⟨(R u76 Z499 76),(R (R Z4802 u72 72) u96 96),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u29 Z1501 29),(R (R Z5745 u96 96) u112 112),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2510 113),(R Z7776 u108 108),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3633⟩,⟨⟨Z934,(R Z5220 u79 79),Z934,Z934⟩,⟨Z1818,Z6288,Z1818,Z1818⟩,(R u113 Z2708 113),Z3864⟩⟩,⟨⟨⟨Z61,Z4292,Z61,Z61⟩,⟨(R u24 Z1155 24),Z5424,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u109 Z2110 109),(R Z6811 u108 108),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u63 Z3018 63)⟩,⟨⟨(R u78 Z291 78),Z4567,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1382,Z5589,Z1382,Z1382⟩,⟨(R u109 Z2315 109),(R Z7541 u104 104),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3382⟩,⟨⟨(R u76 Z547 76),(R Z4826 u72 72),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u63 (R u29 Z1557 29) 63),(R Z6000 u104 104),(R u63 (R u29 Z1557 29) 63),(R u63 (R u29 Z1557 29) 63)⟩,⟨(R u49 Z2529 49),(R (R Z7831 u64 64) u108 108),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3675⟩,⟨⟨Z985,(R Z5252 u79 79),Z985,Z985⟩,⟨Z1834,Z6500,Z1834,Z1834⟩,Z2768,(R Z3954 u112 112)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4351 u112 112),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u24 Z1203 24),(R Z5449 u112 112),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2171,(R Z6857 u104 104),Z2171,Z2171⟩,(R u60 Z3067 60)⟩,⟨⟨Z354,(R Z4676 u112 112),Z354,Z354⟩,⟨Z1412,Z5636,Z1412,Z1412⟩,⟨(R u109 Z2360 109),(R Z7612 u108 108),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3488⟩,⟨⟨(R u80 (R u78 Z711 78) 80),(R (R Z4850 u72 72) u96 96),(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6080,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u49 Z2578 49),Z3756⟩,⟨⟨(R u24 Z1002 24),Z5314,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R (R Z1870 u104 104) u108 108),Z6564,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,(R u120 (R u103 Z2819 103) 120),(R (R Z4007 u72 72) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4210 u79 79) u96 96),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z1038 u88 88),(R Z5352 u96 96),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1969,(R Z6644 u108 108),Z1969,Z1969⟩,Z2942⟩,⟨⟨(R Z162 u12 12),Z4462,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1307,Z5511,Z1307,Z1307⟩,⟨Z2229,(R (R Z7265 u104 104) u108 108),Z2229,Z2229⟩,Z3207⟩,⟨⟨(R (R Z480 u12 12) u14 14),(R Z4786 u72 72),(R (R Z480 u12 12) u14 14),(R (R Z480 u12 12) u14 14)⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5711 u96 96),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u49 Z2491 49),(R Z7740 u64 64),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3585⟩,⟨⟨Z907,(R Z5198 u79 79),Z907,Z907⟩,⟨(R Z1787 u39 39),Z6224,(R Z1787 u39 39),(R Z1787 u39 39)⟩,(R u60 Z2648 60),Z3818⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4248 u79 79),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u24 Z1111 24),Z5380,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R (R u103 Z2026 103) u104 104),Z6704,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,(R Z2993 u124 124)⟩,⟨⟨(R u65 Z221 65),(R Z4529 u96 96),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1355,(R Z5540 u96 96),Z1355,Z1355⟩,⟨(R u60 Z2254 60),(R Z7500 u64 64),(R u60 Z2254 60),(R u60 Z2254 60)⟩,Z3330⟩,⟨⟨(R u78 Z503 78),(R Z4807 u72 72),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u29 Z1507 29),Z5768,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2514 113),(R (R Z7781 u64 64) u108 108),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3641⟩,⟨⟨Z959,(R Z5228 u79 79),Z959,Z959⟩,⟨Z1822,Z6408,Z1822,Z1822⟩,(R u113 Z2726 113),Z3874⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4308,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1186,Z5431,Z1186,Z1186⟩,⟨(R u109 Z2122 109),(R Z6832 u108 108),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨Z302,Z4595,Z302,Z302⟩,⟨Z1391,(R Z5598 u96 96),Z1391,Z1391⟩,⟨(R u109 Z2320 109),(R (R Z7545 u64 64) u104 104),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3413⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R Z4831 u72 72),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u29 Z1567 29),Z6016,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2549 113),Z7844,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3696⟩,⟨⟨(R u24 Z990 24),(R (R Z5262 u79 79) u96 96),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1838,Z6516,Z1838,Z1838⟩,(R u120 Z2773 120),(R Z3988 u72 72)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4378 u96 96),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u24 Z1209 24),(R Z5457 u96 96),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z2182,(R (R Z6868 u64 64) u108 108),Z2182,Z2182⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨Z360,(R Z4703 u112 112),Z360,Z360⟩,⟨(R u60 Z1420 60),(R Z5653 u96 96),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z7631 u64 64),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,Z3498⟩,⟨⟨(R u78 (R Z722 u77 77) 78),(R (R Z4857 u72 72) u96 96),(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨Z1712,Z6108,Z1712,Z1712⟩,(R u49 Z2588 49),Z3761⟩,⟨⟨(R u24 Z1006 24),Z5320,(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u109 Z1905 109),Z6580,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u103 Z2832 103),(R Z4016 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4216 u79 79),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1065,(R Z5358 u112 112),Z1065,Z1065⟩,⟨(R Z1974 u104 104),Z6660,(R Z1974 u104 104),(R Z1974 u104 104)⟩,Z2953⟩,⟨⟨(R Z166 u12 12),Z4492,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1322,(R Z5516 u112 112),Z1322,Z1322⟩,⟨(R Z2236 u108 108),(R Z7312 u104 104),(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R (R Z485 u12 12) u14 14),(R Z4790 u72 72),(R (R Z485 u12 12) u14 14),(R (R Z485 u12 12) u14 14)⟩,⟨(R u93 Z1488 93),(R Z5719 u96 96),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2495 49),(R Z7748 u108 108),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3613⟩,⟨⟨Z923,(R Z5209 u79 79),Z923,Z923⟩,⟨(R u103 Z1796 103),Z6256,(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R u120 Z2666 120),Z3823⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4264,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1141,Z5388,Z1141,Z1141⟩,⟨Z2041,(R Z6723 u104 104),Z2041,Z2041⟩,Z2997⟩,⟨⟨(R u65 Z233 65),(R (R Z4534 u96 96) u112 112),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1359,Z5553,Z1359,Z1359⟩,⟨(R u45 Z2297 45),(R Z7521 u64 64),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3341⟩,⟨⟨Z525,(R Z4814 u72 72),Z525,Z525⟩,⟨(R u93 Z1533 93),(R Z5845 u112 112),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2521 113),(R (R Z7799 u104 104) u108 108),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3647⟩,⟨⟨Z968,(R Z5235 u79 79),Z968,Z968⟩,⟨Z1826,(R Z6424 u108 108),Z1826,Z1826⟩,Z2743,Z3878⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4320,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1193,Z5436,Z1193,Z1193⟩,⟨Z2150,(R Z6840 u104 104),Z2150,Z2150⟩,(R Z3051 u127 127)⟩,⟨⟨Z317,(R Z4604 u112 112),Z317,Z317⟩,⟨Z1401,(R (R Z5603 u96 96) u112 112),Z1401,Z1401⟩,⟨(R u109 (R Z2328 u77 77) 109),Z7559,(R u109 (R Z2328 u77 77) 109),(R u109 (R Z2328 u77 77) 109)⟩,Z3424⟩,⟨⟨(R u76 Z599 76),(R (R Z4838 u72 72) u96 96),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R (R (R Z1604 u79 79) u96 96) u127 127),Z6032,(R (R (R Z1604 u79 79) u96 96) u127 127),(R (R (R Z1604 u79 79) u96 96) u127 127)⟩,(R u113 Z2553 113),Z3718⟩,⟨⟨(R u24 Z994 24),(R Z5278 u79 79),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1848,(R Z6532 u64 64),Z1848,Z1848⟩,Z2777,(R Z3994 u72 72)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4399,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 Z1218 24),Z5466,(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨(R Z2186 u108 108),(R Z6893 u104 104),(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u24 Z369 24),(R (R Z4770 u72 72) u79 79),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R u60 Z1431 60),(R (R Z5658 u96 96) u112 112),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u63 (R u45 Z2385 45) 63),(R (R Z7705 u104 104) u108 108),(R u63 (R u45 Z2385 45) 63),(R u63 (R u45 Z2385 45) 63)⟩,Z3506⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4870 u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1733,(R Z6140 u104 104),Z1733,Z1733⟩,(R u113 Z2602 113),Z3765⟩,⟨⟨Z1017,Z5328,Z1017,Z1017⟩,⟨(R u109 Z1917 109),Z6596,(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R u120 Z2877 120),(R Z4028 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4228 u79 79),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u93 Z1082 93),(R Z5366 u96 96),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u103 Z2016 103),Z6676,(R u103 Z2016 103),(R u103 Z2016 103)⟩,Z2965⟩,⟨⟨(R u76 Z181 76),(R Z4514 u96 96),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1337,Z5523,Z1337,Z1337⟩,⟨(R Z2240 u108 108),(R Z7381 u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3317⟩,⟨⟨(R u78 Z491 78),(R Z4797 u72 72),(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R u93 Z1493 93),(R (R Z5733 u96 96) u112 112),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2506 113),(R (R Z7753 u64 64) u108 108),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3618⟩,⟨⟨Z930,(R Z5213 u79 79),Z930,Z930⟩,⟨(R u103 Z1808 103),Z6272,(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R Z2678 u124 124),Z3835⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4274,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1145 u88 88),(R Z5410 u112 112),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R (R Z2053 u39 39) u56 56),(R Z6798 u104 104),(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,(R u63 (R u60 Z3006 60) 63)⟩,⟨⟨Z270,Z4553,Z270,Z270⟩,⟨Z1369,(R Z5572 u112 112),Z1369,Z1369⟩,⟨(R u45 Z2306 45),(R Z7531 u104 104),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3355⟩,⟨⟨(R Z537 u12 12),(R Z4819 u72 72),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨Z1553,Z5980,Z1553,Z1553⟩,⟨(R u49 Z2525 49),(R Z7806 u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3665⟩,⟨⟨Z979,(R (R Z5242 u79 79) u112 112),Z979,Z979⟩,⟨Z1830,Z6440,Z1830,Z1830⟩,(R Z2757 u56 56),Z3882⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4343,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1198 u88 88),(R Z5443 u96 96),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2159,(R Z6848 u104 104),Z2159,Z2159⟩,(R u60 Z3060 60)⟩,⟨⟨(R Z325 u39 39),(R Z4655 u112 112),(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1408,Z5619,Z1408,Z1408⟩,⟨(R u45 Z2332 45),(R Z7587 u64 64),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3462⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R Z4843 u72 72),(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6064,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2557 113),Z3733⟩,⟨⟨Z998,(R Z5296 u79 79),Z998,Z998⟩,⟨(R (R Z1866 u104 104) u108 108),Z6548,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,Z2787,(R Z4002 u72 72)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4422,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u29 Z1255 29),Z5475,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2197,Z7029,Z2197,Z2197⟩,(R (R Z3180 u61 61) u64 64)⟩,⟨⟨(R u1 Z420 1),(R (R Z4774 u72 72) u79 79),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u76 Z1447 76),Z5673,(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R u63 (R u45 Z2398 45) 63),(R Z7712 u108 108),(R u63 (R u45 Z2398 45) 63),(R u63 (R u45 Z2398 45) 63)⟩,Z3546⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4884 u72 72) u112 112),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1749,Z6160,Z1749,Z1749⟩,(R u113 Z2612 113),Z3794⟩,⟨⟨Z1024,Z5334,Z1024,Z1024⟩,⟨Z1937,(R Z6612 u104 104),Z1937,Z1937⟩,(R u120 (R (R Z2891 u88 88) u104 104) 120),(R (R Z4032 u72 72) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4200 u79 79),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1035,Z5343,Z1035,Z1035⟩,⟨Z1956,(R Z6632 u108 108),Z1956,Z1956⟩,(R u113 Z2928 113)⟩,⟨⟨Z141,Z4443,Z141,Z141⟩,⟨(R u93 Z1292 93),Z5497,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2210,(R Z7207 u104 104),Z2210,Z2210⟩,Z3196⟩,⟨⟨Z459,(R (R Z4782 u72 72) u79 79),Z459,Z459⟩,⟨(R u29 Z1473 29),Z5696,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7732 u64 64),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3572⟩,⟨⟨Z903,(R Z5193 u79 79),Z903,Z903⟩,⟨Z1762,Z6212,Z1762,Z1762⟩,(R u113 Z2617 113),Z3811⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4236 u79 79) u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u24 Z1096 24),Z5375,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨(R u103 Z2023 103),Z6692,(R u103 Z2023 103),(R u103 Z2023 103)⟩,Z2990⟩,⟨⟨(R u1 Z195 1),(R Z4526 u96 96),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1352,(R Z5535 u96 96),Z1352,Z1352⟩,⟨(R u60 Z2248 60),(R Z7493 u104 104),(R u60 Z2248 60),(R u60 Z2248 60)⟩,Z3325⟩,⟨⟨(R u76 Z500 76),(R Z4803 u72 72),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u29 Z1502 29),Z5754,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2511 113),(R Z7777 u108 108),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3635⟩,⟨⟨Z936,(R Z5222 u79 79),Z936,Z936⟩,⟨Z1819,(R Z6292 u64 64),Z1819,Z1819⟩,(R u113 Z2713 113),Z3866⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4294 u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u24 Z1157 24),Z5425,(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨(R u109 Z2115 109),Z6812,(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z3041⟩,⟨⟨(R u78 Z293 78),Z4568,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1383,Z5591,Z1383,Z1383⟩,⟨(R u109 Z2316 109),(R Z7542 u104 104),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3384⟩,⟨⟨(R u76 Z548 76),(R (R Z4827 u72 72) u96 96),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u29 Z1564 29),(R Z6004 u108 108),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2530 49),(R (R Z7832 u64 64) u108 108),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3689⟩,⟨⟨Z986,(R (R Z5258 u79 79) u96 96),Z986,Z986⟩,⟨Z1835,(R Z6504 u104 104),Z1835,Z1835⟩,Z2770,(R (R Z3982 u72 72) u79 79)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4352 u112 112),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u24 Z1204 24),Z5452,(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2179,(R (R Z6862 u64 64) u104 104),Z2179,Z2179⟩,(R u60 Z3068 60)⟩,⟨⟨(R u24 Z356 24),Z4687,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1413,(R Z5638 u112 112),Z1413,Z1413⟩,⟨(R u109 Z2361 109),(R (R Z7617 u64 64) u108 108),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3489⟩,⟨⟨(R u80 (R u78 Z712 78) 80),(R (R Z4852 u72 72) u96 96),(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6088,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u49 Z2579 49),Z3758⟩,⟨⟨Z1003,Z5315,Z1003,Z1003⟩,⟨Z1871,(R Z6568 u64 64),Z1871,Z1871⟩,(R u120 Z2820 120),(R Z4010 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4211 u79 79) u96 96),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1040 u88 88),Z5353,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R Z1971 u104 104),(R Z6648 u108 108),(R Z1971 u104 104),(R Z1971 u104 104)⟩,Z2946⟩,⟨⟨(R Z163 u12 12),(R Z4470 u96 96),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1309,Z5512,Z1309,Z1309⟩,⟨Z2230,(R (R Z7277 u64 64) u108 108),Z2230,Z2230⟩,Z3208⟩,⟨⟨(R (R Z481 u12 12) u14 14),(R Z4787 u72 72),(R (R Z481 u12 12) u14 14),(R (R Z481 u12 12) u14 14)⟩,⟨(R u93 Z1484 93),(R (R Z5712 u96 96) u112 112),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u49 Z2492 49),(R (R Z7741 u104 104) u108 108),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3589⟩,⟨⟨Z920,(R Z5202 u79 79),Z920,Z920⟩,⟨(R Z1788 u39 39),(R Z6232 u64 64),(R Z1788 u39 39),(R Z1788 u39 39)⟩,(R Z2651 u56 56),Z3820⟩⟩,⟨⟨⟨Z35,Z4254,Z35,Z35⟩,⟨Z1120,Z5383,Z1120,Z1120⟩,⟨(R (R u103 Z2027 103) u104 104),(R Z6708 u64 64),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,(R Z2994 u124 124)⟩,⟨⟨(R u65 Z226 65),(R Z4530 u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1356,Z5542,Z1356,Z1356⟩,⟨(R u60 Z2256 60),(R Z7514 u104 104),(R u60 Z2256 60),(R u60 Z2256 60)⟩,Z3331⟩,⟨⟨(R u78 Z504 78),(R (R Z4808 u72 72) u112 112),(R u78 Z504 78),(R u78 Z504 78)⟩,⟨(R u29 Z1509 29),Z5796,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2515 113),Z7789,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3642⟩,⟨⟨Z960,(R Z5229 u79 79),Z960,Z960⟩,⟨Z1823,Z6412,Z1823,Z1823⟩,Z2731,Z3875⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4314,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1187,(R Z5432 u96 96),Z1187,Z1187⟩,⟨(R u109 Z2128 109),Z6833,(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R (R Z3048 u124 124) u127 127)⟩,⟨⟨Z305,Z4596,Z305,Z305⟩,⟨Z1394,(R Z5599 u96 96),Z1394,Z1394⟩,⟨(R u109 Z2322 109),(R Z7546 u108 108),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3417⟩,⟨⟨(R u76 Z593 76),(R Z4832 u72 72),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u63 (R u29 Z1568 29) 63),Z6020,(R u63 (R u29 Z1568 29) 63),(R u63 (R u29 Z1568 29) 63)⟩,⟨(R u113 Z2550 113),Z7846,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3707⟩,⟨⟨Z991,(R (R (R Z5263 u79 79) u96 96) u112 112),Z991,Z991⟩,⟨Z1839,Z6520,Z1839,Z1839⟩,(R u120 Z2774 120),(R Z3990 u72 72)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4386,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u24 Z1212 24),(R Z5458 u96 96),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R Z2183 u108 108),(R Z6873 u64 64),(R Z2183 u108 108),(R Z2183 u108 108)⟩,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨(R u24 Z363 24),(R Z4704 u112 112),(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1424,(R Z5654 u96 96),Z1424,Z1424⟩,⟨(R u109 (R u78 Z2365 78) 109),(R Z7690 u108 108),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,Z3501⟩,⟨⟨(R Z747 u16 16),(R Z4861 u72 72),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1723,Z6128,Z1723,Z1723⟩,(R u49 Z2589 49),Z3762⟩,⟨⟨(R u24 Z1007 24),Z5321,(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R u109 Z1906 109),Z6584,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u120 Z2867 120),(R Z4023 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4218 u79 79),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u93 Z1070 93),Z5361,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1975,Z6664,Z1975,Z1975⟩,(R u60 Z2958 60)⟩,⟨⟨(R Z167 u12 12),(R Z4495 u112 112),(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1323,Z5519,Z1323,Z1323⟩,⟨(R Z2237 u108 108),(R Z7346 u108 108),(R Z2237 u108 108),(R Z2237 u108 108)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨(R u78 (R u76 Z486 76) 78),(R Z4792 u72 72),(R u78 (R u76 Z486 76) 78),(R u78 (R u76 Z486 76) 78)⟩,⟨(R u93 Z1489 93),(R (R Z5720 u96 96) u112 112),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2497 49),(R Z7749 u108 108),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3614⟩,⟨⟨Z924,(R Z5210 u79 79),Z924,Z924⟩,⟨(R u103 Z1797 103),Z6260,(R u103 Z1797 103),(R u103 Z1797 103)⟩,(R u120 Z2667 120),Z3824⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4270 u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1142 u88 88),Z5401,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2043,(R Z6730 u64 64),Z2043,Z2043⟩,(R Z2998 u124 124)⟩,⟨⟨(R Z244 u77 77),(R (R Z4535 u96 96) u112 112),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1360,(R Z5554 u112 112),Z1360,Z1360⟩,⟨(R u45 Z2298 45),Z7522,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3351⟩,⟨⟨Z531,(R (R Z4815 u72 72) u96 96),Z531,Z531⟩,⟨(R u93 (R u78 Z1534 78) 93),(R Z5855 u112 112),(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,⟨Z2522,(R (R Z7800 u104 104) u108 108),Z2522,Z2522⟩,Z3649⟩,⟨⟨Z969,(R (R Z5236 u79 79) u96 96),Z969,Z969⟩,⟨Z1827,Z6428,Z1827,Z1827⟩,Z2751,Z3879⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4322,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1195 u88 88),Z5437,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2151,(R Z6841 u108 108),Z2151,Z2151⟩,(R u60 Z3054 60)⟩,⟨⟨Z321,Z4615,Z321,Z321⟩,⟨Z1404,(R Z5606 u96 96),Z1404,Z1404⟩,⟨Z2329,(R Z7565 u64 64),Z2329,Z2329⟩,Z3425⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R Z4839 u72 72),(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u24 Z1611 24),Z6036,(R u24 Z1611 24),(R u24 Z1611 24)⟩,(R u113 Z2554 113),Z3719⟩,⟨⟨(R u24 Z995 24),(R Z5279 u79 79),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1854,Z6536,Z1854,Z1854⟩,Z2778,(R Z3996 u72 72)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4400,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R u24 Z1224 24) u56 56),Z5467,(R (R u24 Z1224 24) u56 56),(R (R u24 Z1224 24) u56 56)⟩,⟨Z2187,(R Z6951 u104 104),Z2187,Z2187⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u24 Z372 24),(R (R Z4771 u72 72) u79 79),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R Z1434 u12 12),(R Z5661 u96 96),(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨(R u45 Z2386 45),(R Z7706 u104 104),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3519⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4871 u72 72) u112 112),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1735,(R Z6144 u108 108),Z1735,Z1735⟩,(R u113 Z2603 113),Z3767⟩,⟨⟨Z1018,(R Z5329 u96 96),Z1018,Z1018⟩,⟨Z1924,(R Z6600 u64 64),Z1924,Z1924⟩,(R u120 (R Z2888 u88 88) 120),(R (R Z4029 u72 72) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4231 u79 79),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u93 Z1083 93),(R Z5367 u96 96),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u103 Z2019 103),Z6680,(R u103 Z2019 103),(R u103 Z2019 103)⟩,Z2978⟩,⟨⟨(R u76 Z182 76),(R Z4517 u96 96),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1342,Z5526,Z1342,Z1342⟩,⟨Z2241,(R (R Z7382 u64 64) u108 108),Z2241,Z2241⟩,Z3318⟩,⟨⟨(R u78 (R u76 Z496 76) 78),(R Z4799 u72 72),(R u78 (R u76 Z496 76) 78),(R u78 (R u76 Z496 76) 78)⟩,⟨(R u93 Z1495 93),(R Z5736 u96 96),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2507 113),Z7761,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3619⟩,⟨⟨Z931,(R Z5215 u79 79),Z931,Z931⟩,⟨(R u103 Z1809 103),Z6276,(R u103 Z1809 103),(R u103 Z1809 103)⟩,Z2681,Z3854⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4276,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1147 u88 88),Z5418,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2083,(R Z6799 u108 108),Z2083,Z2083⟩,(R u60 Z3009 60)⟩,⟨⟨(R u78 Z281 78),Z4555,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1370,Z5575,Z1370,Z1370⟩,⟨(R (R u45 Z2312 45) u61 61),(R Z7532 u108 108),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,Z3357⟩,⟨⟨(R u76 Z541 76),(R Z4820 u72 72),(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u29 Z1554 29),Z5988,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2526 49),(R Z7810 u104 104),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3668⟩,⟨⟨Z980,(R Z5245 u79 79),Z980,Z980⟩,⟨Z1831,Z6444,Z1831,Z1831⟩,(R u120 Z2762 120),Z3883⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4347,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1199 u88 88),Z5445,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2160,(R Z6849 u108 108),Z2160,Z2160⟩,(R u60 Z3061 60)⟩,⟨⟨(R u103 Z342 103),(R Z4656 u112 112),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1409,Z5623,Z1409,Z1409⟩,⟨(R u45 Z2334 45),(R Z7590 u108 108),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3463⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R (R Z4844 u72 72) u112 112),(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6068,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2558 113),Z3735⟩,⟨⟨Z999,(R (R Z5298 u79 79) u112 112),Z999,Z999⟩,⟨(R Z1867 u104 104),Z6552,(R Z1867 u104 104),(R Z1867 u104 104)⟩,(R (R Z2810 u39 39) u56 56),(R Z4003 u72 72)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4424,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1278,Z5479,Z1278,Z1278⟩,⟨Z2198,(R Z7035 u64 64),Z2198,Z2198⟩,(R (R Z3181 u61 61) u64 64)⟩,⟨⟨(R u1 Z421 1),(R (R Z4775 u72 72) u79 79),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u76 Z1453 76),Z5674,(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z7717 u64 64) u108 108),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3547⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4887 u72 72),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1750,(R Z6168 u64 64),Z1750,Z1750⟩,(R u113 Z2613 113),Z3795⟩,⟨⟨Z1025,(R Z5335 u112 112),Z1025,Z1025⟩,⟨Z1943,(R Z6616 u104 104),Z1943,Z1943⟩,(R u49 Z2895 49),(R Z4042 u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26682 ok26682)
