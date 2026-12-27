import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1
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
private def s40491 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293449) (lf 6789077436038792790028) (lf 57349)) (node (lf 8486285992611741450374) (lf 1008901984982138926) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8523341855) (lf 864791195288076342) (lf 8523341855) (lf 8523341855)) (node (lf 843843) (lf 698140415009931276) (lf 843843) (lf 843843))) (node (node (lf 1122313) (lf 3440961) (lf 6789194535126662774806) (lf 1122313)) (node (lf 34637770711055) (lf 1008916278633300040) (lf 34637770711055) (lf 34637770711055)) (node (lf 57729796874309) (lf 9298122878036193493036) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040943787) (lf 85222084116500) (lf 16040943787) (lf 16040943787))) (node (node (lf 1204243) (lf 3342709) (lf 1098968476817162276) (lf 1204243)) (node (lf 64324987412517) (lf 7084324429206577840156) (lf 64324987412517) (lf 64324987412517)) (node (lf 14430134419) (lf 8265060178308352278580) (lf 14430134419) (lf 14430134419)) (node (lf 62129856913457) (lf 1130538757541249062) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10478164998020038606868) (lf 918821190502998046) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 12953526455) (lf 9297933719155262193694) (lf 12953526455) (lf 12953526455)) (node (lf 1007709) (lf 9371909869724328706120) (lf 1007709) (lf 1007709)) (node (lf 140204310421719) (lf 138003205521488) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 1335435) (lf 3473693) (lf 1062926485121794060) (lf 1335435)) (node (lf 828755251310133384) (lf 1080962877555081268) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 12953559225) (lf 1080973873006903368) (lf 12953559225) (lf 12953559225)) (node (lf 1990851) (lf 137998105378828) (lf 1990851) (lf 1990851))) (node (node (lf 1155085) (lf 3375437) (lf 891795194960723990) (lf 1155085)) (node (lf 8781442908838841073806) (lf 1135019269370642508) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 118760746303624) (lf 7527091332868290822190) (lf 118760746303624) (lf 118760746303624)) (node (lf 132507057873069) (lf 891797948437413910) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1237015) (lf 3408255) (lf 7969885249331675054128) (lf 1237015)) (node (lf 134702591025317) (lf 8855247889082935050268) (lf 134702591025317) (lf 134702591025317)) (node (lf 1098997070428668052) (lf 8265006136212335362102) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 132507124990128) (lf 1098975076504469552) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1302685) (lf 107214062026798) (lf 1302685) (lf 1302685)) (node (lf 1564861) (lf 9297978755151535980574) (lf 1564861) (lf 1564861)) (node (lf 1728667) (lf 8855446079352376918102) (lf 1728667) (lf 1728667)) (node (lf 1024123) (lf 1130538760896692312) (lf 1024123) (lf 1024123)))) (node (node (node (lf 9463472261) (lf 3211559) (lf 9076536752677232869390) (lf 9463472261)) (node (lf 59926672416781) (lf 1080963977066709046) (lf 59926672416781) (lf 59926672416781)) (node (lf 11953940561512599404548) (lf 1144046258022760560) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15906676901) (lf 1130500273023090702) (lf 15906676901) (lf 15906676901))) (node (node (lf 112711552966797) (lf 3440987) (lf 7969741127546529169444) (lf 112711552966797)) (node (lf 11879702697) (lf 1135030259721961539) (lf 11879702697) (lf 11879702697)) (node (lf 130306960629957) (lf 7896125293534955274286) (lf 130306960629957) (lf 130306960629957)) (node (lf 8855504637150434525356) (lf 882795697320525860) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 963857191810515078) (lf 864776894858919964) (lf 1062950674377801784) (lf 963857191810515078)) (node (lf 65424767508503) (lf 9371810766343270563868) (lf 65424767508503) (lf 65424767508503)) (node (lf 122610110881991) (lf 9371909859828724056118) (lf 122610110881991) (lf 122610110881991)) (node (lf 1675407238955302964) (lf 1130534360702631992) (lf 1675407238955302964) (lf 1675407238955302964))) (node (node (lf 1466531) (lf 131954482937968) (lf 1466531) (lf 1466531)) (node (lf 1548349) (lf 8265105202209998159902) (lf 1548349) (lf 1548349)) (node (lf 2072797) (lf 698139315229851656) (lf 2072797) (lf 2072797)) (node (lf 2089087) (lf 1108016360619688046) (lf 2089087) (lf 2089087)))) (node (node (node (lf 2617368583) (lf 3391797) (lf 6125057705276382412822) (lf 2617368583)) (node (lf 130303739076749) (lf 1008911880586788928) (lf 130303739076749) (lf 130303739076749)) (node (lf 127008023060679) (lf 7896071249239915102252) (lf 127008023060679) (lf 127008023060679)) (node (lf 16040911047) (lf 1107970730014720014) (lf 16040911047) (lf 16040911047))) (node (node (lf 10671480971) (lf 3228009) (lf 882795692287361060) (lf 10671480971)) (node (lf 1466419) (lf 7379409283991684235292) (lf 1466419) (lf 1466419)) (node (lf 130855441318030) (lf 8264961099116549947444) (lf 130855441318030) (lf 130855441318030)) (node (lf 140203907735727) (lf 1130511269750145062) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1261056275651919880) (lf 1134992876326379548) (lf 1108015258624950352) (lf 1261056275651919880)) (node (lf 135801968320663) (lf 8855446047466539712540) (lf 135801968320663) (lf 135801968320663)) (node (lf 5973401673) (lf 9298077853035035983936) (lf 5973401673) (lf 5973401673)) (node (lf 2023543) (lf 1130537660042870852) (lf 2023543) (lf 2023543))) (node (node (lf 8412526040113757855906) (lf 1008913530458210348) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 12685058205) (lf 1135001675372658732) (lf 12685058205) (lf 12685058205)) (node (lf 17114587351) (lf 137997836746760) (lf 17114587351) (lf 17114587351)) (node (lf 8389402689) (lf 7305793433487435923464) (lf 8389402689) (lf 8389402689))))) (node (node (node (node (lf 90119) (lf 3162383) (lf 6493992581253686394892) (lf 90119)) (node (lf 101716168335525) (lf 1135002774548742190) (lf 101716168335525) (lf 101716168335525)) (node (lf 17114341567) (lf 1135007172930797622) (lf 17114341567) (lf 17114341567)) (node (lf 1892581) (lf 792718755963994124) (lf 1892581) (lf 1892581))) (node (node (lf 13490004103) (lf 3178821) (lf 8707655918795945803798) (lf 13490004103)) (node (lf 91277957943850287122169870) (lf 1080973874818842696) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 57729259970569) (lf 9371954890327439704108) (lf 57729259970569) (lf 57729259970569)) (node (lf 68726792478797) (lf 1071941933398343700) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 14161207443) (lf 3342711) (lf 1098968476817358884) (lf 14161207443)) (node (lf 64325255864341) (lf 8264916049926136627228) (lf 64325255864341) (lf 64325255864341)) (node (lf 14832836805) (lf 8265105214304626065460) (lf 14832836805) (lf 14832836805)) (node (lf 7584194665) (lf 1130511270421233712) (lf 7584194665) (lf 7584194665))) (node (node (lf 12684861589) (lf 1008913529518686238) (lf 12684861589) (lf 12684861589)) (node (lf 12416622761) (lf 9297942726354516951070) (lf 12416622761) (lf 12416622761)) (node (lf 104576584825608356753915930) (lf 9298239987019668127816) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 140204310192311) (lf 138004547862608) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 7158066364012550996100) (lf 3408159) (lf 6789077437138304417806) (lf 7158066364012550996100)) (node (lf 3154485291) (lf 1135006070465912884) (lf 3154485291) (lf 3154485291)) (node (lf 581699) (lf 1008918477992099916) (lf 581699) (lf 581699)) (node (lf 7315726437) (lf 1130534357749841932) (lf 7315726437) (lf 7315726437))) (node (node (lf 42334217805837) (lf 3178833) (lf 1062931982679932950) (lf 42334217805837)) (node (lf 35737416622125) (lf 1008923970718318659) (lf 35737416622125) (lf 35737416622125)) (node (lf 1925323) (lf 9297978763947629002798) (lf 1925323) (lf 1925323)) (node (lf 139104396091621) (lf 1130522263792844822) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 5838725143) (lf 3178881) (lf 1062946276331094064) (lf 5838725143)) (node (lf 134702322458773) (lf 7527091322972686172188) (lf 134702322458773) (lf 134702322458773)) (node (lf 65426915254343) (lf 8265042165009354391606) (lf 65426915254343) (lf 65426915254343)) (node (lf 16175169712) (lf 882806692436803640) (lf 16175169712) (lf 16175169712))) (node (node (lf 1843359) (lf 107215269986368) (lf 1843359) (lf 1843359)) (node (lf 2056381) (lf 7896071241543333707806) (lf 2056381) (lf 2056381)) (node (lf 1810525) (lf 9372026971011221946454) (lf 1810525) (lf 1810525)) (node (lf 2056435) (lf 138004682096744) (lf 2056435) (lf 2056435)))) (node (node (node (lf 10000375941) (lf 3326247) (lf 6789077440436839301140) (lf 10000375941)) (node (lf 90673421184014633310388236) (lf 1135007169977540662) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 13490495621) (lf 9297942734051098345516) (lf 13490495621) (lf 13490495621)) (node (lf 1099008066820014244) (lf 891797947900542990) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 25840603750407) (lf 3375457) (lf 7231916400593078714404) (lf 25840603750407)) (node (lf 16174686383) (lf 1144037463741677664) (lf 16174686383) (lf 16174686383)) (node (lf 1062962225558880396) (lf 9371864819434403758126) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1957999) (lf 137999715794980) (lf 1957999) (lf 1957999))) (node (node (lf 7896026205551422750854) (lf 900805692213452828) (lf 891820485338775620) (lf 7896026205551422750854)) (node (lf 93694038668630720082395158) (lf 8855337961075482624028) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 135804116164807) (lf 9298239977124063477814) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980549875) (lf 1130512371275055172) (lf 16980549875) (lf 16980549875))) (node (node (lf 10773348927598900822020) (lf 139651064332414) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 8389140541) (lf 8855446048566051340318) (lf 8389140541) (lf 8389140541)) (node (lf 16980353181) (lf 738675560167014408) (lf 16980353181) (lf 16980353181)) (node (lf 1148555360443678910) (lf 7305586267904576503816) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 4765048839) (lf 3408183) (lf 7305649325995941199894) (lf 4765048839)) (node (lf 8707709976289488486540) (lf 1080969471201927232) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1646665) (lf 9371810775139363586092) (lf 1646665) (lf 1646665)) (node (lf 15503777959) (lf 747682760227078164) (lf 15503777959) (lf 15503777959))) (node (node (lf 11745353871) (lf 3195245) (lf 9076680879959936892964) (lf 11745353871)) (node (lf 7717969971) (lf 9297870667660967264284) (lf 7717969971) (lf 7717969971)) (node (lf 53331750395977) (lf 7379562419573154644020) (lf 53331750395977) (lf 53331750395977)) (node (lf 16040943791) (lf 137999850012710) (lf 16040943791) (lf 16040943791))) (node (node (lf 1261056277933621256) (lf 1144021518205829148) (lf 9076897092324469669996) (lf 1261056277933621256)) (node (lf 9076626847213796245654) (lf 9372026939125384740892) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14564384969) (lf 9298122889031309770816) (lf 14564384969) (lf 14564384969)) (node (lf 13798732086116386390102) (lf 138001997496390) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 1368103) (lf 1135001672419401772) (lf 1368103) (lf 1368103)) (node (lf 16980091037) (lf 918829992770109486) (lf 16980091037) (lf 16980091037)) (node (lf 17114587295) (lf 137997836943368) (lf 17114587295) (lf 17114587295)) (node (lf 3187075) (lf 7969885227341442498568) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1204357) (lf 3326223) (lf 738667310071709708) (lf 1204357)) (node (lf 101716168335497) (lf 819754099167117364) (lf 101716168335497) (lf 101716168335497)) (node (lf 12819226783) (lf 963875884648546368) (lf 12819226783) (lf 12819226783)) (node (lf 1876131) (lf 882790748511567884) (lf 1876131) (lf 1876131))) (node (node (lf 13490266249) (lf 3293509) (lf 828744801788035094) (lf 13490266249)) (node (lf 97318524477583) (lf 1144024267454660680) (lf 97318524477583) (lf 97318524477583)) (node (lf 57730333745161) (lf 7084360467899201519662) (lf 57730333745161) (lf 57730333745161)) (node (lf 59930162339885) (lf 738675561106538518) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 3557007381) (lf 3375485) (lf 8707691956389057855526) (lf 3557007381)) (node (lf 93091568025198314593337364) (lf 7379481341585722294300) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16443449493) (lf 8855446060660679245876) (lf 16443449493) (lf 16443449493)) (node (lf 7584194609) (lf 138000521101360) (lf 7584194609) (lf 7584194609))) (node (node (lf 10551816850382935736334) (lf 1134993975838007326) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 499755) (lf 8264952079822667284510) (lf 499755) (lf 499755)) (node (lf 2056413) (lf 9298122895628379537484) (lf 2056413) (lf 2056413)) (node (lf 16577667257) (lf 138005219033168) (lf 16577667257) (lf 16577667257)))) (node (node (node (lf 2483101701) (lf 3522847) (lf 7231862345302922264590) (lf 2483101701)) (node (lf 11745452171) (lf 864791194952532022) (lf 11745452171) (lf 11745452171)) (node (lf 1630403) (lf 1008923975550238806) (lf 1630403) (lf 1630403)) (node (lf 7852630117) (lf 1130538755796418572) (lf 7852630117) (lf 7852630117))) (node (node (lf 13758472331) (lf 3359063) (lf 1062931982680129558) (lf 13758472331)) (node (lf 1369155862660497452) (lf 1135024764781297750) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 44535388872717) (lf 8265006131814288850990) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104396091565) (lf 1130533258909286422) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 84023517546408279781031942) (lf 92369916755996) (lf 1098975073887125552) (lf 84023517546408279781031942)) (node (lf 9002839869819446395028) (lf 9297978754052024352796) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 65426780905495) (lf 7896125297933001785398) (lf 65426780905495) (lf 65426780905495)) (node (lf 16443662547) (lf 101165472284728) (lf 16443662547) (lf 16443662547))) (node (node (lf 1843393) (lf 112161461657676) (lf 1843393) (lf 1843393)) (node (lf 2056383) (lf 9371810767442782191646) (lf 2056383) (lf 2056383)) (node (lf 8389369933) (lf 9372081019704308629600) (lf 8389369933) (lf 8389369933)) (node (lf 114852565098911132447113276) (lf 138005219033192) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 13221666949) (lf 3359023) (lf 7305649324896429572116) (lf 13221666949)) (node (lf 130304007577771) (lf 1144021519950659638) (lf 130304007577771) (lf 130304007577771)) (node (lf 1630279) (lf 8264952087519248678956) (lf 1630279) (lf 1630279)) (node (lf 7047274567) (lf 972862741193359374) (lf 7047274567) (lf 7047274567))) (node (node (lf 1215997190170861574) (lf 3514795) (lf 792723701350400036) (lf 1215997190170861574)) (node (lf 12953460909) (lf 1144046257687216240) (lf 12953460909) (lf 12953460909)) (node (lf 16040681671) (lf 8855446057362144362542) (lf 16040681671) (lf 16040681671)) (node (lf 13503521126143666995246) (lf 90168208719908) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 3825393673) (lf 963856087936163868) (lf 9076861041537218084932) (lf 3825393673)) (node (lf 101717107957927) (lf 8265060165114212745244) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798002144061571270) (lf 7896107289032050409536) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16980549813) (lf 1130522266879852612) (lf 16980549813) (lf 16980549813))) (node (node (lf 125905692598437) (lf 864785690951942188) (lf 125905692598437) (lf 125905692598437)) (node (lf 4094009373) (lf 9372026940224896368670) (lf 4094009373) (lf 4094009373)) (node (lf 6510338079) (lf 1130500272620437512) (lf 6510338079) (lf 6510338079)) (node (lf 8523849841) (lf 7231916385199915925512) (lf 8523849841) (lf 8523849841)))) (node (node (node (lf 13355786375) (lf 3359035) (lf 8707601875600417259542) (lf 13355786375)) (node (lf 26941189349415) (lf 1135014321366990912) (lf 26941189349415) (lf 26941189349415)) (node (lf 40136939708425) (lf 8855337969871575646252) (lf 40136939708425) (lf 40136939708425)) (node (lf 13282160193960349040712) (lf 1130504671472320532) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1171593) (lf 3244399) (lf 8707755005684329529380) (lf 1171593)) (node (lf 16308936883) (lf 918826693429919772) (lf 16308936883) (lf 16308936883)) (node (lf 1513262256791060552) (lf 8855301945472603127860) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 17114718383) (lf 137999850209318) (lf 17114718383) (lf 17114718383))) (node (node (lf 1286299) (lf 810737553727979550) (lf 1286299) (lf 1286299)) (node (lf 35737953558581) (lf 1008898686111711262) (lf 35737953558581) (lf 35737953558581)) (node (lf 14564384969) (lf 9371954901322555981888) (lf 14564384969) (lf 14564384969)) (node (lf 16577880279) (lf 1062958374113345606) (lf 16577880279) (lf 16577880279))) (node (node (lf 10847144907794593103878) (lf 1144021519279570988) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 4362592303) (lf 1135002774884286510) (lf 4362592303) (lf 4362592303)) (node (lf 6510288977) (lf 1130534357481406472) (lf 6510288977) (lf 6510288977)) (node (lf 3318163) (lf 1062924286098538504) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1204359) (lf 3490073) (lf 882782498147827724) (lf 1204359)) (node (lf 101716705222793) (lf 963877534721294388) (lf 101716705222793) (lf 101716705222793)) (node (lf 4362543153) (lf 1144019869743693888) (lf 4362543153) (lf 4362543153)) (node (lf 1892515) (lf 85221547048972) (lf 1892515) (lf 1892515))) (node (node (lf 9597722763) (lf 3227975) (lf 9076626829067826954262) (lf 9597722763)) (node (lf 131404458746023) (lf 1008918473160097859) (lf 131404458746023) (lf 131404458746023)) (node (lf 119310502109321) (lf 9297969756748374245422) (lf 119310502109321) (lf 119310502109321)) (node (lf 110016382146554406048989228) (lf 1130500273559961622) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 99516339626117) (lf 3506557) (lf 7305793455477668479024) (lf 99516339626117)) (node (lf 99517816152213) (lf 9371729701549977747484) (lf 99517816152213) (lf 99517816152213)) (node (lf 16443285653) (lf 9372026952319524274228) (lf 16443285653) (lf 16443285653)) (node (lf 62129454063665) (lf 138000521297968) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10671546511) (lf 1144021518340046878) (lf 10671546511) (lf 10671546511)) (node (lf 417835) (lf 7084369466302363254814) (lf 417835) (lf 417835)) (node (lf 2056415) (lf 9371954907919625748556) (lf 2056415) (lf 2056415)) (node (lf 135256306548920) (lf 1130533263338471512) (lf 135256306548920) (lf 135256306548920)))) (node (node (node (lf 4630618117) (lf 3260709) (lf 738668411193950222) (lf 4630618117)) (node (lf 26941055131685) (lf 963877534855512118) (lf 26941055131685) (lf 26941055131685)) (node (lf 11953940561512800755778) (lf 1080987067146436704) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 7852564517) (lf 1130493675953225742) (lf 7852564517) (lf 7852564517))) (node (node (lf 11611119757) (lf 3539287) (lf 6494001601647080685604) (lf 11611119757)) (node (lf 106114751783085) (lf 1080987066810892384) (lf 106114751783085) (lf 106114751783085)) (node (lf 100344827885064449117683724) (lf 8265042160611307880494) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 130307497500845) (lf 1130538756467507222) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 118208171532423) (lf 810733699330375708) (lf 8707746009480191049784) (lf 118208171532423)) (node (lf 31339772796967) (lf 7896071240443822080028) (lf 31339772796967) (lf 31339772796967)) (node (lf 103367511432038939215052822) (lf 9371864823832450269238) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2007157) (lf 138001058168888) (lf 2007157) (lf 2007157))) (node (node (lf 417827) (lf 123156577935456) (lf 417827) (lf 417827)) (node (lf 1400987) (lf 9371846796239801221150) (lf 1400987) (lf 1400987)) (node (lf 15101305037) (lf 698134917183275016) (lf 15101305037) (lf 15101305037)) (node (lf 1139548161054703804) (lf 1130537662727225452) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1543577607) (lf 3178801) (lf 792714905257377812) (lf 1543577607)) (node (lf 130304812916909) (lf 918839882200670272) (lf 130304812916909) (lf 130304812916909)) (node (lf 98531217821732469624815622) (lf 7084369473998944649260) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7986798663) (lf 1062934733740933134) (lf 7986798663) (lf 7986798663))) (node (node (lf 11745353871) (lf 3309923) (lf 828752496758816804) (lf 11745353871)) (node (lf 132504104607913) (lf 1144052852273938499) (lf 132504104607913) (lf 132504104607913)) (node (lf 16040648847) (lf 9372026949020989390894) (lf 16040648847) (lf 16040648847)) (node (lf 140203907735783) (lf 792724804284579878) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 5972860937) (lf 1080953531236483100) (lf 9076861042636729712710) (lf 5972860937)) (node (lf 135802102669479) (lf 8265105201110486532124) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076798002144061472918) (lf 9371846814931498893376) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16980549861) (lf 1130533261996294212) (lf 16980549861) (lf 16980549861))) (node (node (lf 99517413499013) (lf 918841537910636588) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953559213) (lf 918828893258481708) (lf 12953559213) (lf 12953559213)) (node (lf 15101321431) (lf 1130511267736879112) (lf 15101321431) (lf 15101321431)) (node (lf 8523751489) (lf 7231952413996934955016) (lf 8523751489) (lf 8523751489)))) (node (node (node (lf 11208417415) (lf 3522875) (lf 6789149499130388987926) (lf 11208417415)) (node (lf 34637904994319) (lf 918844286085726280) (lf 34637904994319) (lf 34637904994319)) (node (lf 57730333745223) (lf 8855355984270085161004) (lf 57730333745223) (lf 57730333745223)) (node (lf 7449976939) (lf 1130512368053829652) (lf 7449976939) (lf 7449976939))) (node (node (lf 11879424137) (lf 3178869) (lf 972867685371740196) (lf 11879424137)) (node (lf 1482805) (lf 1144006674798854172) (lf 1482805) (lf 1482805)) (node (lf 1761491) (lf 8265042163909842763828) (lf 1761491) (lf 1761491)) (node (lf 62129856946257) (lf 1130534359494672422) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1286173) (lf 878307491057238046) (lf 1286173) (lf 1286173)) (node (lf 106115288719541) (lf 6641602572536254922782) (lf 106115288719541) (lf 106115288719541)) (node (lf 15101272265) (lf 8855355999663247949896) (lf 15101272265) (lf 15101272265)) (node (lf 17114783927) (lf 1130537660177088582) (lf 17114783927) (lf 17114783927))) (node (node (lf 127005338443943) (lf 864786790463569966) (lf 127005338443943) (lf 127005338443943)) (node (lf 4228309023) (lf 1008905283852566580) (lf 4228309023) (lf 4228309023)) (node (lf 843877) (lf 1130538755527983112) (lf 843877) (lf 843877)) (node (lf 3514795) (lf 7231790286609372577804) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 90117) (lf 3326217) (lf 7969669056758351577100) (lf 90117)) (node (lf 8486322021408760414342) (lf 1008901980485607470) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12953575607) (lf 900819992307105846) (lf 12953575607) (lf 12953575607)) (node (lf 843811) (lf 738675560435449868) (lf 843811) (lf 843811))) (node (node (lf 4899020807) (lf 3506497) (lf 792716003158392854) (lf 4899020807)) (node (lf 61026049777679) (lf 1008916280780783688) (lf 61026049777679) (lf 61026049777679)) (node (lf 44535120437257) (lf 9371909854331165917228) (lf 44535120437257) (lf 44535120437257)) (node (lf 9224444023324234301610) (lf 137998642249748) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1543675923) (lf 3162487) (lf 1107975676206120996) (lf 1543675923)) (node (lf 64324987412501) (lf 7379472334386467536924) (lf 64324987412501) (lf 64324987412501)) (node (lf 16309182611) (lf 8855355988668131672116) (lf 16309182611) (lf 16309182611)) (node (lf 7584211025) (lf 828759098861748272) (lf 7584211025) (lf 7584211025))) (node (node (lf 10478164998020038606860) (lf 963857187447791646) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12416639145) (lf 9371720695450234617886) (lf 12416639145) (lf 12416639145)) (node (lf 761883) (lf 8855446071655795523656) (lf 761883) (lf 761883)) (node (lf 140204310421687) (lf 10402725968) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 1597579) (lf 3490077) (lf 9076861010750892507148) (lf 1597579)) (node (lf 828759099802173576) (lf 1080962874132160564) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 12953559217) (lf 1135017068535447624) (lf 12953559217) (lf 12953559217)) (node (lf 1990819) (lf 1062934733606715404) (lf 1990819) (lf 1990819))) (node (node (lf 24740957888523) (lf 3391821) (lf 8707754997987748134934) (lf 24740957888523)) (node (lf 8781505959783715651726) (lf 1144026463994478659) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 118760746287240) (lf 7896026214343152943150) (lf 118760746287240) (lf 118760746287240)) (node (lf 139104127639757) (lf 1130512368188047382) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 2080563219) (lf 3441023) (lf 891809490222497840) (lf 2080563219)) (node (lf 134702591025301) (lf 9297969746852769595420) (lf 134702591025301) (lf 134702591025301)) (node (lf 1098999269451923604) (lf 8855301946572114755638) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 132507124990128) (lf 1130537658700693552) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 12953313437) (lf 98967322124340) (lf 12953313437) (lf 12953313437)) (node (lf 1548467) (lf 9371765731446508404766) (lf 1548467) (lf 1548467)) (node (lf 2056395) (lf 9298167937122211463254) (lf 2056395) (lf 2056395)) (node (lf 1040507) (lf 129752774836328) (lf 1040507) (lf 1040507)))) (node (node (node (lf 10000343173) (lf 3227943) (lf 6789194530728616263694) (lf 10000343173)) (node (lf 59926403915789) (lf 1080963973643788342) (lf 59926403915789) (lf 59926403915789)) (node (lf 13758963909) (lf 1144052855092527228) (lf 13758963909) (lf 13758963909)) (node (lf 16443547845) (lf 1130504671069667342) (lf 16443547845) (lf 16443547845))) (node (node (lf 7527046286980775231620) (lf 3490139) (lf 747687705076613156) (lf 7527046286980775231620)) (node (lf 132503030849705) (lf 1135030264486920288) (lf 132503030849705) (lf 132503030849705)) (node (lf 130305886822541) (lf 8265060175009817395246) (lf 130305886822541) (lf 130305886822541)) (node (lf 9298240007368015970476) (lf 891802896575283236) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 963870386419851410) (lf 878307490923020316) (lf 9076861034940148318264) (lf 963870386419851410)) (node (lf 30239992635415) (lf 7527172387765978988572) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804250415303) (lf 8855446061760190873654) (lf 135804250415303) (lf 135804250415303)) (node (lf 16980549875) (lf 1130537659237564472) (lf 16980549875) (lf 16980549875))) (node (node (lf 1351717) (lf 138549740724348) (lf 1351717) (lf 1351717)) (node (lf 4362575925) (lf 8855401012569777553438) (lf 4362575925) (lf 4362575925)) (node (lf 1810589) (lf 1130484879457419272) (lf 1810589) (lf 1810589)) (node (lf 8523800687) (lf 1130538762373087342) (lf 8523800687) (lf 8523800687)))) (node (node (node (lf 4764852231) (lf 3424565) (lf 6493992586751244533782) (lf 4764852231)) (node (lf 6936768500368374268044) (lf 1008911876090257472) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15503909063) (lf 8265006130714777223212) (lf 15503909063) (lf 15503909063)) (node (lf 16040911015) (lf 1130538755930636302) (lf 16040911015) (lf 16040911015))) (node (node (lf 11745222795) (lf 3260777) (lf 7969876235535350530084) (lf 11745222795)) (node (lf 3691421747) (lf 7526983236581629083676) (lf 3691421747) (lf 3691421747)) (node (lf 130856783528078) (lf 8855256909476329340980) (lf 130856783528078) (lf 130856783528078)) (node (lf 16175194287) (lf 891803996086911014) (lf 16175194287) (lf 16175194287))) (node (node (lf 1261056277933637652) (lf 1135014318951071772) (lf 9076861052532334362712) (lf 1261056277933637652)) (node (lf 7010591510958326464662) (lf 9298167905236374257692) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510288969) (lf 9371864829330008408128) (lf 6510288969) (lf 6510288969)) (node (lf 69826975260727) (lf 1107993270875504708) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 8412490009117514285188) (lf 1080958479508570156) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 16980091061) (lf 810743601713020974) (lf 16980091061) (lf 16980091061)) (node (lf 14967038111) (lf 972862740790706184) (lf 14967038111) (lf 14967038111)) (node (lf 7584096321) (lf 882780299124572168) (lf 7584096321) (lf 7584096321))))) (node (node (node (node (lf 548871) (lf 3211535) (lf 6789140486433576091660) (lf 548871)) (node (lf 92919941079177) (lf 1135002771931029550) (lf 92919941079177) (lf 92919941079177)) (node (lf 12819292335) (lf 1144014372185554998) (lf 12819292335) (lf 12819292335)) (node (lf 1925349) (lf 1130500272888872972) (lf 1925349) (lf 1925349))) (node (node (lf 11342520453) (lf 3195205) (lf 8781442895090918227990) (lf 11342520453)) (node (lf 97318524510375) (lf 1135017068199903304) (lf 97318524510375) (lf 97318524510375)) (node (lf 57730333810761) (lf 9298239971626505338924) (lf 57730333810761) (lf 57730333810761)) (node (lf 68727060930637) (lf 1130534358286712852) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 7748434236364146507923) (lf 3449251) (lf 1107975676206317604) (lf 7748434236364146507923)) (node (lf 64324987297813) (lf 8855211860285916020764) (lf 64324987297813) (lf 64324987297813)) (node (lf 14832836757) (lf 8855401024664405458996) (lf 14832836757) (lf 14832836757)) (node (lf 62129722695761) (lf 891809493645049904) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14832345237) (lf 1080950779504255006) (lf 14832345237) (lf 14832345237)) (node (lf 12953526441) (lf 9371729702649489375262) (lf 12953526441) (lf 12953526441)) (node (lf 1827037) (lf 9372026963314640552008) (lf 1827037) (lf 1827037)) (node (lf 9372058511608756486326) (lf 130852286480464) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 1089541) (lf 3440927) (lf 6125057700878335901710) (lf 1089541)) (node (lf 11745468587) (lf 1135014320561684532) (lf 11745468587) (lf 11745468587)) (node (lf 614467) (lf 1080976072030158924) (lf 614467) (lf 614467)) (node (lf 7852597349) (lf 1098963530625744908) (lf 7852597349) (lf 7852597349))) (node (node (lf 9887652997285959254020) (lf 3211601) (lf 1071939182068891670) (lf 9887652997285959254020)) (node (lf 62125695688749) (lf 1008923977362178134) (lf 62125695688749) (lf 62125695688749)) (node (lf 1663115) (lf 9371765740242601426990) (lf 1663115) (lf 1663115)) (node (lf 132507057823949) (lf 85222218334230) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 5838921751) (lf 3211649) (lf 1107982273275887664) (lf 5838921751)) (node (lf 6936804533563976614036) (lf 7896026204447548293148) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 48934106488855) (lf 8855337975369133785142) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986913395) (lf 1130511270958104632) (lf 7986913395) (lf 7986913395))) (node (node (lf 15101075615) (lf 109962438402120) (lf 15101075615) (lf 15101075615)) (node (lf 1564851) (lf 8265006123018195828766) (lf 1564851) (lf 1564851)) (node (lf 6510321741) (lf 9372081014206750490710) (lf 6510321741) (lf 6510321741)) (node (lf 2056427) (lf 134150821412968) (lf 2056427) (lf 2056427)))) (node (node (node (lf 11074117765) (lf 3375405) (lf 7969669061156398088212) (lf 11074117765)) (node (lf 90673421238059478307651596) (lf 1135014320695902262) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 15369609413) (lf 9371729710346070769708) (lf 15369609413) (lf 15369609413)) (node (lf 1892455) (lf 1130512367651176462) (lf 1892455) (lf 1892455))) (node (node (lf 9961448981879698046982) (lf 3408225) (lf 7305703376888051138596) (lf 9961448981879698046982)) (node (lf 106114751766697) (lf 1135039058432458864) (lf 106114751766697) (lf 106114751766697)) (node (lf 1062970472097464460) (lf 8265105211006091182126) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 69826572574767) (lf 972867689868099620) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1543675913) (lf 900827138327379996) (lf 972885277557784644) (lf 1543675913)) (node (lf 93696104730989123407855654) (lf 9298059818845317169180) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 118211661586583) (lf 9372026953419035902006) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104664576181) (lf 107762542051396) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 88255274414894044026257412) (lf 783720904101576748) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 4094074925) (lf 9298167906335885885470) (lf 4094074925) (lf 4094074925)) (node (lf 1826911) (lf 747682759421771784) (lf 1826911) (lf 1826911)) (node (lf 1148555360443547838) (lf 8707538817509052563464) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 9597689991) (lf 3424567) (lf 738672807629848598) (lf 9597689991)) (node (lf 8707709974640019669132) (lf 1080971125838446656) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535120453701) (lf 7527172396562072010796) (lf 44535120453701) (lf 44535120453701)) (node (lf 1108016365720617126) (lf 1130494775867523092) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 9597722761) (lf 3244397) (lf 891802891542118436) (lf 9597722761)) (node (lf 92487031301390908245950482) (lf 9371657643955939688476) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 62127843418185) (lf 7527136372163099492404) (lf 62127843418185) (lf 62127843418185)) (node (lf 17114718439) (lf 972868789379727398) (lf 17114718439) (lf 17114718439))) (node (node (lf 1269787) (lf 92369916772382) (lf 1269787) (lf 1269787)) (node (lf 9076653869361651826838) (lf 9372080982320913285148) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1777879) (lf 9371909865326282195008) (lf 1777879) (lf 1777879)) (node (lf 13798732086116386390070) (lf 1130522267014070342) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 30239724199943) (lf 1135014320024813612) (lf 30239724199943) (lf 30239724199943)) (node (lf 9298023808193998979228) (lf 963865989043896366) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1843297) (lf 1062934733338279944) (lf 1843297) (lf 1843297)) (node (lf 3195139) (lf 891787499989942280) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1335429) (lf 3277079) (lf 7969732107153134878732) (lf 1335429)) (node (lf 101716705222821) (lf 864790095440904244) (lf 101716705222821) (lf 101716705222821)) (node (lf 17114325167) (lf 1008911880922333248) (lf 17114325167) (lf 17114325167)) (node (lf 1925351) (lf 1130511268005314572) (lf 1925351) (lf 1925351))) (node (node (lf 900812293645844612) (lf 3342661) (lf 8707691947592964833302) (lf 900812293645844612)) (node (lf 131403519221927) (lf 1144024269602144328) (lf 131403519221927) (lf 131403519221927)) (node (lf 119310502125765) (lf 7527082325669036064814) (lf 119310502125765) (lf 119310502125765)) (node (lf 68726792233005) (lf 747682760361295894) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 99516339626131) (lf 3391869) (lf 972868784883367974) (lf 99516339626131)) (node (lf 93091568025198314593222676) (lf 8264925057125391384604) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16443482309) (lf 9298167918430513791028) (lf 16443482309) (lf 16443482309)) (node (lf 62129722499121) (lf 972874286937866288) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10551960965571011592206) (lf 1135014319085289502) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 516139) (lf 8855247890182446678046) (lf 516139) (lf 516139)) (node (lf 1810587) (lf 9371909871923351961676) (lf 1810587) (lf 1810587)) (node (lf 16443449529) (lf 118757658525784) (lf 16443449529) (lf 16443449529)))) (node (node (node (lf 4630585349) (lf 3178789) (lf 7305649321597894688782) (lf 4630585349)) (node (lf 15772016811) (lf 864791188510081078) (lf 15772016811) (lf 15772016811)) (node (lf 1663171) (lf 1080981569588297814) (lf 1663171) (lf 1663171)) (node (lf 7315693637) (lf 698140415144149006) (lf 7315693637) (lf 7315693637))) (node (node (lf 10537246853) (lf 3408215) (lf 1071939182069088278) (lf 10537246853)) (node (lf 1369155863667154990) (lf 1135024762163740739) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 59928820162573) (lf 8855301942174068244526) (lf 59928820162573) (lf 59928820162573)) (node (lf 132507057627309) (lf 1071941933532561430) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 100615985488019) (lf 92369446264860) (lf 9076861030542101807152) (lf 100615985488019)) (node (lf 9002857884217955877012) (lf 9371765730346996776988) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103367511432038939215151174) (lf 8265060179407863906358) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577880275) (lf 138001057972280) (lf 16577880275) (lf 16577880275))) (node (node (lf 123158188507292) (lf 112163273637964) (lf 123158188507292) (lf 123158188507292)) (node (lf 1466539) (lf 8265042151815214858270) (lf 1466539) (lf 1466539)) (node (lf 6241755165) (lf 9372081028500401651824) (lf 6241755165) (lf 6241755165)) (node (lf 139104664527069) (lf 1071986464089030764) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 13221798021) (lf 3408175) (lf 738671708118220820) (lf 13221798021)) (node (lf 130303739125925) (lf 900825489529700416) (lf 130303739125925) (lf 130303739125925)) (node (lf 12027736550504451858498) (lf 8855247897879028072492) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7047274535) (lf 1130522263255973902) (lf 7047274535) (lf 7047274535))) (node (node (lf 10671480971) (lf 3539297) (lf 8781442902787499622436) (lf 10671480971)) (node (lf 132504104607917) (lf 1144046255204073539) (lf 132504104607917) (lf 132504104607917)) (node (lf 13624729743) (lf 9298167915131978907694) (lf 13624729743) (lf 13624729743)) (node (lf 140203907735787) (lf 1062939682415673380) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 5972877321) (lf 1008895937198424092) (lf 972886377069412422) (lf 5972877321)) (node (lf 101717107957911) (lf 8855355975473992138780) (lf 101717107957911) (lf 101717107957911)) (node (lf 8191327264458147414166) (lf 8265042170506912530496) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2007269) (lf 107762542248004) (lf 2007269) (lf 2007269))) (node (node (lf 99517145063557) (lf 900814494413422636) (lf 99517145063557) (lf 99517145063557)) (node (lf 8389107757) (lf 9372080983420424912926) (lf 8389107757) (lf 8389107757)) (node (lf 8523604055) (lf 828747552714588168) (lf 8523604055) (lf 8523604055)) (node (lf 8523849825) (lf 7305703361494888349704) (lf 8523849825) (lf 8523849825)))) (node (node (node (lf 10134610055) (lf 3391803) (lf 8781388851895389683734) (lf 10134610055)) (node (lf 26941189349391) (lf 1144019869408149568) (lf 26941189349391) (lf 26941189349391)) (node (lf 48933703852103) (lf 9298059827641410191404) (lf 48933703852103) (lf 48933703852103)) (node (lf 1621353597059760200) (lf 882790749048438804) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 11879440521) (lf 3285391) (lf 8781541981979301953572) (lf 11879440521)) (node (lf 12282388627) (lf 1008898685977493532) (lf 12282388627) (lf 12282388627)) (node (lf 1513271052884082760) (lf 9298023803242437673012) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 9372026984762366017710) (lf 1062940781927301158) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1302683) (lf 819741998096760862) (lf 1302683) (lf 1302683)) (node (lf 3825655861) (lf 1080956280149770270) (lf 3825655861) (lf 3825655861)) (node (lf 15101272265) (lf 9298239982621621616704) (lf 15101272265) (lf 15101272265)) (node (lf 16577880247) (lf 1130533262130511942) (lf 16577880247) (lf 16577880247))) (node (node (lf 10847144912192639614982) (lf 819750794189783086) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 4362592287) (lf 1144009974139043886) (lf 4362592287) (lf 4362592287)) (node (lf 12986944728738600517712) (lf 1098963530357309448) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3326211) (lf 972852293282758664) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1335431) (lf 3375389) (lf 891789697402585100) (lf 1335431)) (node (lf 6789194545579406164104) (lf 1008905283517022260) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 11806208975238779568176) (lf 918844286421270600) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1990891) (lf 137998105182220) (lf 1990891) (lf 1990891))) (node (node (lf 11476770955) (lf 3260743) (lf 882787995705966614) (lf 11476770955)) (node (lf 131403384938639) (lf 1008918479804039244) (lf 131403384938639) (lf 131403384938639)) (node (lf 118760746303684) (lf 9371756733043346669614) (lf 118760746303684) (lf 118760746303684)) (node (lf 110016824881924623227781164) (lf 1130504671606538262) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 10537312389) (lf 3539325) (lf 882802289357127728) (lf 10537312389)) (node (lf 103916265447589) (lf 7084360458003596869660) (lf 103916265447589) (lf 103916265447589)) (node (lf 1098999269854691524) (lf 9372080995515052818484) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 7583965233) (lf 1062946279485440048) (lf 7583965233) (lf 7583965233))) (node (node (lf 12819095703) (lf 94569275613228) (lf 12819095703) (lf 12819095703)) (node (lf 417819) (lf 7527091324072197799966) (lf 417819) (lf 417819)) (node (lf 1826971) (lf 9298239989218691383372) (lf 1826971) (lf 1826971)) (node (lf 135256306548920) (lf 1071975468972752984) (lf 135256306548920) (lf 135256306548920)))) (node (node (node (lf 2483200005) (lf 3309861) (lf 8707601871202370748430) (lf 2483200005)) (node (lf 24741897609229) (lf 1008906383028650038) (lf 24741897609229) (lf 24741897609229)) (node (lf 11953832472922519257092) (lf 1135030262674980960) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 6778560549) (lf 747682759824424974) (lf 6778560549) (lf 6778560549))) (node (node (lf 13758603405) (lf 3277145) (lf 7231871364596804927524) (lf 13758603405)) (node (lf 11879702701) (lf 1080987063388209219) (lf 11879702701) (lf 11879702701)) (node (lf 100344827939107644646129676) (lf 8855337970971087274030) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 139104127393965) (lf 747687708499165220) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 118209782210711) (lf 819740898585133084) (lf 891813888269008952) (lf 118209782210711)) (node (lf 65424767508531) (lf 8265006121918684200988) (lf 65424767508531) (lf 65424767508531)) (node (lf 103367511432038389123694614) (lf 8265105215404137693238) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 68727329415221) (lf 1062950677531951160) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1351843) (lf 123158389915744) (lf 1351843) (lf 1351843)) (node (lf 2056363) (lf 7896125284738862252062) (lf 2056363) (lf 2056363)) (node (lf 16980386013) (lf 1130480481410842632) (lf 16980386013) (lf 16980386013)) (node (lf 1139548161054572732) (lf 1108015261108060268) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 2617319431) (lf 3244337) (lf 8707655917696434176020) (lf 2617319431)) (node (lf 130304007577741) (lf 918841539252813888) (lf 130304007577741) (lf 130304007577741)) (node (lf 12027736550504384708614) (lf 8264961094718503436332) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7986798631) (lf 1130533258372415502) (lf 7986798631) (lf 7986798631))) (node (node (lf 1302671) (lf 3342691) (lf 7969822192339821985828) (lf 1302671)) (node (lf 16174686377) (lf 1144052856904466556) (lf 16174686377) (lf 16174686377)) (node (lf 16040845455) (lf 9372080992216517935150) (lf 16040845455) (lf 16040845455)) (node (lf 16175194343) (lf 1130500274633703462) (lf 16175194343) (lf 16175194343))) (node (node (lf 5973155861) (lf 1080949679992627228) (lf 118754235842640) (lf 5973155861)) (node (lf 135802102669463) (lf 8855401011470265925660) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076798001593970114710) (lf 7896125303430559924288) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104664461493) (lf 1071964473856475204) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 125906229502117) (lf 963864884029186092) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953559197) (lf 963864889532268588) (lf 12953559197) (lf 12953559197)) (node (lf 1843423) (lf 891797947497889800) (lf 1843423) (lf 1843423)) (node (lf 8523620417) (lf 7305739390291907379208) (lf 8523620417) (lf 8523620417)))) (node (node (node (lf 13355901063) (lf 3350935) (lf 7305658333195195957270) (lf 13355901063)) (node (lf 61026184060943) (lf 918844288233209928) (lf 61026184060943) (lf 61026184060943)) (node (lf 48933166964745) (lf 9371864818334892130348) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040960235) (lf 85222083919892) (lf 16040960235) (lf 16040960235))) (node (node (lf 1450125) (lf 3195253) (lf 90166933454884) (lf 1450125)) (node (lf 31339638579237) (lf 6420241642551826022428) (lf 31339638579237) (lf 31339638579237)) (node (lf 1990867) (lf 8855337974269622157364) (lf 1990867) (lf 1990867)) (node (lf 62129856946225) (lf 1098969578946330662) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 33537050976269) (lf 900809546275553310) (lf 33537050976269) (lf 33537050976269)) (node (lf 101717107974313) (lf 7527046288075924013086) (lf 101717107974313) (lf 101717107974313)) (node (lf 778333) (lf 8265105225299742343240) (lf 778333) (lf 778333)) (node (lf 16577781975) (lf 1107994370387132486) (lf 16577781975) (lf 16577781975))) (node (node (lf 127005875314855) (lf 900815593925050414) (lf 127005875314855) (lf 127005875314855)) (node (lf 8523341879) (lf 1080962877890625588) (lf 8523341879) (lf 8523341879)) (node (lf 876645) (lf 698136016963354636) (lf 876645) (lf 876645)) (node (lf 3547567) (lf 666609716033650700) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 155653) (lf 3195149) (lf 8707538819708075819020) (lf 155653)) (node (lf 8486322024707295297670) (lf 1008913530592428078) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12953575599) (lf 1008906383364194358) (lf 12953575599) (lf 12953575599)) (node (lf 942115) (lf 747682759690207244) (lf 942115) (lf 942115))) (node (node (lf 1188989884648439812) (lf 3522881) (lf 7969786155846221561878) (lf 1188989884648439812)) (node (lf 91276186993368266130636814) (lf 1080973872671359048) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 57730333745221) (lf 8855446056262632734764) (lf 57730333745221) (lf 57730333745221)) (node (lf 1941613) (lf 1062934734143586324) (lf 1941613) (lf 1941613))) (node (node (lf 10134659219) (lf 3252619) (lf 972867686445547556) (lf 10134659219)) (node (lf 31339638464533) (lf 7527046286976412385308) (lf 31339638464533) (lf 31339638464533)) (node (lf 16443400389) (lf 9298077846437966217268) (lf 16443400389) (lf 16443400389)) (node (lf 7584210993) (lf 1130504673351368752) (lf 7584210993) (lf 7584210993))) (node (node (lf 85837127663780156267462668) (lf 1008895937332641822) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 106115288703145) (lf 7379481342685233922078) (lf 106115288703145) (lf 106115288703145)) (node (lf 1007711) (lf 9298167929425630068808) (lf 1007711) (lf 1007711)) (node (lf 140204310323415) (lf 16845176912) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 1335443) (lf 3522845) (lf 6051198666989325418510) (lf 1335443)) (node (lf 828759099802157192) (lf 1080971125033140276) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 869299194305118384) (lf 1144024267790205000) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 8929278100447367282850) (lf 1130533258238197772) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 42333143932939) (lf 3457357) (lf 972859988790345750) (lf 42333143932939)) (node (lf 8781505959783715618958) (lf 1144026468625399884) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1679563) (lf 8264961095818015064110) (lf 1679563) (lf 1679563)) (node (lf 139104127639725) (lf 85222218137622) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 5838659603) (lf 3506559) (lf 972874282441506864) (lf 5838659603)) (node (lf 103915996881045) (lf 9371756723147742019612) (lf 103915996881045) (lf 103915996881045)) (node (lf 1098999269854576788) (lf 9298023804341949300790) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 132507124990128) (lf 1107982275759226928) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 15100797085) (lf 100066833752118) (lf 15100797085) (lf 15100797085)) (node (lf 1548459) (lf 7379562407478526738462) (lf 1548459) (lf 1548459)) (node (lf 1663131) (lf 9371954913417183887446) (lf 1663131) (lf 1663131)) (node (lf 2072827) (lf 138004547862632) (lf 2072827) (lf 2072827)))) (node (node (node (lf 11074084997) (lf 3260711) (lf 972855590743834638) (lf 11074084997)) (node (lf 90671650296583557193433100) (lf 1080971125167358006) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 112713432342661) (lf 7527055302971760164908) (lf 112713432342661) (lf 112713432342661)) (node (lf 16443547813) (lf 882790748645785614) (lf 16443547813) (lf 16443547813))) (node (node (lf 1171471) (lf 3539291) (lf 9076545771971115532324) (lf 1171471)) (node (lf 12953460911) (lf 1144037461594194016) (lf 12953460911) (lf 12953460911)) (node (lf 1062970472097464516) (lf 8855355985369596788782) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 9298226494919463764140) (lf 1130512369127571492) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 963870385950048390) (lf 900805692213190684) (lf 891820483728162884) (lf 963870385950048390)) (node (lf 65424633258023) (lf 7896107269240841109532) (lf 65424633258023) (lf 65424633258023)) (node (lf 119311441649815) (lf 9298167919530025418806) (lf 119311441649815) (lf 119311441649815)) (node (lf 2007283) (lf 1130538758749208632) (lf 2007283) (lf 2007283))) (node (node (lf 29140078338053) (lf 138551552704636) (lf 29140078338053) (lf 29140078338053)) (node (lf 4362575917) (lf 9298122870339612098590) (lf 4362575917) (lf 4362575917)) (node (lf 16980353229) (lf 698140414741495816) (lf 16980353229) (lf 16980353229)) (node (lf 115457101795695841518534718) (lf 1130538762775740532) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 2617434119) (lf 3506485) (lf 6789140491931134230550) (lf 2617434119)) (node (lf 8707709976289488486564) (lf 1008913531800387648) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14430036103) (lf 8855301941074556616748) (lf 14430036103) (lf 14430036103)) (node (lf 16577781959) (lf 1130485979774369812) (lf 16577781959) (lf 16577781959))) (node (node (lf 96217938911367) (lf 3309929) (lf 882795693897973796) (lf 96217938911367)) (node (lf 3557187603) (lf 8264852999531353325596) (lf 3557187603) (lf 3557187603)) (node (lf 130856783495310) (lf 9297978767246163886132) (lf 130856783495310) (lf 130856783495310)) (node (lf 17114718443) (lf 1130512369261789222) (lf 17114718443) (lf 17114718443))) (node (node (lf 10330573028832359645192) (lf 1144003926019784732) (lf 1108015258624950376) (lf 10330573028832359645192)) (node (lf 9076653869361651925158) (lf 9371954881531346681884) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1549291054346977352) (lf 8265105220901695832128) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 65428660084791) (lf 1130538759554515012) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 8412526037914533249156) (lf 1080958476085649452) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12684992669) (lf 819750800967778350) (lf 12684992669) (lf 12684992669)) (node (lf 2089183) (lf 1130522262853320712) (lf 2089183) (lf 2089183)) (node (lf 1729451534465237088) (lf 882780300735184904) (lf 1729451534465237088) (lf 1729451534465237088))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244303) (lf 7231862344203410636812) (lf 77978150488493595035746308)) (node (lf 101716705222823) (lf 1144009973803499566) (lf 101716705222823) (lf 101716705222823)) (node (lf 12819292319) (lf 900825489865244736) (lf 12819292319) (lf 12819292319)) (node (lf 1990885) (lf 828747552983023628) (lf 1990885) (lf 1990885))) (node (node (lf 13490004101) (lf 3227973) (lf 7305739397988488773654) (lf 13490004101)) (node (lf 131403519221931) (lf 1135017065582231619) (lf 131403519221931) (lf 131403519221931)) (node (lf 48933703852041) (lf 9372026947921477763116) (lf 48933703852041) (lf 48933703852041)) (node (lf 68727060930605) (lf 1130537656821645332) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1220629) (lf 3187075) (lf 9076861023945032040484) (lf 1220629)) (node (lf 93089501971846011145191444) (lf 9297933718055750565916) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 16443449541) (lf 9298122882434240004148) (lf 16443449541) (lf 16443449541)) (node (lf 62129722695729) (lf 1130512369932877872) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 8117414155484147122316) (lf 1080971123556745246) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 864792845495992488) (lf 7084360459103108497438) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 1810643) (lf 9372081006510169096264) (lf 1810643) (lf 1810643)) (node (lf 16577896665) (lf 138004682096720) (lf 16577896665) (lf 16577896665)))) (node (node (node (lf 872488965) (lf 3473695) (lf 6493992582353198022670) (lf 872488965)) (node (lf 11611234443) (lf 1144013272338382900) (lf 11611234443) (lf 11611234443)) (node (lf 680003) (lf 1135019267558703180) (lf 680003) (lf 680003)) (node (lf 7047258181) (lf 1130537656284774412) (lf 7047258181) (lf 7047258181))) (node (node (lf 9887797121270128132100) (lf 3244369) (lf 1107967979624726550) (lf 9887797121270128132100)) (node (lf 62126769446959) (lf 1080981565829988419) (lf 62126769446959) (lf 62126769446959)) (node (lf 1679437) (lf 7527136368864564609070) (lf 1679437) (lf 1679437)) (node (lf 132507057823917) (lf 137998776467478) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 30238650327059) (lf 109962102112323) (lf 9076770958549554233392) (lf 30238650327059)) (node (lf 9002857885867424759972) (lf 8264961085922410414108) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 65426915254295) (lf 9298059833138968330294) (lf 65426915254295) (lf 65426915254295)) (node (lf 7852679219) (lf 891813891691561016) (lf 7852679219) (lf 7852679219))) (node (node (lf 1581213) (lf 109964250382408) (lf 1581213) (lf 1581213)) (node (lf 1564843) (lf 8855301933377975222302) (lf 1564843) (lf 1564843)) (node (lf 8389402717) (lf 9298240000213807661152) (lf 8389402717) (lf 8389402717)) (node (lf 2072701) (lf 138005084799080) (lf 2072701) (lf 2072701)))) (node (node (node (lf 13221601413) (lf 3391789) (lf 6125057704176870785044) (lf 13221601413)) (node (lf 90673421238057828838834188) (lf 1144014371850010678) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 13758931077) (lf 7084360466799689891884) (lf 13758931077) (lf 13758931077)) (node (lf 7449944167) (lf 85221681266702) (lf 7449944167) (lf 7449944167))) (node (node (lf 1215988393071165446) (lf 3440993) (lf 792723699739787300) (lf 1215988393071165446)) (node (lf 11879686313) (lf 1135039055815114819) (lf 11879686313) (lf 11879686313)) (node (lf 8707854107422429315212) (lf 9298122879135705120814) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 69826438324271) (lf 90166933094427) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 3825393685) (lf 918820090991370268) (lf 107759119499332) (lf 3825393685)) (node (lf 93696104730989123407855638) (lf 9371846795140289593372) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 122609976533143) (lf 9372080996614564446262) (lf 122609976533143) (lf 122609976533143)) (node (lf 16980549861) (lf 138001863278660) (lf 16980549861) (lf 16980549861))) (node (node (lf 99517413531813) (lf 878297596391964716) (lf 99517413531813) (lf 99517413531813)) (node (lf 4094074909) (lf 9371954882630858309662) (lf 4094074909) (lf 4094074909)) (node (lf 6510338135) (lf 1130494775062216712) (lf 6510338135) (lf 6510338135)) (node (lf 1148555359906676926) (lf 738665111048454152) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 10134560903) (lf 3506487) (lf 7969732112650693017622) (lf 10134560903)) (node (lf 8707709976289488437388) (lf 1135012670153392192) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 48933166964805) (lf 7896107278036934131756) (lf 48933166964805) (lf 48933166964805)) (node (lf 13282160193960349040712) (lf 792718756500865044) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1171597) (lf 3309933) (lf 7969885242734605287460) (lf 1171597)) (node (lf 12282405043) (lf 864783497901375516) (lf 12282405043) (lf 12282405043)) (node (lf 62128917192781) (lf 7896071253637961613364) (lf 62128917192781) (lf 62128917192781)) (node (lf 140203773452463) (lf 1130522264866586662) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 237595) (lf 107213659291678) (lf 237595) (lf 237595)) (node (lf 9076653868811560468630) (lf 864783498035593246) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123709622509769) (lf 8855446067257749012544) (lf 123709622509769) (lf 123709622509769)) (node (lf 13798700558169410289718) (lf 108862053875782) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 10846928735012479320070) (lf 1144008874291871788) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1564735) (lf 1008901985317683246) (lf 1564735) (lf 1564735)) (node (lf 6510338129) (lf 1130533257969762312) (lf 6510338129) (lf 6510338129)) (node (lf 3219847) (lf 972852292208951304) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1597573) (lf 3408153) (lf 738667311682322444) (lf 1597573)) (node (lf 97318121808009) (lf 878307492533633076) (lf 97318121808009) (lf 97318121808009)) (node (lf 17114325151) (lf 1080969474960392256) (lf 17114325151) (lf 17114325151)) (node (lf 1990887) (lf 891797947766325260) (lf 1990887) (lf 1990887))) (node (node (lf 1138699) (lf 3162439) (lf 8781478923887937257494) (lf 1138699)) (node (lf 131403384971431) (lf 963882476215304259) (lf 131403384971431) (lf 131403384971431)) (node (lf 110514274869385) (lf 8264952088618760306734) (lf 110514274869385) (lf 110514274869385)) (node (lf 110016824881924623630630988) (lf 1130494776001740822) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 10537312403) (lf 3416479) (lf 9076861025044543668262) (lf 10537312403)) (node (lf 101716973740197) (lf 8855220867485170778140) (lf 101716973740197) (lf 101716973740197)) (node (lf 14832672917) (lf 9371954894725486215220) (lf 14832672917) (lf 14832672917)) (node (lf 7584161873) (lf 1130522265537675312) (lf 7584161873) (lf 7584161873))) (node (node (lf 10551960982613777399830) (lf 1144003926154002462) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 516123) (lf 9297969747952281223198) (lf 516123) (lf 516123)) (node (lf 1827027) (lf 8855446073854818779212) (lf 1827027) (lf 1827027)) (node (lf 16510779608) (lf 138003205652568) (lf 16510779608) (lf 16510779608)))) (node (node (node (lf 1409392645) (lf 3195173) (lf 738668409583337486) (lf 1409392645)) (node (lf 8633859947400709554314) (lf 878307492667850806) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1728707) (lf 1135024765116842070) (lf 1728707) (lf 1728707)) (node (lf 7315693605) (lf 1130485979371716622) (lf 7315693605) (lf 7315693605))) (node (node (lf 11610988677) (lf 3424599) (lf 8781713111068560949270) (lf 11610988677)) (node (lf 1369155863667154988) (lf 1144031964036055126) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 59928551661581) (lf 9298023799943902789678) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127590605) (lf 1130534358420930582) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 118208171532435) (lf 783715955829489692) (lf 7305793459875714990136) (lf 118208171532435)) (node (lf 9002857885867424645268) (lf 7379562406379015110684) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 103366625961301253300994070) (lf 8855355989767643299894) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16577880243) (lf 1130522266074546232) (lf 16577880243) (lf 16577880243))) (node (node (lf 303139) (lf 117659019796566) (lf 303139) (lf 303139)) (node (lf 1466523) (lf 8855337962174994251806) (lf 1466523) (lf 1466523)) (node (lf 8389369885) (lf 96767426125872) (lf 8389369885) (lf 8389369885)) (node (lf 139104664527037) (lf 1130534364192292972) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1105927) (lf 3457327) (lf 738671709728833556) (lf 1105927)) (node (lf 97318390243469) (lf 900827140743299136) (lf 97318390243469) (lf 97318390243469)) (node (lf 12027664485213765386246) (lf 9297969755648862617644) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7449927751) (lf 85221681463310) (lf 7449927751) (lf 7449927751))) (node (node (lf 1171595) (lf 3162467) (lf 9002803831672416895012) (lf 1171595)) (node (lf 16174686381) (lf 1144046259834699888) (lf 16174686381) (lf 16174686381)) (node (lf 16040845511) (lf 9371954891426951331886) (lf 16040845511) (lf 16040845511)) (node (lf 16175194347) (lf 1071946881670430756) (lf 16175194347) (lf 16175194347))) (node (node (lf 5973155863) (lf 1008892084880957468) (lf 108858631127110) (lf 5973155863)) (node (lf 105015777091751) (lf 9298077833243826683932) (lf 105015777091751) (lf 105015777091751)) (node (lf 9076798002144061571222) (lf 8855337980866691924032) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16443547829) (lf 138001863475268) (lf 16443547829) (lf 16443547829))) (node (node (lf 125906229469349) (lf 900827139401121836) (lf 125906229469349) (lf 125906229469349)) (node (lf 8389107741) (lf 783720904437121068) (lf 8389107741) (lf 8389107741)) (node (lf 6376054815) (lf 1130504670667014152) (lf 6376054815) (lf 6376054815)) (node (lf 8523849793) (lf 792708306576998408) (lf 8523849793) (lf 8523849793)))) (node (node (node (lf 11208351879) (lf 3473723) (lf 9002749780780306956310) (lf 11208351879)) (node (lf 26941189316623) (lf 1144019866924638272) (lf 26941189316623) (lf 26941189316623)) (node (lf 57729796874311) (lf 9371846803936382615596) (lf 57729796874311) (lf 57729796874311)) (node (lf 1621357445551800392) (lf 1130511268542185492) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 1450127) (lf 3342703) (lf 9002902910864219226148) (lf 1450127)) (node (lf 16308953267) (lf 1080956280015552540) (lf 16308953267) (lf 16308953267)) (node (lf 1513271053890756680) (lf 9371810779537410097204) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 1974385) (lf 1130533259983028262) (lf 1974385) (lf 1974385))) (node (node (lf 1269907) (lf 864780749256523806) (lf 1269907) (lf 1269907)) (node (lf 4362543159) (lf 1134999475678314526) (lf 4362543159) (lf 4362543159)) (node (lf 1843417) (lf 9372026958916594040896) (lf 1843417) (lf 1843417)) (node (lf 17114783975) (lf 1071965573368102982) (lf 17114783975) (lf 17114783975))) (node (node (lf 88859811120685952352403462) (lf 878301994572759086) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8523358271) (lf 864790095776448564) (lf 8523358271) (lf 8523358271)) (node (lf 15101305049) (lf 1130537656016338952) (lf 15101305049) (lf 15101305049)) (node (lf 3350935) (lf 9076861008551869251592) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597575) (lf 3391773) (lf 972854491232206860) (lf 1597575)) (node (lf 828759099802173604) (lf 1008905279020490804) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 12953575609) (lf 963880282695057480) (lf 12953575609) (lf 12953575609)) (node (lf 1925315) (lf 972862741059141644) (lf 1925315) (lf 1925315))) (node (node (lf 11476787339) (lf 3293511) (lf 7969876227838769135638) (lf 11476787339)) (node (lf 7010555477762724118670) (lf 1080976071694614604) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 110514207752328) (lf 7084369475098456277038) (lf 110514207752328) (lf 110514207752328)) (node (lf 139104396091627) (lf 882790749182656534) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 12147990677) (lf 3359103) (lf 882802290967740464) (lf 12147990677)) (node (lf 103916265447573) (lf 7379508363183486566428) (lf 103916265447573) (lf 103916265447573)) (node (lf 990910679371776148) (lf 7527136373262611120182) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 132507192107185) (lf 1130533260654116912) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 14966579351) (lf 107213927809068) (lf 14966579351) (lf 14966579351)) (node (lf 1007667) (lf 8264961087021922041886) (lf 1007667) (lf 1007667)) (node (lf 1728715) (lf 9372026965513663807564) (lf 1728715) (lf 1728715)) (node (lf 16510550200) (lf 1130534362850115672) (lf 16510550200) (lf 16510550200)))) (node (node (node (lf 4630683653) (lf 3326245) (lf 8781388847497343172622) (lf 4630683653)) (node (lf 26941055082509) (lf 1008906378532118582) (lf 26941055082509) (lf 26941055082509)) (node (lf 97926681079912863791333380) (lf 1144037461929738336) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443613413) (lf 1130494775464869902) (lf 16443613413) (lf 16443613413))) (node (node (lf 13758734477) (lf 3359067) (lf 7305658340891777351716) (lf 13758734477)) (node (lf 132503030849709) (lf 1080987068958376032) (lf 132503030849709) (lf 132503030849709)) (node (lf 100344827939109294114897932) (lf 9298059828740921819182) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9298240007368016167116) (lf 792723704772952100) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 118209782145159) (lf 878301993364799516) (lf 101162049732664) (lf 118209782145159)) (node (lf 31339772698647) (lf 8855301932278463594524) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311441748167) (lf 8855401025763917086774) (lf 119311441748167) (lf 119311441748167)) (node (lf 1675407238955417700) (lf 1130533261190987832) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 1368227) (lf 131952670539811) (lf 1368227) (lf 1368227)) (node (lf 2056347) (lf 9298077834343338311710) (lf 2056347) (lf 2056347)) (node (lf 15101304989) (lf 698136016694919176) (lf 15101304989) (lf 15101304989)) (node (lf 1139548160517701820) (lf 1130538762238869612) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 4764803079) (lf 3162419) (lf 8781442893991406600212) (lf 4764803079)) (node (lf 103915460010125) (lf 963875884313002048) (lf 103915460010125) (lf 103915460010125)) (node (lf 14430052551) (lf 8855256905078282829868) (lf 14430052551) (lf 14430052551)) (node (lf 6912794663) (lf 1071941932995690510) (lf 6912794663) (lf 6912794663))) (node (node (lf 1433743) (lf 3178857) (lf 828752498369429540) (lf 1433743)) (node (lf 16174817457) (lf 756691609286066204) (lf 16174817457) (lf 16174817457)) (node (lf 130856783528134) (lf 7527091336166825705524) (lf 130856783528134) (lf 130856783528134)) (node (lf 132507192058031) (lf 1130504672680280102) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 5973155849) (lf 1080971123422527516) (lf 1062968266563715152) (lf 5973155849)) (node (lf 100617327796375) (lf 9298122869240100470812) (lf 100617327796375) (lf 100617327796375)) (node (lf 1777753) (lf 8265060184905422045248) (lf 1777753) (lf 1777753)) (node (lf 16980549813) (lf 1130534361507938372) (lf 16980549813) (lf 16980549813))) (node (node (lf 125905692565637) (lf 1008900885470511148) (lf 125905692565637) (lf 125905692565637)) (node (lf 16980123837) (lf 1008900885806055468) (lf 16980123837) (lf 16980123837)) (node (lf 17114603743) (lf 1130512367248523272) (lf 17114603743) (lf 17114603743)) (node (lf 8389533793) (lf 828737105206640648) (lf 8389533793) (lf 8389533793)))) (node (node (node (lf 13356032135) (lf 3375425) (lf 747680006884605974) (lf 13356032135)) (node (lf 25841409253391) (lf 963880277192015907) (lf 25841409253391) (lf 25841409253391)) (node (lf 57729259986953) (lf 8265105209906579554348) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906726059) (lf 137998642053140) (lf 15906726059) (lf 15906726059))) (node (node (lf 1450121) (lf 3277173) (lf 1062939679261327396) (lf 1450121)) (node (lf 31339638579221) (lf 6641602571436743295004) (lf 31339638579221) (lf 31339638579221)) (node (lf 1728659) (lf 9371846808334429126708) (lf 1728659) (lf 1728659)) (node (lf 7584211049) (lf 1130537658029604902) (lf 7584211049) (lf 7584211049))) (node (node (lf 10478020865789331144716) (lf 900806791725080606) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12416639157) (lf 8264916051025648255006) (lf 12416639157) (lf 12416639157)) (node (lf 761939) (lf 8855401035659521736776) (lf 761939) (lf 761939)) (node (lf 16577781943) (lf 1130538759688732742) (lf 16577781943) (lf 16577781943))) (node (node (lf 6715398561535624495238) (lf 918841538044854318) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 4228243487) (lf 1135006073419169844) (lf 4228243487) (lf 4228243487)) (node (lf 942181) (lf 698139315498287116) (lf 942181) (lf 942181)) (node (lf 3178761) (lf 666609717644263436) (lf 3178761) (lf 3178761)))))) (node (node (node (node (node (lf 286725) (lf 3244301) (lf 6125057699778824273932) (lf 286725)) (node (lf 97318121824421) (lf 1080959579020197934) (lf 97318121824421) (lf 97318121824421)) (node (lf 12953575583) (lf 1080963977402253366) (lf 12953575583) (lf 12953575583)) (node (lf 106994141370981130044981282) (lf 1130494775330652172) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 11342520455) (lf 3547567) (lf 792716004769005590) (lf 11342520455)) (node (lf 91277957943850287122169894) (lf 1080973869248479299) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 48933166948361) (lf 9298167914032467279916) (lf 48933166948361) (lf 48933166948361)) (node (lf 68727060930667) (lf 1130533258775068692) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 12013723795) (lf 3277175) (lf 1071946878650482724) (lf 12013723795)) (node (lf 64325255864357) (lf 7895981168451274506268) (lf 64325255864357) (lf 64325255864357)) (node (lf 14161584277) (lf 9371864822732938641460) (lf 14161584277) (lf 14161584277)) (node (lf 62129856716849) (lf 882802294390292528) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10537312397) (lf 1008893184392585246) (lf 10537312397) (lf 10537312397)) (node (lf 12953526453) (lf 8264925058224903012382) (lf 12953526453) (lf 12953526453)) (node (lf 680011) (lf 9371954905720602493000) (lf 680011) (lf 680011)) (node (lf 140204310323383) (lf 129752774836304) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 1597587) (lf 3359007) (lf 6051207674188580175886) (lf 1597587)) (node (lf 1400875) (lf 1135006073083625524) (lf 1400875) (lf 1400875)) (node (lf 565315) (lf 963882481718313036) (lf 565315) (lf 565315)) (node (lf 1876069) (lf 1071941932861472780) (lf 1876069) (lf 1876069))) (node (node (lf 42334217674757) (lf 3539277) (lf 82470352060438) (lf 42334217674757)) (node (lf 1450033) (lf 1008923975214694486) (lf 1450033) (lf 1450033)) (node (lf 15772262603) (lf 8855256906177794457646) (lf 15772262603) (lf 15772262603)) (node (lf 130307900154029) (lf 137998776270870) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 3691241495) (lf 3539327) (lf 96764003221552) (lf 3691241495)) (node (lf 134702859460757) (lf 7084369465202851627036) (lf 134702859460757) (lf 134702859460757)) (node (lf 1761367) (lf 9371810780636921724982) (lf 1761367) (lf 1761367)) (node (lf 16175186096) (lf 1130538758212337712) (lf 16175186096) (lf 16175186096))) (node (node (lf 1581215) (lf 105564391891008) (lf 1581215) (lf 1581215)) (node (lf 1548443) (lf 7527136360068471586846) (lf 1548443) (lf 1548443)) (node (lf 9224371956932425629850) (lf 9298239994716249522262) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2089211) (lf 130852286480488) (lf 2089211) (lf 2089211)))) (node (node (node (lf 13221568645) (lf 3309863) (lf 9076861011850404134926) (lf 13221568645)) (node (lf 90673421238059478307651620) (lf 1135007172595253302) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 15369576645) (lf 8264925065921484406828) (lf 15369576645) (lf 15369576645)) (node (lf 15369543845) (lf 1130511268139532302) (lf 15369543845) (lf 15369543845))) (node (node (lf 25840603750411) (lf 3318163) (lf 6789194542823244169252) (lf 25840603750411)) (node (lf 132504104607919) (lf 1144037459110920259) (lf 132504104607919) (lf 132504104607919)) (node (lf 990904631520952460) (lf 9298077843139431333934) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 9298240007367613317292) (lf 90170356006948) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 963870386419851398) (lf 900809546141335580) (lf 7969885260326791331908) (lf 963870386419851398)) (node (lf 65424633159703) (lf 8265042150715703230492) (lf 65424633159703) (lf 65424633159703)) (node (lf 135804250415255) (lf 9371954895824997842998) (lf 135804250415255) (lf 135804250415255)) (node (lf 16443662517) (lf 891820488761327684) (lf 16443662517) (lf 16443662517))) (node (node (lf 10773348923200854310916) (lf 139649252352126) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 4362575901) (lf 9371909846634584522782) (lf 4362575901) (lf 4362575901)) (node (lf 14832738461) (lf 1130485978969063432) (lf 14832738461) (lf 14832738461)) (node (lf 1148555360443678942) (lf 6124994647185017716744) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 4764917767) (lf 3359031) (lf 7231862349700968775702) (lf 4764917767)) (node (lf 8707655931444491223180) (lf 1080969474624847936) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8486466154191170060422) (lf 9298023798844391161900) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577781927) (lf 738675560972320788) (lf 16577781927) (lf 16577781927))) (node (node (lf 10671480967) (lf 3342697) (lf 8781532974780047196196) (lf 10671480967)) (node (lf 7717953587) (lf 8855148809891132719132) (lf 7717953587) (lf 7717953587)) (node (lf 1071978770662473870) (lf 9371765743541136310324) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 140203773485231) (lf 91269867634726) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1261056277933637640) (lf 1144000075715338268) (lf 9076870070726705397868) (lf 1261056277933637640)) (node (lf 9076653869361651925142) (lf 9298239962830412316700) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101272279) (lf 8855401031261475225664) (lf 15101272279) (lf 15101272279)) (node (lf 69826975031351) (lf 108862053679174) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 8412526040113556504708) (lf 1135001675037114412) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 16980091053) (lf 900815594260594734) (lf 16980091053) (lf 16980091053)) (node (lf 1826975) (lf 85221278810120) (lf 1826975) (lf 1826975)) (node (lf 3162371) (lf 891787498379329544) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1106053) (lf 3293455) (lf 7305649320498383061004) (lf 1106053)) (node (lf 97318121824393) (lf 1144009971319988270) (lf 97318121824393) (lf 97318121824393)) (node (lf 17114325175) (lf 918839888374759488) (lf 17114325175) (lf 17114325175)) (node (lf 1876163) (lf 1130504670935449612) (lf 1876163) (lf 1876163))) (node (node (lf 110512261111941) (lf 3260741) (lf 828744800177422358) (lf 110512261111941)) (node (lf 105015240155303) (lf 1135017070347386952) (lf 105015240155303) (lf 105015240155303)) (node (lf 57729796874249) (lf 9372080991117006307372) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129722466349) (lf 1130538756333289492) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1946329107) (lf 3219847) (lf 792724799251415078) (lf 1946329107)) (node (lf 93091568025198314593337380) (lf 9371720694350722990108) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14564237461) (lf 9371909858729212428340) (lf 14564237461) (lf 14564237461)) (node (lf 7584194641) (lf 96767425773616) (lf 7584194641) (lf 7584194641))) (node (node (lf 1302559) (lf 1134996726899245086) (lf 1302559) (lf 1302559)) (node (lf 499763) (lf 7527082316872943042590) (lf 499763) (lf 499763)) (node (lf 1810635) (lf 8855401037858544992332) (lf 1810635) (lf 1810635)) (node (lf 16577896633) (lf 138005084799056) (lf 16577896633) (lf 16577896633)))) (node (node (node (lf 1409359877) (lf 3490079) (lf 6789140487533087719438) (lf 1409359877)) (node (lf 15772000427) (lf 1144013269854871604) (lf 15772000427) (lf 15772000427)) (node (lf 1614019) (lf 1144026466813460556) (lf 1614019) (lf 1614019)) (node (lf 7047258149) (lf 1107970729880502284) (lf 7047258149) (lf 7047258149))) (node (node (lf 11610988683) (lf 3293521) (lf 8707836062781040951318) (lf 11610988683)) (node (lf 62126769446957) (lf 1080981571400237142) (lf 62126769446957) (lf 62126769446957)) (node (lf 59928820162629) (lf 7896071250339426730030) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104396091597) (lf 1062934734277804054) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 47832447049751) (lf 711654507528044572) (lf 1062946276331290672) (lf 47832447049751)) (node (lf 9002857885867424759956) (lf 8855256896282189807644) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 65427317907527) (lf 9371846809433940754486) (lf 65427317907527) (lf 65427317907527)) (node (lf 16577896691) (lf 1130512370469748792) (lf 16577896691) (lf 16577896691))) (node (node (lf 1843357) (lf 112161460944931) (lf 1843357) (lf 1843357)) (node (lf 1564827) (lf 9298023791147809767454) (lf 1564827) (lf 1564827)) (node (lf 6510321693) (lf 9372026976508780085344) (lf 6510321693) (lf 6510321693)) (node (lf 8389566573) (lf 135250333057128) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 11074183301) (lf 3457325) (lf 6493992585651732906004) (lf 11074183301)) (node (lf 90673421238059478307602444) (lf 1144014369366499382) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8412634141899923931268) (lf 7527082324569524437036) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7986815079) (lf 137998239399950) (lf 7986815079) (lf 7986815079))) (node (node (lf 1215997189164187654) (lf 3490145) (lf 7969786163542802956324) (lf 1215997189164187654)) (node (lf 132503030833321) (lf 1135039060579942512) (lf 132503030833321) (lf 132503030833321)) (node (lf 1062970472097415308) (lf 9371909855430677545006) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 69826438291503) (lf 90170356203556) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 5972877333) (lf 918841536836894748) (lf 972885278631592004) (lf 5972877333)) (node (lf 93696104730988573316399126) (lf 7896125283639350624284) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 135804116066455) (lf 7527172407557188288576) (lf 135804116066455) (lf 135804116066455)) (node (lf 2072821) (lf 972885282054144068) (lf 2072821) (lf 2072821))) (node (node (lf 95119098552453) (lf 864785697394393132) (lf 95119098552453) (lf 95119098552453)) (node (lf 8389107765) (lf 9298239963929923944478) (lf 8389107765) (lf 8389107765)) (node (lf 8523620447) (lf 792718755695558664) (lf 8523620447) (lf 8523620447)) (node (lf 9408965512754617893054) (lf 7305658325498614562824) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 11208302727) (lf 3522871) (lf 738672809240461334) (lf 11208302727)) (node (lf 1433647) (lf 1135012667535679552) (lf 1433647) (lf 1433647)) (node (lf 57729259987013) (lf 8265042159511796252716) (lf 57729259987013) (lf 57729259987013)) (node (lf 1621357445551800420) (lf 1130500273425743892) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 11879440525) (lf 3162479) (lf 891802893152731172) (lf 11879440525)) (node (lf 12148170899) (lf 900812294920405020) (lf 12148170899) (lf 12148170899)) (node (lf 62128917192777) (lf 8265006135112823734324) (lf 62128917192777) (lf 62128917192777)) (node (lf 16040911023) (lf 91269867831334) (lf 16040911023) (lf 16040911023))) (node (node (lf 253979) (lf 783713201077731358) (lf 253979) (lf 253979)) (node (lf 1515577) (lf 900812295054622750) (lf 1515577) (lf 1515577)) (node (lf 15101272279) (lf 9298167925027583557696) (lf 15101272279) (lf 15101272279)) (node (lf 17114783987) (lf 138001997692998) (lf 17114783987) (lf 17114783987))) (node (node (lf 10847144912193109418018) (lf 1144008871808360492) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 4362592311) (lf 1080959579355742254) (lf 4362592311) (lf 4362592311)) (node (lf 6510321753) (lf 1071941932593037320) (lf 6510321753) (lf 6510321753)) (node (lf 3293443) (lf 74773770665992) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1138823) (lf 3424537) (lf 8707691942095406694412) (lf 1138823)) (node (lf 101716168319113) (lf 963869287243235380) (lf 101716168319113) (lf 101716168319113)) (node (lf 1581121) (lf 1135012670488936512) (lf 1581121) (lf 1581121)) (node (lf 1892547) (lf 1130512367516958732) (lf 1892547) (lf 1892547))) (node (node (lf 1006739467) (lf 3211591) (lf 9002839852772854530070) (lf 1006739467)) (node (lf 131403384971407) (lf 1008918477656555596) (lf 131403384971407) (lf 131403384971407)) (node (lf 119310502125705) (lf 8855247898978539700270) (lf 119310502125705) (lf 119310502125705)) (node (lf 110016824881924623630630956) (lf 792718756635082774) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 12147925139) (lf 3441021) (lf 8707691961886615994416) (lf 12147925139)) (node (lf 101716973740181) (lf 9297942725255005323292) (lf 101716973740181) (lf 101716973740181)) (node (lf 16443482261) (lf 9298239976024551850036) (lf 16443482261) (lf 16443482261)) (node (lf 7584161841) (lf 96767425970224) (lf 7584161841) (lf 7584161841))) (node (node (lf 10551960982613777399822) (lf 1144001175226966046) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1007679) (lf 9371756724247253647390) (lf 1007679) (lf 1007679)) (node (lf 1827019) (lf 9298167931624653324364) (lf 1827019) (lf 1827019)) (node (lf 16510779576) (lf 1062968269717995608) (lf 16510779576) (lf 16510779576)))) (node (node (node (lf 2483134469) (lf 3227941) (lf 7969732108252646506510) (lf 2483134469)) (node (lf 1417261) (lf 918834384642531382) (lf 1417261) (lf 1417261)) (node (lf 1613893) (lf 1144031964371599446) (lf 1613893) (lf 1613893)) (node (lf 7852564549) (lf 738675560569667598) (lf 7852564549) (lf 7852564549))) (node (node (lf 13758472325) (lf 3490135) (lf 9076861016248450646038) (lf 13758472325)) (node (lf 97318524526761) (lf 1144031961552699459) (lf 97318524526761) (lf 97318524526761)) (node (lf 100344827939109294114947140) (lf 9371810776238875213870) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139104127590573) (lf 1130537656955863062) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 100615985488007) (lf 878297595318222876) (lf 882806689014251576) (lf 100615985488007)) (node (lf 1499191) (lf 7527136358968959959068) (lf 1499191) (lf 1499191)) (node (lf 103367511432038939215151126) (lf 9298077847537477845046) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9224480056519836713138) (lf 101165472481336) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 319523) (lf 117660831776854) (lf 319523) (lf 319523)) (node (lf 2056371) (lf 9298059819944828796958) (lf 2056371) (lf 2056371)) (node (lf 1843421) (lf 129752774959212) (lf 1843421) (lf 1843421)) (node (lf 1139548161054703836) (lf 1099008061853302892) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1006706695) (lf 3506479) (lf 6789194534027151147028) (lf 1006706695)) (node (lf 130304007577765) (lf 918839888039215168) (lf 130304007577765) (lf 130304007577765)) (node (lf 12027736542807803314182) (lf 9371756731943835041836) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7449927719) (lf 137998239596558) (lf 7449927719) (lf 7449927719))) (node (node (lf 1171591) (lf 3195235) (lf 7305739405685070168100) (lf 1171591)) (node (lf 12953460905) (lf 1144052854756982908) (lf 12953460905) (lf 12953460905)) (node (lf 14966907023) (lf 9298239972726016966702) (lf 14966907023) (lf 14966907023)) (node (lf 132507192090799) (lf 1098968479434702884) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 3825377289) (lf 1008913529384468508) (lf 972886378143219782) (lf 3825377289)) (node (lf 101717107859607) (lf 9371864809538799108124) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076770979996205891734) (lf 9298059838636526469184) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2007221) (lf 1062957274601717828) (lf 2007221) (lf 2007221))) (node (node (lf 125905424130181) (lf 918828892922937388) (lf 125905424130181) (lf 125905424130181)) (node (lf 12953559221) (lf 900814494748966956) (lf 12953559221) (lf 12953559221)) (node (lf 8523603999) (lf 882790748243132424) (lf 8523603999) (lf 8523603999)) (node (lf 8523751521) (lf 792708308187611144) (lf 8523751521) (lf 8523751521)))) (node (node (node (lf 13355835527) (lf 3506491) (lf 9076536757075279380502) (lf 13355835527)) (node (lf 61026184060967) (lf 1144021520621748288) (lf 61026184060967) (lf 61026184060967)) (node (lf 44535120453641) (lf 8265060173910305767468) (lf 44535120453641) (lf 44535120453641)) (node (lf 1621357445551784008) (lf 891797948303196180) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 1155209) (lf 3482023) (lf 9076689887159191650340) (lf 1155209)) (node (lf 8929043885775664726162) (lf 1134999475544096796) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1728595) (lf 7527172400960118521908) (lf 1728595) (lf 1728595)) (node (lf 62129856946281) (lf 1071947981182058534) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1269899) (lf 864777994370547742) (lf 1269899) (lf 1269899)) (node (lf 4362543157) (lf 1144006674933071902) (lf 4362543157) (lf 4362543157)) (node (lf 1777865) (lf 9372081002112122585152) (lf 1777865) (lf 1777865)) (node (lf 17114783959) (lf 1130534361642156102) (lf 17114783959) (lf 17114783959))) (node (node (lf 100617059377319) (lf 864786796906020910) (lf 100617059377319) (lf 100617059377319)) (node (lf 4228309039) (lf 900818892795478068) (lf 4228309039) (lf 4228309039)) (node (lf 123709958095064) (lf 1107970729612066824) (lf 123709958095064) (lf 123709958095064)) (node (lf 3449251) (lf 6051171644292049518604) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1204363) (lf 3440925) (lf 76972793921548) (lf 1204363)) (node (lf 792726454291169416) (lf 1008913530995081268) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 12953575601) (lf 1008916278968844360) (lf 12953575601) (lf 12953575601)) (node (lf 1925283) (lf 85221547245580) (lf 1925283) (lf 1925283))) (node (node (lf 7453250302387237781643) (lf 3342663) (lf 8707745990788493377558) (lf 7453250302387237781643)) (node (lf 8781505959783715651750) (lf 1135019267223158860) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 972888033719779464) (lf 7379517380278345973806) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 132507057873101) (lf 1130511268676403222) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 810733704834072708) (lf 3383707) (lf 891809488611885104) (lf 810733704834072708)) (node (lf 101716973625493) (lf 8264952078723155656732) (lf 101716973625493) (lf 101716973625493)) (node (lf 1098999269854691476) (lf 7896071254737473241142) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 16175186156) (lf 1130534360165761072) (lf 16175186156) (lf 16175186156))) (node (node (lf 8191210140077751713934) (lf 95668787241006) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 94905178124558540946620442) (lf 8855256897381701435422) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 2056403) (lf 9372081008709192351820) (lf 2056403) (lf 2056403)) (node (lf 16376332472) (lf 1130537661385048152) (lf 16376332472) (lf 16376332472)))) (node (node (node (lf 4630814725) (lf 3162407) (lf 9002749776382260445198) (lf 4630814725)) (node (lf 59926672416805) (lf 1008913531129298998) (lf 59926672416805) (lf 59926672416805)) (node (lf 11953940559313576148996) (lf 1135039058768003184) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15906676933) (lf 792718756098211854) (lf 15906676933) (lf 15906676933))) (node (node (lf 95118293049477) (lf 3391835) (lf 747687703466000420) (lf 95118293049477)) (node (lf 106114751783081) (lf 1135030262339436640) (lf 106114751783081) (lf 106114751783081)) (node (lf 130305886871749) (lf 9371846805035894243374) (lf 130305886871749) (lf 130305886871749)) (node (lf 9298240007368016167084) (lf 828752501791981604) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 819742003734659206) (lf 864780749122306076) (lf 1062950674377605176) (lf 819742003734659206)) (node (lf 65424767508519) (lf 9298023790048298139676) (lf 65424767508519) (lf 65424767508519)) (node (lf 119311441748119) (lf 9298122883533751631926) (lf 119311441748119) (lf 119311441748119)) (node (lf 1675403390463279156) (lf 1071957876786708536) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 1400995) (lf 131952670957680) (lf 1400995) (lf 1400995)) (node (lf 9224227824150015983770) (lf 9371864810638310735902) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1810637) (lf 1130481580922486792) (lf 1810637) (lf 1810637)) (node (lf 9335178535360133824700) (lf 1130537662861443182) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1543626759) (lf 3375413) (lf 9076861015148939018260) (lf 1543626759)) (node (lf 130304812884133) (lf 963875879145463872) (lf 130304812884133) (lf 130304812884133)) (node (lf 15503794375) (lf 9371765739143089799212) (lf 15503794375) (lf 15503794375)) (node (lf 16577847527) (lf 1130534357884059662) (lf 16577847527) (lf 16577847527))) (node (node (lf 96217938911371) (lf 3211625) (lf 7305793448880598712356) (lf 96217938911371)) (node (lf 8855301943827497320616) (lf 6346391615862070296604) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 122059348295822) (lf 7896026217641687826484) (lf 122059348295822) (lf 122059348295822)) (node (lf 17114734831) (lf 882796796832153638) (lf 17114734831) (lf 17114734831))) (node (node (lf 1261038683465875464) (lf 1134996726765027356) (lf 129749620686928) (lf 1261038683465875464)) (node (lf 135801968418967) (lf 9371909845535072895004) (lf 135801968418967) (lf 135801968418967)) (node (lf 6510288983) (lf 8855355995265201438784) (lf 6510288983) (lf 6510288983)) (node (lf 16443547829) (lf 1098986071620747332) (lf 16443547829) (lf 16443547829))) (node (node (lf 6641602578041397330052) (lf 1008900880973979692) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12685058221) (lf 1080958479844114476) (lf 12685058221) (lf 12685058221)) (node (lf 1827031) (lf 85221278613512) (lf 1827031) (lf 1827031)) (node (lf 8389533761) (lf 8707691939896383438856) (lf 8389533761) (lf 8389533761)))) (node (node (node (lf 7305658333200028598407) (lf 3408193) (lf 8707610882799672016918) (lf 7305658333200028598407)) (node (lf 61026049810447) (lf 963880284506996808) (lf 61026049810447) (lf 61026049810447)) (node (lf 48933703852101) (lf 8855401020266358947884) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040943819) (lf 1130522263658627092) (lf 16040943819) (lf 16040943819))) (node (node (lf 96766553849992) (lf 3309941) (lf 1071946878650286116) (lf 96766553849992)) (node (lf 64325255864371) (lf 6715389547731715719196) (lf 64325255864371) (lf 64325255864371)) (node (lf 16309215443) (lf 7896125296833490157620) (lf 16309215443) (lf 16309215443)) (node (lf 62129856913489) (lf 1107976778201088038) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10478164980977407000588) (lf 900827138461597726) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 106115288719529) (lf 8855211861385427648542) (lf 106115288719529) (lf 106115288719529)) (node (lf 761931) (lf 9298122893429356281928) (lf 761931) (lf 761931)) (node (lf 16577650871) (lf 118757658394704) (lf 16577650871) (lf 16577650871))) (node (node (lf 8486322024707362447522) (lf 963865983540813870) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 8523341871) (lf 1144013272673927220) (lf 8523341871) (lf 8523341871)) (node (lf 942183) (lf 1130484879725854732) (lf 942183) (lf 942183)) (node (lf 3211529) (lf 6051207673089068548108) (lf 3211529) (lf 3211529)))))))
set_option maxRecDepth 524288 in
private def p40491 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4882978c15720a6066492b52ef810a05740a9815900564a3c86c906b20a6061c19186c691af243c46b8606a5db052c83552eb837a080a3f8c7f111214ba64868902a5cf43fc26c9034a5cb06dc02d923f8cb648fa971c35904054b862138033087d4b7e293833702894b7632e9220a5b7153c83552d9903a20a2917d22f11154b5e01992a4a5ab06dc32d834703e54b4e2a2815120d54b460db865d03e54b3e287843f21c11c46388841905654b360cc9034a59709d40f852c9913a4adc0f852c790f6227c91e52c582a641aa961c15d21b14b0621486590a52116295fd29303e14af6395876ca5774aac3365293a526212295cd1ab112d4ade4638846a56b493c44452b38c361bca958c6290ce54abe9548672a55b19cc955d23b2553486446e52a784ee07c2952c4270c6e10fa951d22d05654a86401929f90f6227c91d455983121b1a22ac42908a9155e2ab85950ab14a7627c8554a5371cbc3218624a533193c395876d0a4e14c429690eb21f210c403e866908ce11a42499291092e43844728fcd118e016401992979002021294ac34724e54a4e43d88e70cdd4a4623484930ce618b4870528f806200b480843178cb214c422c409b8092007c04d8317077d4a360ce9256a517231c400528980da024a1b5c66500e2119a1b4c36907560daa943c05f012e003201dc1b5007549ce0db9272a50b01140388092a507036c0a15281836e0cfc0f992270ce949fe0db827503e2032c93ec84324f7241440652798c42185493bc54508cd49d6008800f027d49ce329806503e5204e4798812866b1ddc3bc814286630cd41d18330a4e3177c22e8550a35301f48d4526f8bca1b7c3e351b7882646da936c3c907860f1462a526ba4d61f843ed8c42a4d730ec3ea8c3c828f16442c5840f0f95050e0a38019028549a63bc91eea4cf06ec02581dea4cb129426f46c7820a047a361c6c70c161b0a427c8f7109d498e3288672a4c308a4144525f8c8e079a92ec36106b60872283c5070b4d496e33d86f2a4b3102c1b15257820a050292ac6090c161bca929c87b11cd494631f9194a49f243444a923a838f06d401b8243038d493608e832e924f06f4102c667040921e6493839f110e21e2925c34d2493248c435c90b10d5491e27d8736a48b23ec44b524391be23ee48788fa862f0c5c08f5241837e08b4014522180ba488291fc33f03e548f632e923b8852115a91cc42900d2116291bc83911fb23cc47e5235837a198c3125233910a1ff2918c2110cc601bc1004835810a20d4917c90f0ffd48b6470885b920a216a915c671245307c4913c88511b922be46388aea44b243442c5223a43222a2910c42908ae021444a890d0ff9487e24784751bb94876115829c8e6718943d487330b4d10f6213843ca43710a42295219921a225290bc5930b4a131a90ac1b5038d1cc63d48730a427109c316848108791cc639885a680770c14317803b0391484631684850ce5483e3ae87ba8f9b17a420a87cca41b16fc22184c6a4171e9c2f087890f9548260b783f9024e06523dec4090f4e1dbc3e547498e9218922bfc7a7081217743e5865f07ba16ec3de867b23f112f62ee9206897312e42bf84bca40f1e9c20487cca40b14dc901c7f7105548065e687d1179147fe8ff8d711ada1f446b751ffa3fe36bc3ea8daca3ff1f643ef8db0a3fb17143de51fb89521eac2f286e50f9a0eb434151f98f4a1eec3de872f0c7a18923f6c00d0fda1faa8fbc7a70ede1f2c2ca8736902f242c40b51f588261f3a8f9c7010c9a19d28f8c62f038d47be20787c8a3db141428985a6a3d7193437e8674a3d31db42fe8672a3a70e0c3ce400b801600048e951e78b7e132a8f2c7570f35478e1768364a3c3243446e51df820a05123e7c7a70f9d477621781bb00a600a28edc109028923fe2df85a691df243447747f18fe223fa72ece5f1cba169a8ecc83d11bd475e3238053089d47564638890907b243c41a47f58fea20f2147c177013d0a2e147828b077d474e316867323a3465c21f48bb91e622ea8e7c5b9237712942634827a376209a8e6c6410d81472e3d387cca3931e9c10286630cce1f3a8e3c667040547160de8204a387041c09f51c1820a04fa8dfc7dd196946f607482a2a377247c46451b98236045401441cf839e098a8dbc7a70bca1bc43e651b5837a19a410251b38b72131a8d8c88d100f241440348eb920a23aa8d7c3e3235b1e943de51ab921e222a8d4c6690405469e47589051119469646488b1923e22c28d1c81d1195213648a884c916f234445b47f78fee22d28d0c891118e20ea8c5c3d92315467e431890b103d45ce3039173111146761c5879c8f931e9c3e4519b80160004316843d233319cc8cbc88b121e237a8cac67b0d7d464e115829ea3231fe448c518f871e0d328c6c1bf03820efa8c5c22b04d123561f788d4a31321fc40ec9151039461e0e683df04c5218648a8860a30b10cc21a85a6a3071a34125518185da08ac1ef83bea2ff05b42da8180a2fb04340b148d585c60d32442c90d107d1fee3fd88848fd31fa446a860690ab23dc42a4851923e21428bdc105005145e627c851e92272454489517790fa45d648f8826905f2344417491d923e24728b9c90d11a91fe63fc8822a2e305b42d783c7030145be0b785d107e606528b6c6830772169a8b5c4a909b9) (ReplayFast.packedGroup 6 0x230632791e891231da404d90cd1f9a4bc4448805b1182083485f4891a5e21da47e690fb112241ac99893652206193c97792cf20a54bbe03d90fb23be0cdc1ab90bf036e4bbc0f95331a1f6200c998887b217e239c329867326d318ac31691010a1a43829b3c427087d224697890fb112242fc329936522064a54977c84910f6239c9778672a6cb1e4497848919f9a4bc43b48431013643340de807d0cd2083423391a90926052c1ac90e120a622448815331900621ec47392f10ed210c404d90cd21f606f403e8669041a119c8d4820109260d6414990e1220643fc316864f25ff1bf433852f19f9a436497f805500b2015c83592f120694bfe87d90d925fe440c327876926624d943348661217e43fc37e9280a6cb1da403d92ff220610c47e6846702ae124c82990e1112300cc44852ff813643347e692ff00b6016402b90bf20d640d41488204a5ff1da43328fcd21f6055c0a8905320d601ec9a5810509260514870833706c2109c3168033217e06dc32992ff03e54d360db81f2a62306dc3299310a5df18ac3c99100a5cf0a4c10252c9836e4bf414192c88ed31da487552c58ca24a823b4cfcd00ba026c8668769251f21ec4018be381f64a3c042420580f206f41b082048ed3227c87d819d8ca248ea04dcfcd21f61da4248819d0a4e4bbc8758be3013623040cd90bf0ca6054c835807b0a9e440c973815920a64b1419b91c1031e066481a927f00060212962c653036e07cc424887b23d3239c48491e883374d7c962409b97c63f343b4819d0a4e4bbc875843121f612441538ec91d8e087c0de807d02a641ac2a78357220646d4327826f02b2414c08291c1031e066c0cc903500ae4d34042802b251e00a40c3809b063a1b1a9a6d0fb10061ff443d890d11ce202490880cb21c202540288028a69317ec33852efa1f61244214865100ba116444e8895118e243447287fd26b24bbc880419da1f63f343b48491033a2f8c9a688c102a641ac9af90bf0ca64d24424887b11ce056482992110ce643849b0c62b0a3244029afc1bd26bd4d2687d8653036e07c49ae9348a69b2f8c0ce8fcd0ed20a9c10f807d02a641ac1ab91df26994b9e87d8803100221ec46388e7108e47cc9ae92e6833b3f343b4855d054e43ac2508be326c2087c87d8491183a14a4881852b20d60d6c2ae81430abe067460f53638b6e17da9b0d34d02a641ac03c835723bd4bee295845897c73f3496187699f9a43ec87c876925f610c45f187910f26230488191010e2e193c315872b0cde2374486883f12064d84969936308ce149c2a2876d20d60cdc1a39321217d4d8e2348493252e4382969c6690cc242fc87f92a7836e4a9a5f1d2fb21f23f3486c92d321b24bec21890f90ed23f340a8815720d6414c03d810524ae05142068199206a015c5f1857708cd2f8e81a90d9054e43ec32586650cd219841b290bf21fe0a9417682750e022f8c1bb9312a6c343ec03e8077217e4d7481a48c180b64d840de90be916b162445a890b11814d8602d8059217e41ac9afc35723514d7632992caa6af18b432687010ce14bee87c8fcd21f643ac23e92fb0f2644049ab9358a5f73f3486c815721f23f3487592fb20a54d6e38b8674a5f7017487d847d0a1e4bec870929724c54d663159262a6af017487d847d26ab1944955445791ba243444a8456a5c7199c97147699f9a43ec153821f044a1e443c983832206440438b864f0c561cac33788dd11ca24344638809112a240c400935521d610c403e8669236a09bc9ab846908ce149c2a287690eda41ac3e1805921fe136481a812701a14d5e03e866921f6440c327862b0e2e19bc2b5843111be243c44590fb0c56119c24992e121c14d5687d864f085211f402e8459062e149c8358079028a0414829805d21f611f4967c02f01094a5e019929191ca231c94b4891a1f6193c24990e1084e11a49678891118e23949485353a32e498a929c80324a619c29a8d253100547d637891f4a69f1c3433848db9092181c43d88daa69b056482944d789ae169a9a5c43100f6153c233534984ee4b9a474c90f11d1139625285a689c313842cb84e4a68f18dc39f5345921a2022478c90511e14d0e1208633096a4c2a9a0d22505614bb69769052a62706dc989533f8086024a47ac6d1109221ec47a5337a66e4362480c8490e7e21ec480533d8332050299dc27503e2210c482880d019e025c07b9010a67317948c2533782ae414a99ac0dd040121c648f8871073d4cce2348092a66341ac86c81511f994cbe14683bea59706dc965532d82561162995c5db0bed4ca63d78696a59f4bec96753278bf248ea992c3e306554c8e19e92d0a64306f48d44525a4fa033a290c5210b1a1492987c069261d4b1e03492c7247d4c7e07e90cca63b0f64131531b8efe155a98cd23b262f033c93d8898a62b03c481a531383e20acc912d225107d4c4619e81f2a60710bc0269302a5f7143c28892fb21c14c3e96092b7247d4c3625284e2833b16dc0ce85f6a47f06dc91f52db867e0cf496d9102a61719e434c51738cf245ca984c6170c3200a2983c353077d4c162148347062e4b4495bd2b711394c0e261844ea603177c2d352ff9082243c4458157259e414a963d2c710914bf632a923aa53f4a7c42452fb8c6e440297cc56b08cd4bde02e923aa5eb1dbc31252f38bf2)) (q (ReplayFast.packedGroup 6 0x4b0c46f9053121e4cfc8e0888b0432063c29e90cd000649fa408d03500c243ec3298431013609b4036846701fa239c33090cd0bf643fc13a870111ea4b4a406d0bf0862026c136806d06de24241b584672206198487f881121f24da440690352022004499e481186de026c136806d02b64cda069c0d300511816030809b04da204487d8653036e01b402380930432433413a8605257d212640890fb0ca606dc763809b1d92142c42481f2921309b42a791030a8a43e42a6852721f642fc329809b00da0dbc96d890900c240d4808804700864384829906b890a4b0a808c09301e60872484d0fb1022194c763809b1d924a3c91f8849890a2124870887b0a0a242495e91009f9b09dc380929303dd239e04d826d00da10c4233866121fe43ec329903501fa0184866870125264b4a406d0fb0ca60184141923f1092210c43d890511ce203433787011f9a4332471c66f0bf61b42408cec7013643ec764862b0c5a440428290e08a8308449af453da5de43ea285c653036e49dc0f9443f81361254870849721f211a422e90fb0ca60cdc04d826d00da051408292c320a509b604d90fb20d64cec21f90d9029a055482990f901e240d402f84572546440c1a0826d25321444880426d81364cec037843f21b241ac0aa90f904da053482980fd219a43ec078903500be115c95191030c9e19a421884670a7a15049b48ec71d92241c47988e30cde1c0487f84d10a16169a136c43f21b241ac0aa90f9013611a424b92df00ce43aa133c267074a09b2289c58f09c5141602384310c86113c289850509c91fae3ed8d188c0b026c02384311d8e43ec764870d0e0243f487f863f09a223fc227443f81364cec03781bd20d643ec9b582112206193c21f90f9266a115c21886692352125c1008337267e024c233826f01ba414c01580470082149c81a810321c2404404b8427019e202c408890f10f61fac4848605250d4cd604d933b042201bc0de906b00ce017c87590350cd24cd221fc09b20d610fc02f9314887f026c99d821100de41ac22b814f20a64cfc2348495087d4cee83590bf013603f486692ed267640d29b6c6f70cd94cee87d809b00ca194c0db933aa66f414c99f890381fa087221fd0fb21c218b42138457037a026c99b821123520cdc96f90f920d64dac881852d0c9e03dc80880f1007240d404b843f02464db446f88dd121e24343f58903001a1816302876c887f026c22b8071266e084407b901101e240d404b803921f618b421381bd0cd2080413780cb087e202a99bd2df21f241ac0aa90d8a65b025c067531f8dc61c9a97cc03d25dd4b7e83592df0136115c951910326d243ec97c93038c9e49dc94a52f9813643ec22b92a32206193c24b8071217e06f410886690402024c137804101ba404481a8097019e204443d88e726dd4b7e87d809b08ae4a8c881864f26d2436494790bf0136125c03884310cd24be2951c4970862150c1b551e18cf61af2400c65125be47849314457a66e43ec87592a321f211e432890cd263e4a8c87c845721f64334981906b21d611e40db86510852200298fc90d11ba4d6a981d0fb21d64a8c87c847908ae055444a930521b218ac881878f22014a8e04d931f013643ec875936908ae06dc32887170cde2374486883f03e209d498a52318c7e4c0a44ac1b70ca210a493188dd121a20fc44a932d03e54606205918088af43ec8758651013642fc037845708d211e423790f921c24da4023850d0126084410790d9219a143c829814d20d6436487d87970e2e1064102866f04de4a8a411c823073e234443b4203842201bc0de92310cc60a5414c8202a6c304149b0536fa17e43ec9b4936d8cda06f404d90fb0e2e1bf486690ff052648c29b4d36921f5115e04d931f21f643ac32884290e2e115c33a536b80de084428a536590f6212296fc1b7085220fc44a81f325be11629b0c36102894cde07e809a8407080c1a883bea45306dc8f9827724514cc625284caa5f7212443d88e725e31c5c33752ed81e2026a915c1b704ee1c0491552e3a44e19c2966c04709324a2294fc651253d200641f889503e607c422c833704ea149c40052c3807a48448cb92eea51f48fc93bd2270ce5471e0de8361238d47a69548670a3a316742ad4fcd819e025c07d9010912303d42704769837a080c1008351051514560de92e281373f3487d819b08d2122423e849121c243ac87c842f0136015402d8059217e41ac334927681373f3487d819b0912438424890f90a1e14547e690fb03361224870842f092243e423e90eb08d2026c86687690a8a01ec9478467217e192c33090ff1122212443d88e70f2644043158be38dfa19ba448c42f00f6119c33090ff036e192c0f981f1066e0a0c400d2cd02851da69768fcc8a2b3f3487d819b0912438424890f90a1e4cdc7e6419b9f9a066c85f805b21f6066c85f8653112243e404d90cd1f9a47a4829851521c24b0c47288c710022f8a28ad0fb084e18b401991d1242110fe487888b087d066e3b48515112243e404d90cd1f9a08340cd52ef884e18b421f52c3a1f64d84339528f841a4d7a8f4c89121f205647e65189a312106a460c42925f5145644890f925863f32283c5150a0d224604d90cd1f9a43ec3b488910a4e150c2a2910320d601640a890d923d24a3c46051e9866e0d1c85f820d2641) (q (ReplayFast.packedGroup 6 0x46d61c187930286179c271858f094a46d28fec6510e3248ec8fad22309e9475e81b848b2071471e860848b218545b6030827503e249f406851098e321c1c88350f7a19e122c86850f58f8e4adc40650d984ea025c32e90eaa0a340cc8078097217a432c13a806122da033c082927b028a210c19b81ec9da312c49094ecd8f3e1cbc3ce4a7d86ea33824a2c47508d643920bdc06d02f6024a297c1f3206e433c87090c08a53018c8704279a1b21f1a0bdc36f00da471c07e821d037a4424294806d000643dc8e380fd01ee13841b7821d0cc6460c48a905102f60d8410281430de2179c3c592650f1a18348da417ba1ea10a409090d120723b34768910b202a41540318659012e00d491d8899113e49ec06780cd04e609e40c7814102021fcc0dc8a7d0a5e065441487e7078205ec0c68944a1eb1c5481dc6510cea2374470921910ee48ec2798063095a3fdc25884b32062475c81d5051a1de4144829900f006a43c427988ab10ee46ac470921321be143487a91f18c5619da878c4ad096212cc86f90f123af18fc22751c9806a1fb2294d0f706de01b48e380fd043a06f488491c909c2198c1b780030a520d8410286f10f161cbc3cf4529a3ae14a4882815b20a914a632887190cea237490c923b2436018c81b85292081475e867815b209d4726876815b20a1471e1b7806d123e240a8dac44f0a45460e2ca859d09bd45b68659033217a414480781b704ea018401a8097019e202c93d884303da07c419b8601028a04043f650f780da03f41b7821d037a247c87b9109820a4a3426f8433095600a287bd16d00da000c07e836f01ee43dc23a846b20aa4394286910906620c242ba90d1043a247c2708003236a460c37182050f2d46d638d8002a1ef45b4036800301fa0dbc10e891f01ee43bc82990510902437c286833121ea0c242ba862b09c2000c8c186e3040a43dc32791a98e5619bc8ccd2430e7d460e2708663122a34442748d03094a499426585e50bce19ec0a181f70de545b61b7806d0006440e07e821d2203247c76350ff83e6413c81290e1209943f625880390c5a466490950fb866e1e2a87cc097050643ae067927d03e13b1e76390ed08ea4412870c7c70cba09d486cc89f26ca07c2866c293217f198c10049158b162452292c52503e9414e865871921dd40d60c79011866e050a7e6d05508ea4142764c8f10da13b1e245847321dd247e3348466922b163c26f4505892a14123b4c20d0ed1243e3299280921b194c915490b8c524d3a484c6532451241e329935a920b194c94748f78caa4b22479c1bd2391239e3d5916c91b30f4c8c148d580f24d82468c05726b9233e37d9342918f016c96548c5885e4a6a461c06926090c5e2148316917f01a499148bd836a47c22bfc7a5241d12f62bf84bc830305b40c0419182de06420cbc16f032d1ec63d087b0839706d40e541c9836a07220c1c16d030506160b6818482fb05b40be417f82da05fa21cc427087110ee213843a8883109c22048ad86e223520cac16f0329064e0b7819283eb06dc0fa41ed836e07b222cc42908b107c60db81f083df06dc0f747c58f461f1222dc42908b5221e24292f890df221c4374831910e20c2412c887104921ce468887290f72344467481991a220623f9c87b0fe5200e43d88028fdf231c3f7489d918e2272407c8c7101d229647b88a490c7242c431485d922a21723f3c9150fcd228e48a88a290eb247c43a4867923e219a445c8f3120d21de48288ac900b243c40242eb921a0baa006c90d0019181e46c86068b1323142c44875917a1622439c8c30b11217645f8588873f21dc1cf484990ea0e7a3f3c873073d0bae42e82ea801b1f9c00647ef8fde00323f9c7f3001920fe03192fc902301ec93c480d80d24b421b5c43106d520260dd925e8f9b1ea492341c78c6a071a3e5c7a724dd1f1e034923c8f7f1e948fe410b82ea042a39bc7a90e6d08d60df82348f771e9c3e347b98f4e1f2a100c1bd040107fe0de81fe831b05c40c641e78376079a0f2c1bb03c907860dd81e083c706ec0f141fd837a07f2341c7ab0d051ede3d287ba8c0b1e943dc45598f4a1eda233c43108cd0bde0e082f683bf06ec0ef419f82e6067a2a5c7a50f7d113e217844e8a7b01e48e345178bca47d222bc6652695114e207920a887f1e9c3e6432780fa46d2136c42f23ad07ce03180692055026e1d983ad06c9000e04d800321d6115c03193148317194421492af08a5027e19385588007026c136806d0862000c2a090d9013e125c87c815b20a604140de80430052025487d849521c218b4234845d26c2495c881818f0332193c81a867311ba243440480cd21f6026c13680030a82436404f849721f2056c829806d08ba4d84881864f08d2125400590e0813f026c136854121b219a40de843100da3b1c76484670a8a152c2a690f902b6414c0218105005203c407b84ab0b4e027c0c583b3074a1b1c28b832c800743ec04d8003092a438424b90f908d242fc329826d2586484482988dd020a243441f90fb0ca606dc04d826d00da117421f814103e606640309034800742fc40690d921f6194c0db8431013609b4036800321f24da42a2846711ce4a0c33080f3066e43fc7e690cc80074bb487d8653013609b4036903500c22044293854b0a9e153488186051092438419b84852422) (ReplayFast.packedGroup 6 0x29c3f65053a0a641863f990dca0a705543f99104a09b431c0aa904c822f045c085504da1a2433c32880f72476402444b92192356237476890c90a1a435481fc62b0ce540f6877905320793b4601c8ed0a07b022c07b900f21e213cc7ffc87711c219da7e6c06f123e3f34049804700823ffa7e6c06f123e41a4031820f20c5307638c86768a1310941d1836289e317c4278403588b600440018035204e40ac81c80650ca603f481687190a123074095934d1d93221495b4509806a0044815845b207203f4816850900053b1e8cb8438920704ac22c45098e32194c813808b010e142481987c71132486443b88dd09e6491c33884ad25fa40c2284c65300ca0dac9219041207a4a5413b890d108617ec764403588b6004401a850901fa2dbc96f4509806a116c008800301fa1422297c7150ce1142696f805f043a022c07b85090a5e115444c921910ee237448190c3200e42e432892b90e3242ec6bec4f30ce212b497e4903a1ea049c93e452f8a6214ac29789030f224312481d0f5025e49f2284d0ef217a432c807865320ed040e38a8676806b116c008800300e2490c233864b1206024c01580470082010c07e85090e4e00d48848d7c806b017c86890b92192402482781b7084e025c768810300692dbe7638945183a04a45b74ec7983a04ac601490380e2119c325924308b6004400185091206086407b90d322121c9c6becd7d025604a46958bb5128b179c3a0c40d033d1426837906120e6018414186ff03e2210c44288f111ba4d24368445b8006142422d902b00de247c914445b80221424813845b000648a481c921b00e20dac92186530a1a410481e903f068e1bfc315929324e51426284806f123e116c0088003128a4a1c0238093042248ac4a2850f1d8d149631887af0e81142628480031f9a41340018011250e017c07b80fd0a4a41dc911504d8ca619748774fcda17a11d48614ec7829a3f32292d01508ea403a284c45b0022000c038836b2486119c325906700be142404980470082483c82680971d8e0a0c292910b090243a2763d1070902439a284c0030022116c038924308ce192c833805f1d8e184c304821901ee435c10c8047089e142428784a509c6132c2ed85e707161c9c0d9818d07ca0fa435f5067a0ce41bc83090730a1a018437f828320ea18ac94981f09d8f01c4233864b24860dac763805f01fa087404980470082435e907904d241641de04b903b84ea43aa763d06520ce41bc830907320ee143403086ff050607d483a88850c562374337445b80063b1c22d91d69d8f01bc880445b8006116c81d8ec68a4b0d1c292503ba076011c03884670126192c10c80f721ed116e0018011220603f4969928f00be435c98284732182197445f916d108e2274094845aa60b05548765103a076011c038910301254bf6313844ea0c741bc83192f98ca21c64976d23b255219da96fd06100c241a48709062a5b70cf487a52d3a19e11cc86552d1837a00a2964c5f90879419e837848120cd4ae601c86511da24ae422c52b580723b4432892b4a587083c03790cc9fff3ffc837906920ce19440318039256a3b4295fc877111940ee81d90e30902441295ec8310b114ade46e86778cee17e433a52afa0a613ca94dc63f26614a662f4819ea1b717742fb50d7a1ae11cc86d528fa0da11cc8344ec59d863b142d35287a0de11d48345077867a0cfc83b5281a69a48f63f78846a44f12c421e51b5a64e10f2828c7190dfe40b4866903c806b00344444011a36a01b401a8011028a0cdc0a0923d0006011c020922709c2179c07e81a924ca414433182010dc6307c60d927f89da308293ec0630f8e226493d80cd01a2025c13a9008a0a3414460d90f523b548f600180350022011c02091b5244e01b4233891f2486192c0a0818f0bce03f427184a5247a3fdc81892798962306a91ed0d3183645b48ed522780da486c8268945012e119c48f864b241e01840a08145031e0cdc07e80cd241649ec13a884303e9476e80384b1217546d60458034a1ff465c92350f9a44e491a4a2c94521de120486f504da02a1204806503b891611fc8725035a48e18b401e81f391be05ee8d59366806b05ec0368003012603f407b91db209a00d410890dd218e1fcc86b4035a0a207cc85c803521ea43fc19b91de83e707cc81c87f38e3240ea0f9c1f3206a438481d90c2806b07cc214902d217240240db87c721ea025c01a889f066e1fcc0808144a09b000c2188467123e490c32586190c12087493c91b521a6442410e904d21f240dc81c90250cea41ac470923d2061413686090c3209a19d483588e1217648f643b844f238f12b427950f9a1a645b40c791c6a1a740b485c90d32012018487c51db80da024c07b80fd02f6000c8ed923d2452488c828847503e6430c86c9014a3b701b42188467248618648ed9279820a4a3401484ab09c5476e001806d01fa03dc049891f08ce192c87b821d0c12490c8da51c78706050a8dad1b50706476a87bd0f723ae471c030827503e2210c93d80cf012e40542459012a3eb47d43e3527780c24d72937c65303e140d68298719218619748b6903521e9497e27a88af11c9491e3168670a4871984233523d842248ae86e847521ad48a681c84752065488e865847521a1486e81c84812061483e86184812175482e86884812191)))) (q (q (ReplayFast.packedGroup 6 0x40c601f863b26ce0c14817c8930fea0722816cfcd0ce1409e03082750ca64c4a12ec25d03bd226e234849522a2459444d9160a04b09dc45d9158a02b1c648b05009a01242da809c64703c940260a7905e9fef0eb41344e398c8e078a6bec25503c52356287915091830cf428548bb89b2459a44dc65301d643f48114897a2c245448238813226618b4329867311be46ac76880f92045216601f93669027194c82a44cf90d20d32264c4c90b1e133a2b2c65d00d209dc13c45038cd20374100431d8d661c8a14dc62d26a63b42107c65108ea48ec44c921910ee23746be42038536198c8e24189820a034c92b4131853642fa068d0ff1da103362068366814f1e2c28187350215027e03388c080230334068801108d2000c0539033013e409c033820f10b240dc295889726d6410418b889b102622ec2708e391c6e01bc331820325d60cdc0a7902500860c742108189023e159408085eb0262063c0d94897819a027c8138859206e05548174859819a004424c90312072000c06880a72066027c107846910b1083e813806708d2083c81c92f92059027e06680d1112e029c001801111aa01bc24d804709c240dc29e8e391c6e198c10092eb05320a541ae8357077e40bc0ad879b013e409246ac469093240e442c9030912f0334053903301a2004423480030422083c81c902d0e3219dc46e9219112e40dc24c90310ca2002c91d48978aba1e7481788d520d1029e066801108d2000c24b9037014e40e242cc06f01ee3fdc2588ed1111a21dc82884f289e312b435e40cd80062164008846909e2225c24c80cd21ca018c80488a901ee4052807c403084922a601c84b1115122ae4278848915313cc45588a9235648648da500980062164008846909e2225c24c80cd0e364342066c063019917ee2fd904e819b194491d921911ba307407b80cc912f2164278806301a201bc0088469112e4414868809101ee405404b9009220e198c10092eb04de033c93d889908aa4b04295910b06c241ba804c063107e09ec98b489789e2004442c80630006034403784690ca248ec44c921924f6237444b8663012203dc100826f019e025c60e9008912f1144270485989e21144068806f041e433427044f181a20044234800309e2157424b9063112e03dc8078ed10962223443b92af00de083c86680f921e6403c37f880a89e30044234800309e243bc05390ec89e303f40088469000613c48318897219e1c64809867689e3034442c806f0cd20804008849501fa11a400180f709e243948689015007212c438d84f3115610ee8d5843a89e30044234800309e21c6486086e30cee40ec92f50c18006004423484f10e3219dc470887709ea1c9c81d44f1a192402476884b1111a21dc27850bda32e19da85dc8df0cd9418690c9060a173166c2d284dea09f09ec368502b8ca218b495650118c261af2803c5e7033d225e87784972209202e76884b121ad07d68cb866c81a303448158003002203f440590330cba40b42348897206e126481c81f52061225e068902b0006004407e880b206640b4234871b0be247d2405d02d08d2125481c90310ca607d638c924711be46ac86940d181fa004423480031016018c06890b903ea430424c90c32176194438c862d257507d6008880b0006034407e90b908d2430c03186510e3248ec44c88770be213d2068c01108d2202c3e3889f26ca226493d865d00c6114407e889704ea03440fa9007024e4b7a44bc0fd002211a440580030f8e434490c88dd0cba225c86784990fe6432244bc0fd002211a4405800308a2225c96f852b08d21f1c44d88bb0be2159244bc7c7112e06dc031842900da03dc93e9009031e025c92b8141209e04048e45007a0220342405c0fd002211a4001880b217242f424a90c301ee42ec38c91db200e13cc95f8ed0a1c718cc04b80390482432e05691b1087940ee2af8c329017000c00880fd101611a4865480b88d2125407b880aa01b194c81d480b80c2438c40586530e3249dc81d8885012e2374923900c901709d403090e5202a025c01c84b1019e202c8d5843d0bf240ea871d0d12192402432990fd21a1437e2f581b2a023063c80881f4a197432c76490eea1bb12bc90950d7a57e13ca831d0d7092e418a86bd0ed092a438a2dcc5b90bed435625284c4a1a73b4407b8ff6a18f1c3c27950c580ca4c42191c3230a3541d643a881aa027237c8d58ed101ee404a839c62d260541a60ad9024a0cf16dc28e50638932437a830c8dd248d415693b871921f1414e7e68676a09b19449764ec9a4ee1c64764503d830e0a3a7ffd23b0dfe47a27e6c8dd16df48643e34859812200423f9c715248d1fb6314870b0ce1180e19b850a88b719ec46241258c5a142a053c7150be200d67ff84f48023000c008845b006a01bc48f80a7204e40cc0928093008e01048188ff72072019c95a412580de247c81980670422083c81c902f205a194438c867711be23748d5921908b214ac81b80f71fee3b44818814d0a1e4092053c03508b600440018fcd014e2dba066d0d121924ad480440a78006004422d80351f9a017c037891f0422083c81e904d011603dc8299061029a017c3f9901520aa1c6c0538455113221dc27984b10a1e4392053c05f0e36025c214812502520334405934524f621644548899083213cc91d82b50c06) (q (ReplayFast.packedGroup 6 0x20e233ac02d00ae02122a0c6750a81434e104935e8a8343a485b90d30a82408c8b391650c9a00d47fa90ed00aa016c02b805d222a411c8ac91610dfe03448a890f122c6066487750f18a8a124c48f50ef806a3fd40ac815d20be450c1ab91c0a1db434c01a8ff50a82408c875c02d010943a686980351fea1504811802d00b2021433ad0d322ce4594326928b11ca458437f8674a1cf084c19081e4a1cb00b432686ff21b3494c04250d3a2ca433e01a90cb1fe915068b280351fea1504865c48f22c117ee256843c8a8345942fd910d0c5e459c32690cb0a824a2c47292fea19700d47fa805701da411a2a0c5411fff00d40428ff48bf7150401a8ff501da411c02b808501da411c8b391650c9a1ff49458fff11de239489987010bf619c2864c20922853ffe01a8ff500ae012c8b291670ffa4a2c44288e51ffe4454861c28324dd15068b09165005600d47fa8031221a00cc8a8802f20be14648b4862b0a8245648b3864d0dfe19c4470887709e612b4136849322c6054c0ae90b7228643060c3810520ef0c7c08f4541a2ce459432680351fea114402e9221005600cc017915120be458437f88d5041e18ac2a084a09fff459c8b2864d04aa081c0f186270ce523563268ffe89af00d47fa848d090623548b144d389a6135a837c657254d41a618f81e4a0ab0c1c82a506382ae450a82ac6390391414644988030109402631d9226915319543b4c02d2441129e25386828c170bb41b3431b806a0c6c7fa454d8cae016c1418355810a48cc0f8431b8906458212ec25d216d0c5644e923a853700d47fa81510296450c18f905e851719a41004211842209540f192670c12182c18a87690516005c0ff823506aa0efa12ec14b20bd084618d825c806b03dc01a829b2286084488a80fd226622a485b806522ca194c10b910d204600dc11e88bd10662214965904703e209dc8b3883d11be153426c915922c222ee38c84750ce100d68b09023006a03f489990091176024c2348497093245648a891650e32194406848bba04603f48998047008a45448868267047a22ea804c0fd22660154038806f00d6456488a90d9208d22a6811803501fa44cc45492cd22a24024234916122ca40ce2588ed10e32435a812c87709e54026811803511524b348a880fd22664a24022910d04ce08f48b088bb896213245ec48a98536450c07e9133042e08448869165222a18bc11e8653107220cc41b883d110a216c46f9277208e458438c8671056211d4812489780c241da14dc29b22c920e601b823d2429150628891688a57019419e934c853703f4899829b222a00d4329852b22b240542a6866f11ba221493b8541208e019426c90b722ce151413b81ef066e4a0a2a6c0350c5a18ac8a8850d22d11506329927703e2411c13b88ba8a57153401a854122a214348b4862b0536445432980fd226614ac339454185364454282c0690ca618b423792ac853700d48b28505092e12648ac91510c5a0a6a282c505041644342a08035060e45a4286915101fa44cc8b2901522c2120433b88df23563b448194541a2ca1414105910d006a225c8a885410a1e417a2a0c0350a0a082c88680fd2266459444b91510a1a45a4317803b107220f447e88df22c21c6433785ff0e7d1416282806f267e417c2a08309060a45a488680450c8a07922a0c06f22ca024c023804522a2225c8864505a2ca00d42a0850d22a20be4037836f0c5a225c88680450416141244bc62d01fa44cc01f81c9107a405446f8677090245822a0c2f906de03f489991690a82443431c9165202a458444b9151007e12040e491d90ced225e01a850f0661153623a91608a8345a4037836f006a011410591650c561416282915901260a6e328803508d21264931916122a2237414d9219204603ac823806324751416105804500de125c334932125120804176840b06cd00d67de8fbb006a4434022850500e2153444b9115264222a433482012302078c322879b0a0a458c01a910d1152225c88a831f0a824022454c897222a03f489991650a0a458438c88a90a9a01c401a910d008a077c0f282370c120804827c26f20830ac444dd22d0ced225e2829041092a4594454889b112d410628280710a9a00d48869037808a024a636c0bd099122a62a6850500e200d48868045266515368b191650a9a122c8b0454d81fa44cc01a910d22ca405410591150cee14ae46e888524ee14aa282c50522b200d4886916301fa44cc07880f7208e4584811806308e645943288719247622a444c915110ee471c13645058a0a4562295c0f1208d141623480fd226645948b087190ca203c4823806325d9062e41e90ba806b03c48b080fd226614ac85b9047206e070c8b1803501ee408c133823d0a0a4564239855f22ca18bc0c54505a2c603f48998fbd1f7612542b1855f18da153428291151d924592282c5410a0a1e6a01ad16522c603f4899848b0e3200d281dc8e50ced2f6e27c93008a5703dc8239037038603f4899902304ce08f45ed91610a5601c4023916301fa44cc0aa9143012608448b2911509163b22295c12122c645642ab852b08e631b25edc0fd2266408c11e81c304ce048481b9163092a02448ac85570a562f6a81cc5bf266140de8a8803f0c76458c07e913301e203dc8239161204611fc11e84b1012e432a819c0f72045) (ReplayFast.packedGroup 6 0x164c2d2842f099a4bf42c985a5085e133411f89d925fe38442578e18a5ff10bc97f5301907a237c33752fd8c1e10c421792fd0482276497fc4b509663d2a97ece111c2a380c31981e3041636e470f803309121c3432881f30ce14be67138e230c520e9c1dc82691c1205d41d781771c0a0a7c13b89cd047e380c0dd91dd005238442188e1500d211bc48649cd82ea05dc4e689cb00514bb611f8e02a5bf05dc0ba91dd1c2201140278db91bfa122481a52d38252064a966c5c1257f0f8c2bf52b9823a0e3295bc0a903054ad610f81bb0052075c312469f8d3e1aac31252b390d62202957c7ab0cfe169a956c1bf037a0a72953c5af20bd4a8609a813900514a3e2e787a302da16bc42e43298652494a933c23105451d6e354869d0c491d2e3a5875b0c49093e2e685cf1ad50926127839104914746161926689cf177c8e884e6a50f45347f7847122a949f62e1874f24bd499e0fb82a0a4bf0fa43db51618b924582913c3c50552489a929c64503cd492637882a0854b1ddc2f087b885430a941d682a0a45b037437182c9054548ae3bb87caa4531ddc28b52278452092a911c6af0989486e0fb8368a41f1b84905c413239547d633381fea3d30f748d651db80ea07f28ecd32109c1475e255828ea39319040f146158c2a4aca8e3c239061946d692487c4a363179490351918c8207828c0c7790f7145ee3f388690691215e4178856a2db458c8c88184a2d307a410e51678c8a19042a5516584520aac12551638d2616c43d8516187d246b2187c39904720c3a8acc6e124d1454625580d5051d450e35686a10c4944261f39108a22b02d488a513384560aec06e86f108260a8a88ac0af00514436176832ea21721ac41551098b76432a883c66303fd44160e6832ca20713e42a950ff821a0cba867c2710695432e35891aca0f71acc05e82689093212442a828690f31e8c3b382e310f12e161ff84011709417e08881809fff0eb4132487990f21f127fac2e310e13f3e180824c9f93013c0ef4fc783ee0a7244ec89d1f9201a40338fc69f9322747e780651f91227602c805b00ba41ea2a0c63b10710c6e039917a853704148ee4103906a20e201ac1030a8200d47fa829b00ba0c6a14dc1030a820c6c8b28651006a3fd423e8fff00664544017905f247600d47fa916508fa194444e88e5053645927ffc0351fea459423e865125423ffa860c075040542de31780310ffe1ff441e8885117a072493783cb0452411a831c031106a43f2823c65300b649bc9a682e307ee0a2442a8848a047194c31787190ce1405660681b1183d135e2ee87b8863713648ac419983320522098c0750261040e18d80351fea411c02b84d722a200cc042928b11ca040c8b2884b8c5a19ca081c103222a194c8b2452f8ca6484218dc4d706364542140c62f0062194c02b87ff0ffa20f444288bd03922344937934d05c60f2c13e828110e2212c12544d78a5e135c28791629f7b21dc38a84f289af14bc8b084d71f7a4054811852f00a200d47fa904700ae02140a9815d006242dc8a190c122193ef601a8ff5251623948b284911f7940562978103222a411c01a8ff522ca194c28c91690c5640548b184910cea4d4433950158a1e14ba7dec103222a194c297829b8ce618ac14d452f806a3fd482f852f20c53eee017848726cd1fce02581e28a5f417c8b28fbb2266040c88a8653006a3fd4017904700ae433c042928b11ca45843f991510a5e189c317862b221a45a402990e69f77040c88a80351fea00bc823805724ee211c94590cb0109040e081916490b302140bdc17b0ffd0a6602580fe852b17943dc425d8e2e19da081d015006a3fd42a086630206417c12e821120c5097601a8ff502060972108c07906ae4baa081d0cf202a00d47fa90470a82198c02b8fbd1f76040c03c820125d60a6414a835706ba0efc8a18211221a00c431780850ffe46ac41e885920aa454414dc51922d10846027832503be0f943634103a19e405401a8ff5208e015c85b82110536040c0158031006644348099150820700d47fa904700ae040c89990ff202a433c85b8211053602143ff883d220a443488190fd117a408c11b910722a2061c08f801f22c2030c38c84431841441e86780351fea411c02b80850ffe441488691ab042245a43158858a20b433c01a8ff5208e015c04287ff2356405485b8211053645a4315804f03ca191c9b39150853745a431582f9220e1ffc41e910503920a6a882c035220a3fd2883c0351fea0214882c03105370a6c8865103806a3fd402480512046454487e848910764a2c33a50c9809e191419481e4842342dc01a8ff50a22084280ad0cf006a3fd48238057020644cc864915100664052880c8b30a65432601a8ff5208e040c8998057219e00d47fa90c9202b021494588e5202a19da864d0cf006a3fd4017905f22c21c6428790c8a1ff040c39450c9a2c640ec01a8ff5010a00c40ae90c9221943f63178838a0774a2c81d50f985ee18340f250f78ca211f401890f38c5e4362340c681046908460a991628207459482380351fea040c86580351fea015c33a9023042244340188084842315041498663006a3fd47de8fbb040e012c100821100f2450c0a890b6820700d47fa90cb020543be37a8676a1db103c3dc4103a2c24a2c4728102a1d318bc32687010316))) (q (ReplayFast.packedGroup 6 0x438c389872918f1438e02e8451010205d40bb8f830e1a43dc23e800318d6477424e50e180ba12cc98b8f8300a61c3487b8002a0a313647b34ec382e204445824e898b2616842914c45a0a210f25bdc4b521c523b647691d50879020e1dc83af0106275606e82a28df71bec02980471b911bee6eb80451d81195674e8f2908830d5c93a410f80a2399c0ba817302ae052c75f8e91014b0d5c09f4083862a0e9c1dc82690caa4bb422086fb13aa020c6e480a521c23aea052c65513aa020c6228dc9074e0ee4134831508821bec976802b16f6029408791c493cb216c20c82b4821f00ac6e482251d9e0d5c7488059021e0214244814b1d820144733410f8c521bec33c87ff11d21a642598002814b192c3348ec31d9e0174314847d21b1020e31a8c4513aa0e9c1dc8269062a195422086fb0cf24bb40e3883711d61a642598ddf188a0e9c1dc8269062a1954220867925da1bec31a81c7106e23ac34c84b310764c5c0da92ed062a00ac1d383b904d205c40288e7b0e462c2c052808308d243a47c1408393ca05c45858c71021e020c3f74c4593aa0e9c1dc8269062a195422092ed0056380c6dc8635242a20cc4428c451c0a016c8374c458df6380c31a802b242a20f446f8e1f0c9a19c4244847d0922384470a8e1d00a243c46fe814b1c012dee3918bde93ab0e9c1dc8269062a195422092ed13aa380c31a80470df619e40158b7b242927562c985a5062a011c26683a7077209a432a84410df619e497689d50c6a071c5bdc83711d64c5c34c49d984f60ac24eac0471d8212d447ac08b17b111069768ed50c6a389c01585a50b26071c41b883b100e4754220804700a237bc74484cb1f1612cc2d281750b36164c2d08173188a2dec05680c71cba05640a58f9b1d6613742a2933c8883389c0158f5b096a110232ac315074e0ee413485a502ea05c42c9817723ba013c26686551eb6389c74484b504822c145ec81d30222313a32ac5930b4a05dc0ba91dd099a0c5402283a7077209a433c86fb11ea27546dc86551c0a080432592df1c3d275637d824113aa12d43918c7893ab09046eb89d51dbe08043348f471ea6017423e862921ca3d2a4eac27717a923d637d804f008a05dc0ba91dd005623d412089d51bae39cc4ec8edf21c309dc32b805b056248940f849d982ee05d48ee820902ae3ca24eac4b50c66233c4768937a3aa110247ac6fb1c3e193496f465584ee195c02d88f503e10c561d383b904d216940ba859302ee0c544ea81bb0386477495a90e1005213344ec865504824bf497c8e1e8cab10c42c985a5099a0ee40b883af1c463ecc7ab8f710caa0a7c779827713fa02a449b46558caa00e41058deb1f4611c402e80850e024d4492349d9874e0ee413489d502ee05d42c985a523ba13344ec9305074e0ee413485930b4a05dc0ba89d523ba13344ec81bb005243840e18315075e4bf414f92d12605275618a83a7077209a40ba83af02ee493c99392ed13b2275414f81bd005210bc98b842f260b388c9828f5693ab4bb44ec817502ee273498192d11f663b4c13b80371de606f401489d51f454b464e689d90b4a05d42cd817709663e2c26e827708624b447735303939a05d40bb8e231c4e09dc70281bd005210bc98b52eda6064bb47115303847a090476952ffa5fe09ec13a8ef6a5ff16942cd85930b4238ec13b8e5ca49f0e9c1dc82690b4a164c78d924f1c110c561d383b904d216942c983151e363824870924f89963af412189d909663c3a870ce091e360e9c1dc82690b4a05d42c981770376477495a8029099a3c1c21884b50c6600e478590e114f610f404888931b9e200c98150e188de3c5a18ac3a7077209a42d28175075e164c0bb92ff062a493c14e93230376477401484cd08624d0c7028dfb1c22385403090e108de387a9a1c24126962732991c3af074e0ee413492ff249e0a7418a85a502ea164c0bb934304824c8c4e68029085e13349a5c9d9096a4d2676f82751c894d0e7028dfb1c0609d411f89cca6470c5412083a7077209a418a924f25fe266c30885a50b36164c26584df13b24c8c98b533b8b364cce21884dea56b05d40bb9332a49f0c541d383b904d24bfc2d28593099613640ba8177256a09044ec9317096610bc8ee8ee71ece00a4001865d00d218440e3844f106611a492752b582ea05dc99d8e03047e276498b842f0052188c30886190c3e266c227809125694cee26c8e151c3205d40bb81bb23ba00a4708931708d626cc53d93378122127299ad23301094cce0f181bb0c1e00a24ecc17502ee275c4ec8028a62f4c5c25984af1c214c5e70c84b51e950c561d383b904d24bfc0ba81771c463bcc18a802903761844769823d13364c5c7ab93231ee2197471181bb1da608f44cd80370c224c9c2278469244202446f553278b4a164c26553238b4a164c99184cb089d4c8e24a821ea62f0e9c1dc826903763b4c711823d0b4a164c21b84cd260a275a988c091043d0c561d383b904d24bfc7d18ef308623dc4034865d085e3d5c237862d062a197447288bb1f0d4bfe2d281750b2605dc0de8029085e10c430784cd25fe388c7ab8f7100724c4476981e3041637ac7d1931589124c4e3289220a62310bc7ab823d13b24c162588f8693ab10c47b8842f1eae11bc45e89d5133a20ec048928b1bd64c0e02e8084a5ff) (q (ReplayFast.packedGroup 6 0x2631f800902ee05d48ee80a52516239433b871900050296016817502e602140ae815300b63afc74880a51d750026016823d21fa418c8748837107620f4004805d100e4a2c46f80ad0cee12b437a87190d82221c33d8f74829f053c047443b8876198c32f8efe88773f043338ef6829f053c94588e504b9053e21d814f0c5a15b48d588df0cee4d5c9088ec324c61c643298f31110e38547ba8f7b1dc619d41ac90c11c91221e70c8f8b0cea1364726456d80664bba21dc14f1b72374c21d864b0c9e194c6fb8dcb06b214548e2820904de372411e8717208110ee01c862d03e619ca0a7c62d029e19cc46f91ab02ba36e401c9366829f053c46f815d064719dc38c8dde829f194c328817502ee46ac41e888702ba36e46ed8dcb1b8215040de8dc9009e10c401441238cf648d2047c08f02463c0c49b8f17011e048c70483b9074e3c4c19181bb037a098c75e8ed9043a00dc3178653029e26ac339899b11be237405491ab0ada10f478584951e0d0c8e78b808f02463c0c78983230aba05d40bb8029085e10c424d842f1e0e3c5c0478f131c1216942c98f0f098e12c453d4323808e01140218f071d7a40c4736414f82e224c2091c08f1e2e05d40b98123028204fc19b835706b63b64792814f1d123ecc2858ec300b6237c6e791ab0875053e2d0855d0b361544218817502ee3c4c01481bb1d7a18bc285805b00c2373c0788e3e8247023c0ba81771d2e313c0a7842f024600a40de8ed8829f15740a7817502e2164c2d08323023d048e74b80651e2e194c0478c4f1e2638241dc8175074e05dc21791dd0052098c75e80370c5e048c0a98dcf092a2254785412380ca06dc0b88173125a251c4e9897b0146048c09392809e27122c7874c4f989e023a744c491090a373c0238f06989f3a5c6278043029f053c7364c4f9d2e054c6e7443b808e010c78388871cd9023e78b843b011e313c6e7848f1e1d313e0238f0709023c3a578c17502e615140a0408f9e2e10ec7d9802b1c1216940b88593189e011c02280431e0e3af47368f0f098e3b4425888930fea07240888af1011e2d0a627cf1708763ecc0158f131c12373c62780851d123c847814fb38c5a18bc78380531d793c8679087911e493c8694588e51d87193c3394e898ffe20f48d58e891e0e3b447874e8980a6014475e803b1cd9313e0ba817300ba016c02c8f0b1db23a5c878854502920d847838f0f1e4a12c4327919a88773c4c78b8e0901060ee40ba83a702ee3c3c6278029037606f4308861f04c63af476c80370c5e194c7448ec3087619c446f883d0392143c2868e6d06163c8221dc43b08d211d4785856b08cd3b0e78b87151e1d3a267878e090b4a164c78384c70902034437a86c0989f3c3c78b8e09085e3c1c38a8ed1111a21dc258848109e524de0ae8dce91eb1d3c3db456d837a3b64034865d02ea05cc4429219013e116474b852702920cdc406443b82ea05dc98443158c261b120e5c08b1835071e042843b0ffd020e18a80831e3638240e58f0700a63af412180471b9e00ac0e388371076201c9458f171e1e12cc24780ad001202120f0c6f70cdd072e0418e091e360c541d383b904d216942c984370c6612d426681cb04863af4022804f1b9e39b40f081591e25078602780451b9e10dc01585930b4215b447a843d1112221449b81e1160b19142914937809e39b40228dcf02ea05cc0a581571d2e3c0c93a814104120cdc2a28ed9101a3c2a2b6c0451b9e23d40e98c1b009e39b40228dcf02ea05c40b9814b02ae3a5c781927502820de42b681b28397164c2d28437099a020c7048f1b096a0c541d383b904d2072c022804f1b9e39b449b81571e0524de49b8e6d06423b0c6274937886e3a220e5c5930b4a10dc26680831c123c6c25a8633062a00ac1d383b904d2072c6e78ebd096a18cc0e3883b23aa10f447ac4831e1d072e75e8171160a00ac0218e6d0222072c49b883a8df7031485c46358b36137a041c083074e0ee413483150c6a3d5c37d8deb008a010c74292ed0b2616942668e231f0e12c496f46fb81060c5431a8f571c4600ac7d184890df64c547b884d91f661c0432680d11f0d1bee04183150c6a3d5c7118fa30912396433a87ff23563b447c346358056014c023805125da3b4c6f58e8502b23e5c0a58eaf1f4622f4419888502ea05cc0ab927502823cec19b854506ae3dc44068ef281070c5404186350b42164c02380430a3918d6041831520a218d4968469b812e02b231acde304820e9c1dc82690b4a166c2c984cb1bbe12cc2fb85f118ed020e1d383b904d20c54041905125a2090401585a50b2623d42658ddf0e2612cc07f92f90df6375c31a81c7106e23ac34d850d0f5e37ca97cc24109661c4c31992f908d2436297ccc6b09b211ac6ed48f5a5a216942c98047099a011c120931711e94b7e02380431d1205c458281110eae313a968c02b1b72011c0228e1125da380c70f88bd1076475486e8e18a1b3435c21e5051a0a2436470a808121c6020a86cd051062a00ac70f805d0e1a18a423e865121b1438625a848908794146040808321c24144259924f9ece438e26c80fea0a343842d28593099602040418315074e0ee413480ff20a20904040922518d6438c26c849ca44b123c26c8f6ca1c7112463550e18b4a164c2658241062a0e9c1dc826921c2) (ReplayFast.packedGroup 6 0x38bc4e5c64f206926ae0218dfd1c060e9c1da8e0d06560c140468bf6933b002405181bd1c3a3844047820b1c3e380c045803f0c5a12040ba8177005210c470a865103e622ea281c0090146140c2d2859b09ba06f40ba8177126b10c404580288a07028c1dc83af0a060972407c43109b9150670c823d0005033e6358e10814727f41d383b91686098c4d58009011e020c4fd80a325fe033c11e880f21fa20dc41d885b23aa150476893488a8318fc02381030122113c70e85410dea1b7c35789ed13ce1f5415a480f9caa09d477740cf9d7609d471b40a3811e27ec1d783b9053a0e9c5a1826302e226744e58935047a028c75d8e3700c2033c40788471d7649dc767499d9356023c4fd83af07720a744ce83a71686098c00485a502ea164c0bb8e1d098e37ec4e6802917aa08f476084811d9d2f560458bd49c3b05d40bb842f008e00a26fdc9ab075e0ee414e899d001216940ba859302ee131c4e68029011a022c5f349fb933a26ac004808f02ea05dc70a8e051bf610c44fd8029008e384474888131c3d27ee2cd85a5001226ac1d783b9053a267470a808f1c0a37ec13a84e3133e024492189fb1c3e05c40b9848b0e32409c70e84170ace06ca748ce110902387a67bc6e3053d31ae11e8ec08c6b16942288634968700242d281750b3605dc0dd8045005210c426f89fd81e200224e6c4310012023c70a8f47096203c42188ee307720ebc14e8e4904ea27f24d5c00902ea05dc4ce8f67086226ac0dd8045005126ae7738e190012023c1dc83a7075e098c001823d01e20a74726827517aa022c4e6499d88a200242d2859b12f703c426f410382ea05dc4cd899d0051014637a82b1056608dc11e841900063cc4022821725690026047800900a2040a4a3c0850ffe46ac979843c8a831c6c4f141c79eb639140988ede820705d40bb8e1f1bce3e0c7b6802d08ee01742a08103047a3b3c8ee81c71ea5040e70f8de71f063db42a084770b4a05d40b8859302ee040c76781bb23ba131c24e8b4318d629ec014804f03b23a040888cf68207017423b802d0205150602e8477005a05d40bb84b11ea647747678103a5e6040a028c0091356379c2a0817702ea10c40de802900a23a040a58eab21e2251a2a0c08f00123e0c6f38e1f02ee05d421889ab037a00a40158f530a823b3c0278e8112f6052c755497b82ee05d421881bd005200ac70f8f830a823b3c0278e8121a625ea2a0c4830a813a263a187368a070a2c28182a29cf71dfc1b34c4f82b23baa542c085246641ba4e9c7430f6d15062a091a1201126ae004808f1c3e379c7c18eef1356438c7d349ab80b600b40ba81770e0e09dc8378843108e216c94582b1010a08f42418ecf23ba3d4a4bdc1571e6d251e0ac8f92926f1104755492d805a00cc708488786fa0cba2b6c031005a380a101c04f0651074e04b9318814b05041b34009814a00240e98ddf08ea438c6ed41d380120294247847d249d0296004817502ee02948ee810f821e12242478f4a821f377c2408dd6814b002404780a502ea05dc2488489091e11f47a58f7f1c323e2c0018f67085e1c0411e90fd106e216c15882771dce06f487880291d4a01440a58e7a814b36e46f78dc90e021934317930121f9002604780a50012043c70e8e190e3215b449b8e030c5e00c4496928b11ca19c432690e31c4d043e04780a5021e080c38b81d28407438c2d2859302ee05d408791dd098e023c05289470012080c38c88871e9e128c2588d78910f023c00480a5021e080c38c817702ea06ec2188029009e47744e98e7302962bc474e420382ee05d48ee8f7f1f163d2c38089d2821f023c0528009110e080c08789ab189d043e04780a5110e080c2188947001205d40bb8ecb00061c644bd8ed50c9a03447608493150a3084014810f043d25ee04780a5110e438c1014947811e029400486f5128e00b44bd81d32626080e2d2859b0b261684762906321d2016c02b80591eea3b8c7248ea10262080c1ab82249cdb3d1c1918ec083a700b42d281750b2605dc8ee84c7093a074c728d3131e8d074e01681d31ece194402e889483a706ec0ba817102ee12c40688a7b18362d0c328802903a6013c67b81111ced25ee052808f0012251c0ba85930b4205dc218897b189e3b2c0dd91dd0052013c28e4c4fa0c643a402b8f9b09b239424bdc009014a251c4bd87268c37186c36249d38862313c46f91ab13a63b440a58af11d49313e9ab880b1f1525ee37a903b12f5274e0ba817703764774014804f1cf63b44739497b805a19d4042805915e225ea4d5d06321d2015c02c8af11d6625ee26c8e32928f1bd470e856d126e380c018892d25162394877492d810a016449649378ada10c40ba8177037600a40278dfd029624b65788e008adb05d40bb8e150ada194402e91dd1c2200cc44ad291248d221e01693128adb380c70a832380ba43da12ec5a50b3613720a7c069121902966dc80a51bae023c8198dde814b36e4047817502ee0292004c08f02ea05dc0a780091b72375c052d1dd1b9243f441e88df0645002604780091c22097401688df11ca20f494590fd010a3b040ae815300ba016c7948e9d1e8e434c76f4009811e020c1dc8175074e05c40bb91dd04c60024701862f0062029446f883d03920be40a981591c0237f4056c0510d8d029633b87191c31))))) (q (q (q (ReplayFast.packedGroup 6 0x38040a8808d1c1926760048055107224d403a86f514f226dc4ce92dd1ddd29e67b68e151ece27f6016848f13f740ec04249cd8b360ebc3dc49b78ca211f491049ab8c5a10f222dc45b1f5525b64b6847d133b11dc7c1496d9eda123c7b34935907242e244aceef1dee4d5c76f48398102002403b80fe8a83012c2a0483580a601023c4c78906d91fc63f893468a83190413081e2825b0e9c2c986c30d8218f43db40cb80d642e2041c0f70011010612b91c8801b3e1c020800d01ee388a020cdeb025a0104217800d1c4601342a086fb1de637ac0418e5900ae032c76980311b6e05ac04282811f451bee0ba8177037a01f40144541810642e2020c0cb1da63d5c31d803f0b26169426280831cb20034711817102ee01046f5848300ae02140e587ff046e46ac06180491d0a055c7dd92a51e763e5c3c98fb680830ee41d3817102ee010407c82650185072e31d803f106a4852065c00d1c4605d40bb81bb0096032c7798541039647740148f5708623dc437d80eb1bd620de01992dc8df700347118177009616940ba81cb03764cec01441cb801a388c0e586fb01da39620e5c54101963bcc0068e23009616940b8859302ee01dc72c81cb1eae131406182551e36204c7d141cb80f63abc03b8e5900e237ac02a854101963bcc0068e2307720ebc41b81cb04aa3c6c14e827517ce124c0a98f96906f3964757854101963bcc0068e2300963e8c0a88f3b04263c6c13a88d10e32210c423885b25160ac40428237005e202418f8e848a8315040968dea8a8315040388f7108ea3e8a2a0c00d1c46012c0dd817502ee477401484311eae11ac7b840cb8b4a166c0658075106d072e02585a502e2164c0bb80c31c721312065c00d1c46012c0dd85a502ea166c0bb80290862137c041c00d01da388a006c0a1001a39640e580cb10723bcc03a8083040e1502065c1cb019637ac2d285930142132c234848304da3d5a41ccfa3019637ac016805b010a1ff490c88850ffe46ac0e5800d1cb205d40bb86531da24d347ab91dd00ee01cc7b889031d5d072e0658deb005a00346db816b1da63e8c247862f03963bcc02d90e5010a418c85b41cb801a39640508075039515061488075219a15020e5c0f5010503ce02d80848197003472c80a101e500360e585a50b260284265800d1bd6166c06284df01963d5c25884691f463b447de888c839716942c980a1099600346f5859b018a137c0658f57096201c4218817502ee20e40148fa3096212040e5483994f212047d140cb80e2011c70e84950c22113a006c0c50b4a02842cd800d0196002441bc07d09bd032e06285a50b36138c0658f3b001a00b40968837040e19d47698fa30ffe46ac41e900920aa00ec7ab8fb70a323a1241bd0cd00f2054475740cb801a03142d2859b09c6083406285a50b360a4c14584de801b04b433a9233012e015c77980cb1d5e00b433a87ff0ffa46ac90c800d0f8e09d47b88f1b106e49cc7d14837805a16942c980a109960cf479d8fa31da23d5c41b8ed30e2a202a41bc5930b42084c13680530c8e124c300d0e703ca0c7c28f40cb9de6015c09686750ffa1804442934d066e032a300c6531f4504b62478fa281971ff490c817502e61f1c7b8807b027d00360db9345110a07c40f680cb0c0204b4006480b891e194c87947f58bae065a079c06b01e6020a31ac477244915b631486708a8316942cd828b09b9145608788951e95140e75981531f350a2e03e828a83a7123c31790e4838f11d48fe418b870e1092081c0d701fd033e23b88a8811f002404780d71b79028e13b934120dd023e6dc8dcf0012015404b808f1bb601f46e5900d1bcd023e0628634811b05d40b8802f0ada41dc6fe405187161092021c41914a900260468f830012028c0de8e1d011a3d2c0ba8177019e010c022802908623d9c237843102ea05cc4b689ad093615a40a089b702523a92021c08d1c32023c0518503019e198c100826f001206f470e80830cf616942c984c707720e9c2d082630a82000c87e8103106e010c42d80510d8218f429140cf8012028c0de8e1d011a3d2c3168e190106140c33d85a50b26131c04783b902ea0e9c0bb820b04c6000c41c883d11be022c01484310c1e3d9c360846f0ca21bd4923408d8012028c0de8e1d011e05d40bb8515011a082c49a80cf1ea63b3c7b684b1007208f431d921508d6468421e40cf8b4a166c2c985a10e32071c0678ed101a2224c32887f521fa3b12067cf471d82194487e862f0315023600480a3037a38744ce80cf011a071e23a84811e8d0236067899d0146140c331820104de14543648009037a38740f4808d1e8e071c328806303a502360bb8175014606f404680290a2a16942c980091c3a131c25889b2811b023c4ce8719014600240de8e1d0a2a0ee41d3804504c60232067c08f133a1c640518009037a38742818663040214541dc8175074e05dc2188029008a098c4d5808d90160114067808d17ad26ae38c84810dc6033c5ef499d814616942c98009037a387426385030262023c28a83b902ea0e9c0bb8f53096242e42188029008a010c1318ecf1d0208f496f45159c3e023c0518503133a04c400481bd0b4a05d42cd81770a2a01144d54515837a387470884810e3216940ba859b02ee14544d5d333005114560de8e1d1c22010c6fe89ab0a2a) (ReplayFast.packedGroup 6 0xc2c817428181da023a13cc0f70435097601f863b2429072e0ba8177133e2684014419b8b4a166c07684de82f703b4004412d81ba0a72046c65d04f10156088817c80630204006808d006211a4918810f00620234006846924623d4c2418f82806304b40cd8eef02f63db4018865d0a0500c6096819b1dde016c0468f1700623d4c0198081001a01540428ecf0ffe19042a0826103ce46ac1118321254a3eaa0bdc12d03363bbc02d808d1e2e00c47a98033001a05c40bb817b001e01dc02a8e55010a3b3c3ff87fd04c246ac44280c3259612b4964417b886204b4046817502ee05ec76781bb009600a20bdc08d033604b47778f1700b600c40bd8f52833704b40468f1702e6066c21886fb00923a040ab81cb1e6e016449b41cb825a023478b80311ea6066c21886fb00963b3c0bdc63b02f5066e0188f53006600340b881771eda01740cd8ecf04c2012c06184ad128d066e0188f530c7601740bdc03310b101560188f530c7600cc0b88177010a072c3ff8237235617ec0614031801a05d40b88177085e01342619231018608dc1308ecf006205ec77781bd0df600a47b6805500ea01e40428e551d561ffc3fe883d2432485441f83170c723e9c7d7843b08b505ee018808100b602143ff87fd107a221490a906f0bf218e47d388c71f56395428684d9094104b60468081001a05c40bb825d025a00ac0198031125a066a096c25d025a02340bd82810a2a10c437d804d1e950a06046812d02f610c414086fb009a01240258f071eb61c0432a4281825a09740bd844102ea05dc14091dd00063e2c7878ee70c5e0ca2140c2811e0d110602a807d00ee3c3c2208ee68a2b3b9c02d8f0f09b21106726933511a10ca602d890c850302047c5864d0e023b9c02d851482f704b4316825d02f618b40f98085050213647c593571e1d0a0602b8e4c84bb04b4046825d06520134024804b0502110438c863509b2195431681f30ced19560b98ec11ce618bc7ad864d0ce2237c41e803b0296195231ac719009a012c0248431001a202c7608e731c8a18bc02b80850ffe4a2c41e88e5039219c4185864f0c9a3d7c7b186351eb5202e38c92ef02e6224c8d5880311be0214923805700b2193c7198e6106c249d231ac67b0e5e18f491a4441811a0974194804d1e0e3ecc0768e3f00ae2162140c08d06520124007825d025a0a04042805b00b239a47498af1189d0a06046832900960134009825d025a028494588e5088218d402d82808c6b4a2c47287ff235610c40068ed91dbe225438c867b0cc24a949238efb0c9e18f477f872f0c490a0631787ff107a072445e83cb251623943fe888502d6408c405926f1b6a1bfc1148281208d11067608ebd1d7618b438c86530ce10ca612e812d08620234006817502ee1bec19484ad0986110431a80850ffe1ff48d58885133a484c7608edf037623440148077113118d60ba817700aa016c01481bb1d751106046825d065204b421886fb0882003426184ad0ffe4a2c8d588e5133a484c8118ede865304b421886fb04ba02340b88177018608dc19488bd10764a2c220c08500b6015c0768e3a865300340bb81710186098411b84310df63af475d871900b6194c05180851daa1ff4945888511ca2344923832884bb04b4218808d010200340b88177000200ac0198031005e20e437d871904ba130c061823704c23aec05188a91d920ca626c889884bb3b0473986410a8209840f3831f044504b60468081001a097433d812d088200040158033006200bc31a8651126a1c644b684c31cda39cc13083291ebe26de955903e92db05c40bb80c304c23b0473392310a1e128249ac9350019066e06182610335110622093131ecd1106220896d0ffe021402e805701da39224b6c00d0b4a05c42cd85930b4205dc8d5883d12da394490984ad018608dc13088bd26263b124b6c081001a16940b8859b0b2616840bb84c32462030c250850d046e098445e8ec51dae0174328862b010a4d4445d4441801a19ec05a80b700960124026817312da1ffc042805d00b6016473b8ee31d42055c2208f2c92db003441e896d1ce639b476086f50c5e0724360830b0c7a3d7a4b6d1ab25dd04b6006817102ee3c2c02e8651107202143ff928b235620f4472896d133a030c7d986710dea04b24cec4ad09863c3c9098f0692db003411b8261117a3af241cc17102ee20e249ac92d02e205dc0618261000524b62618f4a8c6b16940b8859b0b2616840bb8ec50c6a3d1a454c17102ee3d6c31a8ed4913305c40bb8e450c6a38da41cc02b006600c47838ebd0c6b130c13080c28a0700ac910408d801220e449a8075011a25b42818e051dc622a477b4503801224d403a808d107225b431a80730a0600b47048e151c022674713814f02a218ac706878f1c55140e329800900aa02143fe888524de140c13b92211e15140e00480731eea3acc28188c302a23f043c88f3e8c6b002402a8f171c3e3bbc7d3802d15090236004893500ea20e431a808d1eda387c77784f1805a4b72046c839126a023431a800d0cf60024039807500aa006c00e83a70b2626dc3289221247624b401688990c7e382470c899d10ee1c6432f91f909e213ca4dbc839001201547858f670e3229e231ac6351f0611f47b3499d9c3e38047028e2f08fa230a046c009126a01cc007899d005a)) (q (ReplayFast.packedGroup 6 0x138c36d86250d3e190c2624f638db21f227afc59f0b221472124c821109e092241fc5d5107d3d6e47588e09eaf1e94405843f0bd2197c7264f53880a10927a7cfff08493d2e20282b908493cde79b882a9e8f0f548bf4f3f89fe1dc43a38e389c3f450c70f86249e7711bc7f34f37902e059a6fbc06d1bed3cc68ba8eea9e5b246c3d84f2980da04fa792c5df09b93c861d9826280eb199c03a82009e371d843cc4f0f9e1e334228ac5e50bf614548e54f138fa22b22787c7d119a90c6618c83be9e17219c40d4f0385da3c0a783c7610f893c0e3bc83649dff11a43394927844a087403789269df71de44054ed3857a08ac2088ed29def1dfc09d83669de7049c1a64eef8dbe1c9a6f7c5c31bdd3bae2eb920889cf01e42734ee781823b8e2e393309dbf0dd46024ed9a46e1cfa479c5e9082a23ca76bc6df0f9d3b5609081949da71b8c8de4ecf878e0f145844ecb8d621bea1c8c39108353b2632f878a9d8b1d8436487c49d871de40a387b69d831d444b64ebf8eaa07541984ebd8d66099a22dc43f0da6116a75dc3ab1cc139368c291f89be7070c19648f391e639346f94eb38ec21f2a757c5e526193aae35787be9d4b11742704ea18bce1b8c074930c9d3b46dc5644e0d857a08ac20986e10a06383433391929d2f1eac11783be9d270f7c0ed875506590a160b7917510a20a144384e918bbe4c32742c77905293a063468229048d37ae0608dea81cf076c3aa833081a7039c0694e77859e073410e4e73a44e39b642788209cd3170c8c24e67881e39862f286df2395396603c82009cab469c34c4e5187c24932479c20511e601d419c45578ae2155a726d0c111e601e40cf4e498256058a722c7df1c5d38fe1d983a5065938ee69d8129173938e617887368fe31fc453c4e37865a0cbc02781e29c6727744f086249c5f2ae455e86249c571a3463b4e2785e21d1c8fb4e238b6216d45a84e1f89521a0a70ec7df18710d0e3aa8796850b0a141a181909c33206c70ad175032d37ae2e3818c8f0f1e1c6f54e0d853e38341514e1187e60fbc5ce4e0987e23822706c07525d538261f78ca49c0b10bc218849a9c0704bc0c84e018b8606326fec3bf231a08bc312480f8866203a6fdd1770835007e00f81449bef01ac19c41d983b2099a6f9c5e9082a1f3a6f7c11d03191bb637686249bd71e0c3124de39bc6344a6f3c6df0e3d378e3ef8d109bbf21f420d4ddb8dc20af43904dd7881a0efa6bec04b1af9374e09785d50329373e0ea82249b9726740f18045094537263b9877d0c49371608682e1065d370636a86db0c49033617680cc8dbb0734112455788ba155a36bc6d70dba18920a4c4910291013623a804c8adb194c2b6430f87960c3a45dc6511175034624080d0902712044094dbd88de40aa443c757110d23462e188d091531294454410f8c9a043a6dcc62b1d8536de2ea92d29b6b0f3482f4c6b85aa41ea627c3df22092fde02d90c285d7018496541b983720baa0fcc2b703f12f561e889469687176c9864af18bb616e237dc3e30df518d61ea86348bf717942fd4a85890e4b5a53cc03d2549272e036925693430f4c8b148d58bce23520fac64103e926760298e3892db172492f491f80fa247a404c053101107e620986ed03f2464a4a3c5b3256d25162d99189256d24de136923104c5046e08d818c910f0bb408e8886926b07dc92c492d8ee61df434f48f78bba43b246ac41101d2067a2a4c6650a92119a468c11d117b1d5c28f48a9a536131a220c2d508812266093916e912b1b8421f48598276251241fd205032920f62ea8129032920ee8c7841a9073102c7e3480b8bd210543dc46fb8ea2181232ac6df087d18ee1d983a3039a099231ac5b5030517ee37587750f7516963bb87ba8b431aec3df45158dca1892281c4130dc21f2225fc77525e9116e20a85e9087e1ee436c92f4888302e41f281cd0712461c11283b3010e022c195811324810ce620a9298862f0e641f7841b05030ce414241f5809609840f341f3897e13042d341f18c7a048a0cdc03303e5052631681f525ad043e314936c819716fc2528bda811f01b48ef404d80d2235201dc213065d00c697181f0805700ec0188ddf019636f40158de31b9e023c0068de70e32122c0268ddb0942018c3289231247641846eb404d805600c401d8de31bbe379c2458dcf0e32032c6de808f001a05c40bb8431009a1bec6e58275102649dc6eb88430986216c06182370561013604785930b420134024851c819700c401d8280805700ac01dc0cb00e2020a015c031021e11a406584931bae379c316843102921bec015808f009237040258dc9062e37cc6e7819b1bde4d5c46f883d00761e4c6e9419b8062023c0658431021e052437d800d08d2124c6eb8de70c5a00ac0248dc10096372418b8df30c7a373c6ef87190cf648d439789cb1bed05262498dd71bce18b46e78ddf0e3211a46e586531026491c6de88dd110a136403b8dcb0ca611a46e7817502e637bc486827700ca07bc22e8dc5066e0522087c0311bce00c4047800d2462043c0188de7006200340478ddf2462375c6e780cb08621c640cd86fb1b9603b44098dbc833718b4007844111be4d5c3388def0c9e490c2a18df68197032c018819b011d11068d5862d00564d9a065c0cb01050236034808c887701a447b4317a54a) (q (ReplayFast.packedGroup 6 0x206c410882510e2213c48d8e8106021ec202ac7d10bae2d8c6698c8702221b2c1149371128e01546da8d97014216a425280cb098e4cc46d1844d25ea04a482e86c721154ace6d78b61179234446d684010bae4bbc40d9175107a06548b792b290a7214c3e2937f050d4dc61ff87a3103620749b88870a73b0b8c9b44e4d8c7a1e5a665c1711c992e1e64a8b87194a4a6c66550e785c6442c63e4e3ba1ce38ea726c5c91c994dbe1fc936e852b102414a437f86fe0e1417b539b8c82079a9ccc107077d4e5e1b98b90a60b4c146894ebf87123afa9cac5c30a3940c620a81710f4e0fa4818435f882a3bec1528144820f0d7c083522787de489a9c9c5e123950db60e08025003605041b653918d6e1d34302538f87421eda817c1730f4e46348174107820e1cd639a82f6a5370b8c885c3f9221545960b6816f15c937ae114929a848b05b48b282450309046e1f28dea817f170c1f280bf023541861fd9060a71b178c94e538b92da2d829c4c77f02814e1e1ee92f988064be29c2c3dd11e94e0e1e18310844f1044113537f868e065249ac7390aba4dfa179c2f312694e0609d88d491b706dc46d81eea6ff1d843ca53758ee24dd29bec4ff0b4d4dee3b884ff0aa14de639c8794a6ef1dc43bd9142a6eb1dec34f537384e20d22399c6650e654dc6490885325331f143b09298a6df20ac4358ef2a6db0fe42008d46a6d308a41e587e69de70b8c1b98ef2a6cb02040b35361879e1ec29afc6090c823eca49ac38312694d762c29208a6b712a4360535386e60c429a8c84d0fce0c0412352f5a32a19ec97a42fb84520f4c3d0884d0fce0bec740534f8efe43de2b587989c5738ac6cb8c870d1e36b2715d0f70d1638aa87bd0f71909274e1f389d2a6970dc46fd4e1d9c3a304a867d0cf10e1489e1b89226a667190435e47cf881e179499986e50f9d3d5e20a87a702e646347ab91aca6931ddc979534586e60d327abc6a51ead4d0e1ec82cb265d21961e6816d10be219443887f9268316046da519fa33e36d299ecdb507ee4cee1718822a66b0f34902c111240a36d2999c5e50c4a1e1c37587cea65f1024028532785ea0d92991c85f10ca45d43fc8eeb22fe2f2a98cc7d51795144e2c58512a36b0fec83087670256492a1a7c3fb236a0d3a98bc41101d24ab2977c3cd25de36b202ac3cd00a941862e99060a62b1a14989c7390f614c2622e84a0a60b0dc46a25303859e4c063598728a5ff1d842f192f28b430f9c2d052fd837606f410e50c3a1862afa97cc381084923d62e088f4a5330e641709298a5eb182437952f38ad64a72977c11122fd4bb61f783f51a8d4b8e96884bea5bf1f645b252d78fb23662968c5c525a1494e10e925304454b4e2ea8da4857f101415f8050a5a31ad4965c74d0ab11d262e287bf0f6e1a8c35a8748a503100c1bf842491570e8c1b343058e9e156217ec7d91a29091618282fd115609128b2c3cb250139b68b28e6d128d4b2616c80509f073e0c65283fb19a94aae9558838a56f1b2439052b587f2219c8ba8349032207a4062829ca56736843e88da4a5570ecc49a4e85881e3a128e8c6e323a14086810881e852f0dc46a3409d877e0a5c04e529b87ee1b2c2e98878a503206c4108871109e4a02929c04524a54a661b281e9050d4a061cc82fb048945a60e19168844f219c438822711aa03a4090829d03d20d22939c5770f3d49be11c839ea4bf0fcc20d52598e721e5a1aec35d0539493e17a924d8e8a1f32913d227115948ce2da8db4a44f4acc20d47538ea61e7a6e9c3f91ba548965fc83731809411e2089046a42b1f5468a501380a6404a902c81f10c60c32885c12f0baa0d348858194a4030b1c7a951fd90c620aa8fbd19f0621477e3a986249e5b16d41ea8f2d0c69476621a842f0a35012602580490655475e3b0834ca3ab3bac8d3d2d917a946867758daea31f0f14123403b80760cca376c6e70dd94606197804f065945e62eb840103291fd620087f4a1ff1d5c87f516f824239ea76fcedf1825458e371930ca20b05cc3d3932f087d43f66fa87af1bd943de3498d94a1e717a407490f1894a1bc427150ed87de106a874c63d0d89439e0958127178143968ec82a0a1c718f435f50c394c21f5456250c194ca1f5456450b78462475a5edc4a917b51fce1f08def023a1fca83dd10b069141de4c48ac91dd628fa831c6410d7d41863b387c4a0bf04dc0998028a08f03a446a904700f20a7282ac3d71ea541462df8fa6a08f0a8c14e866325d5027604e8680a063463481850338672153c27050318b9205c48b08f570cf610fa817c5c50f7e1a8c7ab502b894a1b7c27150278a02169a811c82b2043205c0b14ef7881a3bda804ca97153600a2728c7571ca11fce80487f3065537ce39c8df2a01b103c8c05009865619141974fff881a0d927b3c07b02891b5625284e30daa3d9a6ebc2ed1bad3f1e64387d519113f069008bca9f7b20bc1cf4fbb865a190471b4fb78d9224943e24ec59d8a1e5a7d9c21d044a01bc8e2424b9cda092a7d7c64123293eae0ea832c9f4f15ac8bc4fa38bc6067a7cdc77906cd3e5e3d187a11b613e4e34790209f1716fc2624f878bce4c327c1c3f707fe351a7bfcc890fa232127bdce6d04890a06414882d0fce21541404f2d904a3cb27bac40908493dc61fe83ff17993db62048e609ecf) (ReplayFast.packedGroup 6 0x6ec8f886250c96198442591f31eb947c6320864527ea194c77a8efd0e1a47c29fac90b207e3ee2877d3f327ea4fdc877826f27f23b94770862d11763ba29fcc08d27f63d22877d3f721de3cbc795862d11763cca9fbc6510ca63b92877c7ab0f4e4fdc32f90ef0de54fde9fb93f91eca4fee38b9246a7f30cfc9f2862d21ea3d229fbcee527d23b829fac7ab0f5206ec21786470c4a192c32f93f50cee1c6477453f5a7ea4fdc33b87191f224c3c7b453f78cee1c6479953f5a7ea01a49fb8f351e8a14346dc8f42a7ef40fc9fb8f811f421c6448753f78a1a3f1448787191f1d4fd67b5903f0a1a3de29f9d1f3183a3e329f8cf6f1eaa11c46f453ef8c5a18ac7b053ed80c209d401848a7914e20945ea53eb870e48029f4c62d08de498a9f3c663043d4f963298672a7c711ac25786332476000421e53e186121fc2018c65300613c3e1f983c305c6106c787887c86bb0ecc1ae457f87c616ec2bf53df88121ee29eec12724120dcc81148ff894a23fa9edc0330c664d9a9ecc9a5134e0dc44d1523984aa267245ac8b50a7523b632e9238919f12d401c88ed119d48de91b81c8a7af1f546c553d5825622b248fc3a10746115c48f8362a7a713ac6cb53d18fae323a9e7c3d7275610929e6c5bf0a35080603782009e9f0f647a753cb81f613229e4c7d718854f1e8d185f2a78b3d1c96c8194a78736d496c883ca7431abc18252e3860a202c35192e28eb30f7475546b588261f22253c6a3094d152e35a87590a9544661e681809fa73f4c244847d22313c0e1be8f029cef0e2473b41c780c6071a9c8c3c727414a9e1f393909c070fe47014e238b5a388a443c3e1110d42de1e692a681c7038c85b43b9877200ac34283a704d12006034880090f30fec43c418980e60622471c64d11c525161e88944a7830fec64e53bf8a8a44729dec30111914eee1fa83f107de32aa9dcc3d103054ede1d08366a7430f449d0480f901e00a29dac017001e030a9d9c5cf0ba217345e353b18b32137a9d7c50d065d4eb61f9883ca277247c27051378b32168c27151238bbe154a88ec07b08cd3f6e33486248a7b14f42a84fd99fb211bc7ed4fd3a23a11c48914e1fa26e11c489d422f8c4a08bc70f4fd19fae3f442378fd2a7570eac1d0832ca753016c487539983764e629d3c57709414e962cc85a309b94e8e2d685ab18594e861ea8c669bdf0f846f7539f88022fca08bc4fd022d375e0b98dd6a73306fc13253978c821b129bfc68500554dc60908552a64f0ff4655505d8b16417230dc60d0c354c8e2e384c4a5eb08142a8522583764892977c44f00261892024c04901850bbe6e98a5c816f02dc014411785de045a95ac6110c3e1b1218ac60906294ace2d685af0b562d520e9c05b03a537f61ef8dfc928f0f4c4a35225837a086a7f6d15322b611f47f64783881e1e0c99351df904e06528d0c64d0ce145fe32980d0a1cf126c31f86c4a0f716b42d58d609dcf1acc773505d8b1e1372817c56319793f061f7834a8a671734299401f802e007a7cbc58d0e6d3c3e1fe816f1e1d3dfe3a291de9ee3129405e91e69e37105481743058b820c12124c0a90d1e09245ea4b878bf617945c386a323f539b61fa83f317992e1e3a492e307421ee217dc0a90d1e39b202ac05505f62fe2429cdd31a110bee02a82fb0bca069c20488530f720a943b09225170d3a06211842121012e1e5b88c05253630c25bec3fd1079214e74282fa904705cc9cc819e85f7015461e938500aa0bec3e88c3a85f7015461c412d85c60f340888eeb23fa0c3202ac055236e179420492070f721b9416b81a7035a208c1b7842507ba0f640968d11143e286c5c88c951a26314480682ab0d1a33840938335097e4d7c844412d88120dbc21283d907ba4594096900d054a214c17d837319490bee1fe83731a8a316c69d82ab05f620a441e4853a72e2e72096cb61179233441b983fd025a350a411c1a705ae01542f284090f7246dc4118d11172232548068ce1024e0e2c19a932f21020f641558c509047069c16b80550bca10243dc8761236e208c74282d70ec210241c582a5066a4cbc71d83d921022e1c1558c5b21ce2df2411cb61179233441fe812d1a860b8c7798869103a218497783dd104504b622992811b420f7441e92d925dd01561c582d700aa4e140964823879a04446da83110b521ce43db4301a2ea4822096c1a7035a214c18081ad034e3a041d083c1074a0f6409680dd053a07a44118db116ca2f346a3811105c6049c1b9917f256a206a411c7d11a8a2f2c1fd82e3024e0dcc83d8eea825b3e5c8b28f83025a36c45b28cd51a8e322408882e30452208c8bf4e819f2e459421283ed080a3a046d88b65179a33546a383cf02220b8c093837322fe206c787d17510ce21c40c8827d06913a061f68fc10fa2175c5b18d4519a648241e6811105c6049c1b986cb10564c8c8da886b0622368c1a687390ad63c6a096cfc10fa23514669812d190d214e5b08bc91a22350c8d08829103a4e14977412d8d96175c0b782e307f61e8c155936904522484414885280ab0b5c940840307460f041d283a707520f741ed83d9034e01540fb812c80ab4acc02a83019a2a1f446894055a56601541808f7f05563c3a180ccd30556321a02ad2b322ca3e5c7e080551b622d946448cd50d1a16d47b882291b6a)))) (q (q (ReplayFast.packedGroup 6 0xbae23c84751f0107ae1dd83b105d63c3477285530cbe0a7c7bb82771e1a3cbc1d483b1076e1e343be84251ef2023c20c8e79065e07aa2a9d4011e9212047b442eba7ee1ea43d3846f08ea0baca00878b1e123b8419b878d101a07b497d42eb8efa197c304804507520edc047878d065e079c11b81ed1e224fdc38b866f11c2216c15a84191dba3d04a0180a283db18ac7c7408d811a027a0f5c3091921027e2d1859912f5023610a8f1904163bc410b808d013e03c47788f391d5a0cf41db83b106c60eec14e913708621eac3d4859103761984a0086251f0a3d5432090d51f4a12bc650408d84163bc4046884324f607ac0788e5700c203dc9968e2083d7085478c820b1de2027e13b809e811b082c77882171e72019c23484571f620cfc32d82151e320bac0f78e5704ee13647d44067842e085410583b1076e023444280671e723bc478c81eb1d5a154c7b781ed2546125c7d8836519464efa2a9c067011a082c5b78ef083db019c0468885042e3ce41058ef1042a3c640f58ead0f521e9c2a98e5704ea018417581ed247e192c19b940b1f61154e1058215042e019c78c93f3086202344428f391de21eac2d183bd0b3216440dd84d91f52195c13b81ef0aa60cfc3998fb08aa716442cf852b8c8a146a0f5c065117e0cf48378f6f03da027e9fe8fa880cf023490c8885042e085410583b1076e231487788df235607ac1b180670ca649dc64f855300ca14ac8378e431e823cd404f84d91e5d154e3d485990f4e167c74d8e351cba3ae43188ea30aa601a43c5906f0cbe3ad2318c7ab0b460ef42cc8591037610c43328733280219043228e9f1d623adc3188ea69cbb3aa419f930f21e9327e93b8653193e3a6c71a8e5d1d720cfc40690f583de3a8c13b84d91d69397695187c71d45327e329852b252a3d1495187c71e5d019e10581eb011a486474a8c9f27ee3b94033923a993f07ac1058e95042e3b741db83b106c6085404688c525d20eec87a86650cc23c0414f8ef90682397424b8c9f04f6501a87ad40500e210c43d587a9037618943228efd21ea3c041a0872b0eda149c2968467092e3bb2a02c64f1e0243d69518e5d82aa3bb20f5c20b042a085c04688c521de237c8d581eb0c96194ca0493f683d7082c10a8217011a231444287a90f4e07ac87a9277269a0cdca028e5d281b1994a05c54f0f15397690c888520de4d3419b92770b461ea42cc85910f4e167ca05878b0cbe03c472e540b8a4e11640788e4aa80b085ca0280f11c8550160468885247e03c473150f583d6082c046921921ea48ec77250f58416085c10a808d118a43bc46f91ab07620edca028365281219842d1859921ea138aa04c3b70762082c10b940506ca10c43d587a90b22167c0dd94010c4a3b843228efd14f239ac04785450a35501621887ab0b460ef42cc85910376199439994010c8219147708ee91dea18c477e41eb83d650140488456a80b082c10a8217011a2314442940901e25012a04c20b1dca018ca03c0f11c7907ae1058215042e0234462888503d603c4a028ee500c638f2a02d27700d2392aa01cf2f00d23b72159cee900d23da20f5c0f12806082c10a8217011a231487788e110b622140f582b324ee398c19f8e4285673b74774871906ea0aca0f5c1eb280d500e21883b70762082c10b8365042a023446288850f560eec3d481bb28060a74a02940724ee09dc72f86612802189472386412336396c2578e4ea80f10c43d587a9037638f413d8ef90cc250043128ee10c82466c77a84af1dd150160488c9ea8070edc1d8820b042e0d9496d84310f561ea40dd879b0c8a189487ac4632505231644283b1076e3b6c7828653218a3a6446283651e4e0cfc91f880d03de01847868e4121ea4b6e2a29282a1eb01143d3800b1e12191c24a84d9089e34bc78f86cb23ca34ac18e81e6918b3c1446288df235648643d585a3077a16642c881bb0f8e3c3421886650e66500432086451e123c4478e86311e45231632981bb1189023610b8215041606ec46e808d1e323b6c7828653118b40fc79190f51e4e23143c68f14918b194c81f8f230f5614bc7848677118a197c78f86ff1e2143d6329903f1e4619dc339862d1e1250042868f151e224c3c46dc6ff1e1a198478f408d91ba222410b820b21de3ce477888db1ede4b1c105821711ba43bc778888911b63dbc0468fb111b63dbc1058ef1042e3ce410a87ab0f520ea41d887a7037609dc7d4865f25b643d47c28ead066e1e2c028854728023d5424d80430c4a19043228fa50c623eb2a00c7ab0f5206ec21786470c4918c631893ff895e10e246dc20b042e08543d585a3077a16642c881bb08624fcc7aa88db1f621ccc31386411f4a10e49fcc4af1f09236e1058215042e4fcc7aa842708623bc479c87ab0f520ec41db81bb0ec2196c19f83651946189431386410c8a3e947d68a790e563a0c46d8fa927f24ff613a84d91cad4fe6778833f0cb601c40f7884511161db42939243011e125c75681551f29236e13b867911b5328e778833f07760ec4330829f1f5209dc64f8461092e328c7ca852d02b63ab40478e82a7e710c47788f390f560eec2d187a9077a16641d88591076e06ec32384950e6618947d883650cc20cfc14f8fa904ee327a877c7ab0f5206ec877843123e2191c312866127e547c621887ab0f52) (q (ReplayFast.packedGroup 6 0x3ce431680671baa11c432e805b2576025e37a83470e123cf2046cf391dba06ec03680671baa016c0468f450cb610c42448223012e19847a085fd248e18c637a86f7068e3cf22fec4890066154e02d9290812f196c0338dd500661eac3d481bb0c4a190479e855311be46ac86e8f32811b10c43d585a30f520ef42cc85910f4e115c2a786650e6611a43c58627066e142c79c406d80ce1ea41d887a7076e0d8c0368dd51dba3ce474d8653011a3d1404b85fd1e56212c3188f2f0cca054c3c585431e6918c6329805b11ba221490c8903101917f6a00865f1e8216640dd842f0b221eac2d183bd0c8e1ccc79780671baa3ce431885fd1e8518c6315804d1e6517f60a9878d1e69025e244847d1e563cbc3329400811b019c0368dd51dba3a6c79c83a9076e4a5444288dd011a025c24884891e6a3cac28793af1011025e6dc8f430406052c738408d812e01b479c8edd1d364a5444288dd0ca6019c6ea8257011a3cf424787ec8aa718b42448672811b025c0368f391dba3a6c94a888511ba21048d5865300ce375412b82551e7a383c2a9808d08fa3cbc31881e11e8102363148edd1d364a5444288dd0ec2194c04686710c621bdc7a04553805a18a487041eb896a10f2036c09700da07ac22c809700da07ac32b85530bfa0d1c32781eb25ca221446e81e1108517f632781eb0dea227433b866f091e17f4774833f25ca211444587c30ed5227646e888525ca154a32bc06d012e07ac2a9865700b6243c247889782a23a9a421c1511d61195e2a986f5068e193c02d923f110a23740a88eb51d624ac4385848908fa18c475143478f561e941a346318cc250047a6433d9ed63d447ce8661280107ae0338de91b9a371c19e8631090e37c43308ddd118607ac23c8de48c634a5444288dd108a222c19f865300ce19bc2fe862d0c561db46ec8df50a5a14346f244878f561e9437a86f71bda0d1e12b9062867b019ca008dd920e60c762408de080db0edc1d8836300ce1ea43d3806d063a37a46e68dc71bf2194c8628665110a50043c588dd1bb2150c9088de4863b154c19e866506390cf602d84310f561ea43d381bb280218943138645067a1164243878b0a860d1a243c8c11d710d1e329805b118219cc74f8eb71d520d1c46f445982a23ab21a3d1ab15090cf63d487a7067a3ec47aa878b090e150c7ca433d8f521e9c24884891eca3d44092c5430f1501b61db83b106c6019c1a39401024a4fc4036833d08fa12247a4433d80ce07ac6ee4125913a11643188de91b9a376419e81248c63054422cc7a90f4e3ab475c8ea31d3e4fdc3c5852708b24aa49f4455382a23a521a3c067274a197c6fc831d82a23ae2175d219033908562878e8283d7019c6f48dc708de05346ec850f1b85078631481e0820337a423a8de0812f019c111408d9dba3a6c79788c31e8901b60368de51ed611c47a8406d80da376423d8f4880db11b42438ddc80cf082c10a821700ce02340368097020207ac332940110863d442408f8083d7154c080d2a30202500428781eb1e5e0bac75141eba5460404287850d08ea07b432f81eb1e0a39bc0a68e9883d74fdc97d81eb1dba3d04a01906e83d707ac74a814d1cd507ae03488bf1d3241bc75a4101a7ee04042378e9f1dc23cac78490c5110a23743c693ef25e104069fb831c812f01b4046806708d2085c1058097020207ac462431d9e5e3c347728ea31e92431431692fa83d716642cf855b008a0ea41db8647089e1434287832f03ce046c0f58f451d72053474741eb87520edc19783b106c607ac76e8e9b1e5e39c41a3853119be044459541eba7ee07ac74a8ee51cd63bf41a085310612337a0f5c33f03d63adc7328ea30c560c243958901101907ae8628845111607ac29882eb829a39e20f5c33f0f4a053469f8cdf0eda1cec74641018c620bac7978ea3029a39e428c879a812f01b403384690b32167c03880970aaa490c0789136812f01b40468067042e08541058071086201141dd85a3076e167c0dd80f701e20a3c01481010216143c04b8f651dc23c247098e470c9e225a04bc42709023a9c7748f331c36393c03290c5036e00e404b923c80db019c234821704160ec41db806d03d6115c1b2831d0a8a4b6c9219136863b0c74033846903d6115c218808d042e085410587ab0f5206ec3cd86450c4a192c33088e311e2121478a8f9d0e02195a478c3bb07620a7c1db83651eca3b847958f091eba0cfc3808277194d238e37a8657108712142458f4c8caf3bb478a8f351f423e747a8833f04ee18b494981ee863b082c10b806708d207ac22b808d042a50043258661063a3bb478a8f351f423e7419f870104ee07bc421888511e22374471431d842a082c0f594010cc2019c23480450c8e113c10b8457011a122c1dd83b1053e0edc1b28f911e223ba47998f8d067e1c0413b8ca7063a47940f341eb811a019c10b82150416154c0f588c50a8e143c32b41eb87620edc0f58365011e154c32b88c5918a11d42408f48918b3da42378f4c8caf4fdc234804507760ea41db8647089e143419781e718d6195c23a8f9103da3ccc1598ee91cfa3e3c19f872b269a0c24480465787520edc19783b106ca3cbc7868ee51efa39e47bc8f69067e0c2438c8ce283d707ac2a946318c6211bc23c8f508c633dac2428f488aa70bac7b5848b1ed1) (ReplayFast.packedGroup 6 0x66475c429ba802197c33092771c963df47b492950e323a8c81d807300b643ac0428e17005e026414d8e78811b1c342b6406d80763bc40338de904260e240368ead011a07847aa880900c20ade7b7821588ee3e120f0c2031bd102361c480671bd2016c1098f190f561ea40dd808d1eaa00cc04287ff0ffa46ac442906f1f5207847b784310cc218943138641087a4fe47d241e19186054c7d887911f29023602d8f192802202403082371ede230c0468fb080db00ec1c183891de2019c6f482131e3201b47aa803303c2080c079843100ce37a402d87ab0f5206ec3ff87fd235622148378fa90cc2189431392e08407120c7c241e19bd23d547788f6f27e220da036c06d1011023632f8fa90e0a028a036cef100c23dbc02d8f1900da38847c2847721d614a43fe8e57243223b4293928280db01847b78053085e06ec78c8f8508ee14a472b8073013200a40828e83005e4b72030d4010cc23ea411b805b1e32028c3838f848077019c1d883b700da023401d806104463bc410a8365068e3dbc0f08431042a3ec419f87ab0b461ea42c887a703763d5410182cf03a2095c12a82b70c4a3e942668e210cc212d46508fa91a721b2c69a420388ae0414101879b0a8a3d9a1a3c03b00c201b4046806704463bc410a8fb125ca211c228928b00b60d1c12a8e21005a14121a3c7970406115a10ac599090e06ec2c887ab0b460ef41a38f55085e1ccc7b78215068e3d54a00865f1f52166424381bb0b221eac2d183bd085e1ccc7b7877b1b9210ec22bc1571d0510ee21d8e57033301cc0828198868f0d1c3c68096868f019c21b84570066121c3d585a3075216642c887a5076e06ec2928fa504ae0d1c38e86c51f52131c2a6804b03ea395c197807301320414407445788d2115c9f845259f5a18dc243852f0cba0be49ed888f11fa149232ec4370b22167c0f3804f0a4514be01982551c4212d421e8893100619d407a8e56890f016c03387a90f4e182432086471f4a3d544258f6f27e21974297934d066e121c3c5484b88ae180e2bb84a28a5f21048d593da8a0b3dbc033808527e2085623d8157042a3e52243c547012f05747ca40618076019c6f44043884a010a01dc08d00da019c111803b012e37346ec86530c5a14146ee852f000201846df86030cde121c400c4d91be1180e32988df2356019c30186611be2121c6f0806701a203bc6dd460388621eac3d481bb0c4a19046f690dd1bc114be03385051bba194c3d487a70a5e2374442923f269a37e419b940c8a5f019c2828ddd00f618b4329852f1bca15143018df9120a19bc2348487248637c2301ceff08ad025e01d80670446025c02e8dbd08fa194432b86030ced195e23e805d26a9025e01d80670446023403681bb0cae3b8402d809725ca221446e8801108b123c7a648018ca6243c301d2b10dea0d1c7ac40979e921ea43d38f65012e153c33284570c4e1e2c23486028caf019c111862d09120c248d588df0cee4f9437a83471dea1c2c77443098c5a1224970419b8c9e066c33940978f56168c1de85990b223d947a484310e6500ee046809700760c24425806d08e2041432b8845100218ac0ae8f9e900311f49f288e502ba4a2c400867500e6394a425c51908e121160338223108a50043d286290c5638b47dc825509860c52422c08d012e00ec184865708fa3f349f2447182ba055c73f4309812e00ec23e805d061211c42868efc88e3500432589b6861300ec04b808d06121e34a00864b0a1e11c23b5c02d005e37fa238c47d08e2055c7464309812e00ec23e94010c960234184850d1f8a11c67e6903e861311f4963403b812e019c111808d1b9a11c428680692802019c1d483b71bea18ac2878dc300760c2440482cf04ae37b43b58df9247e1cac480476b8f4a197c6f884870f5e345a238c0672802379423c930f1bf2197c6f8848720a5025e03380971bba166432381bb085e16443d585a3077a1ccc0f0c7970a1a1e7204bd40100ce088c04687a508e2078404b8ee51ee6016c12b831509863da44fe8e16812f078404680670446191c21787ab0b460ef42cc859103761ccc04b879c8c633bd401a8f9900b61244487409787520edc287850d0076202412b809683c30234033822308e2191c21787ab0b460ef42cc85910376078439986310a1a1e5a318d4010b32191c0dd842f0b221eac2d183bd0e6618a432586310bfa195e0ae8eec8c6305747d041e18c520234033822308e250043258ee50bfa3df40f088df11d218c40ae8f6a8c63500432f8f770cf21e347bc87af0d2a12b49d3826c83c3500432586290bfa3df432f81e11eed17f694992e488e3500421b86f5068e113c7728f7300b618a437b8f770cbe3df44828491067a143c0ab8e78889f5004323842f0f56168c1de85990b2206ec3998661089e3f0c37b8034889f50043308437089e3ed477c862900b62414248833d0a1e055c745444f8dee05747cc850f012f055c743408d80da019c6ea8edd011a3caca0080971e5e19841118f391e8218c4a0086611e823ce403d8053085e016c0dd847111ba2384472888510ee4a2c5fb8e43089e3cd424881591ce20414014809921d6383a227cf390c8e014c249844f095a3ccc24784f288e33ce433b848f1e65025e79c80671baa3b7402d847d0446025c826408d9dba019c0468f2f0446))) (q (ReplayFast.packedGroup 6 0x414014851b0776168c2a292570d8e038481e419b82021a14021806d000200ec10482071e5e3dbc78693f511be46ac0ae81571ed639e42878f4902b300cc86e410180da000401d82090376040432381871e5e05740ab8f6b0a1e39e2080c101008601b401d8207033619047ac8f1d02b24fd20cdc101008601b4000803b040e1eac3d281bb030e3c347bc8f490e3240fc01980d111be385c8d59213095a121c7b941878f561ea42188fda8203000401d87ab0f5206ec7b78fa5086219a40c3404380da000401d8209040e1eac3d481bb0c96500408080431ede3e9421881878c821892021c03b040e0824000806d0c96500403381bb0202061c03b87ab0f520ea41d8864f0336083c320862508623cbc24e8042841f3cf401a8fb90cee237c8d58a8502a23e6404b8eb08337000401d82070f56168c1de85990b2206ec0cd4187800200ec10387ab0b460ef42cc85910376061c38c864f03373c347938f1d086219043994187800200ec10387a91e323dbc7d28707086219040918fa882030404389870b1e31040608080779e563d547a4864f1eca054474f854f00ed04062fc8033095e4362036c0010076081c03387ab0f5206ec6f48dd11bba10c433494010c4a376431386411bda1c3433b88df23564ffc6f0400180ce01b40808dd90002378204bc54700ed000601d806700da37a431680970ca2081c6e887191176034446f88dd1b7646ac90c93e3000219046f640018ca21eac3d2819d27c600046f689ab04c2061a080c03b08a21eac2d187a90b3210bc323923509b9025e033810100db01b410a803b00da082479c805d08a2083c175889f1006066c0178e830a1e025a175c20f2802192c97b420f807601b41048f3900ba11447aa803303361ff490c805d2476115432c85271f6201dc22c419b807608242828f38830f12b4362406d8076081c3d587a908fa01b42178647246a195c33b81531e2247cc7c641538e321bfc78f406d88fa194402e803b0412081c0368f051e564a5c9fd406d80ba36f40368f6102ba055c7a885111ce901de3d487a70cce0d843c5406d88fa194402e89b68077019c01d821300da01dc76d8dcd02a63b8424481871dca083c46f91ab0335083e3169262833701dc03680671b9a054c1848ee0830f12240c38eed0f263bf43c88f0102b236e20c3c43109121eac2d183bd0b3216440dd81871e021ccc32086451dea3bf438690bd1509061e244862d0335056646f91ab0611054e03380771b9a00ec1098edb00da083c7728ee9012b50043308ef90e02166421781bb0c8e16443d585a3077a1ccc780848f012a3bb43c984931dfa09b46dc84ad015740944704095891e50043308ef900a647cc46f880502a6056474a8e6b020a01ec18f811f23ba20240bc8187012a08dc703802d0155083e029806700ee373401d82131db601b4228805d05d612847748719041d0bae77487931dfa18ac23e805d117623949458085005e143c735407780da019c03b843b05d6487c6f042eb80ee019c036833d11ba10ec6ee806905d510ee03b80670076084c6e8806d067a237444292771b7e1364033806d0ca601dc01d82131ba20cf446e888524ee36fc21d83370f521e9c6f8906f00ca371c292940d1bf1149603b80671be200ec1098dd104ee01b438083bb07620a7c3d387c30e4e336221dc1ef101a09dc4008ddc867b01dc033803b04263744036833d033219da19ec07700ce00ec1098dd100da194c0cc866f0c5637d43c98de1091637920ccc7191bc101de0368077033211f402d929e833301dc44288dd108246ac03686530076084c21d852f086e154c0cc85251f020cf424791f28aa750041a3862b03da3c8c2478c1c8a5f0c247848f510a4b1244483443b80ee221446e8847251601b4329803b04261e4c21d9401068e016c314862b03da3de47dc848f21d6124c9188e2c868f0d1c24786710e32236a1a3cf111ed219841a38f8c887700ec3c98077110a2374423928b00da084c9f7843b091e12247a6443b8ca619c421d8f090e323d3228cc0330109121e13086c4868f1c04337407780b601b401d821300ee123c23e829b9e2249dc8378f8d1ed21364727407780da00ec1098077068e0a6c2438906853700cc14d448780b600ec109806d00ee0d1c46e906f24ee3d7472384d916de3d2221dc03301e50d1e329805b1e1218b494b8672853718b49b3808da32e4f9203bc06d0076084ca008077011a0a6c33091eb1e3d0a6e0468f0d26b23c8c0ccc5190a1a39bc0ac8f14811b500402d88dd2432023478f8661033a3c32046cbf71c822394945805b010a00b40768e0a80ef016c0368653007641bc0468f8d0e3201dc190831f1f7e3a2c315802f0133154c338407780b641bc93b8e5f0c8e10bc329934d0f56168c1de85990b2206ec03b8fc30e663ddc81d90eb1c5207d47da856d11ba4864476812b1d6a01cc04c407780b641bc93b8e5f28021d8494a866b1d6a01dc04c8e29207643aa04cc05b03ea02647da91dd0ada04144728e8b25164b3a046c06d24ee5004329805b269a00ec32f829b258a43ac0cc8347011a36e421d848703ea307470d4487983a3e2221dc6470f561e9419081cd1f7238b426186c4868f01b402d93550535066602d90eb066e398c7c88e310e3202140178e8f063e07d401a856d11ba486447685270256) (q (ReplayFast.packedGroup 6 0x164153819b063e053411b824123923d620a6cf2b1ec23d347aa86510e3240fc026c9e511c100f6005806708a2016400087ab0f4a00f47ac86410d8a1af411b82571e1201347aa849d274a1bd43d487a5056a05344e28202856b1ea43d389c90407048c770852901e2391a0a6c7d511360ad2026c7a50f4e308c61287d30faa405201ec10d00163d34033805900021eac3d487a50f4e06ec3428f550ca218a4385867111ba00f44d68c231836308434984b317ae384c12a8723029a080c91a8f65009a3b820a6c5910b3e2c1201ec00b1eaa18a432880591e9a1c2c33888dd110a11443d487a70936127401e860906123d940a68ee1101a15c487d414d821a4dac04b82eb029a3a7a184c00b1eaa18a432880591e9a1c2c33888dd00ce114400085a30b321e943d3804d06123b8414dc13109bd00f6228849d00163d54314865100b23d34385867111ba1a1403380010f561ea43d287a7007a3d94184804d1dc24b0c91a87291381013690c8885085206dc40688ed0eca1d9c3f48c430d1230ba01ec00b1eaa18a47a687ab0f5206ec01e86250cce197c770804d1eb900f60058f551e9a1c2c3428067000226cc4e084b308aa384a005c00b021a16442cf8b05053618cc005803d00ce10a402c80010f561ea43d287a703760c7421d8f85095e30b44d989af185e10f461586870c4a222437c864b110a3ea43f492350cbe3bc47d88763101910ee18e829b00ce000421d84af0e1630aa21dc29b0c660164000843b1afa386c0f591ab11be4fa221dc6510536002c02c8f110e1a40d218ec29b0d0a002c01e805900021bd421d831d08ab35f4394443b8dea0a6c319800b007a019c228805900021ea40dd8f85095e306c4d9843d093a223402288eb03c608dc9858dc11f510c7631986510ce2237c8d590dd03d6386a14dc00b00ce01643d587a505363e2432086bd0dea3e1432890348537002c0868f5f001604340338059000216442cf8523053616642d1845109ba06ec3d4800100b219142bb8575135a307c6e0927e856f48d49d2400b80ce016400085910b3e0adc864851b0876002c258829a801710ec00082b72192167c2c8851b00ce016400584af053715dc60d400b8002016414d85411c421944005831c85370a6c7d2443b9f0a000415b90c91f1e019c21d8f8908aa3c442388e1b01f2115a238c7a5096a11663d78c2c88ab10ec7c48651000243247c7863700b21c3433888df23564b840f584551bc1115e033845100b200043d28255093a308c60d869317ad115607b8e1a83d700e40f5443b800243247c7863700b21eac3d285410c821af470d86f500723e14328867111be46ac9524361883207b42bc8c0c867b15947da431d9b7a3882184c45127490ade73e80670b22167c29186451d061eac3d28651056e37fc06886f50e161af474342b78c5a016400085411afa3a1c73784af1d8e242a14dc651001636f20f6d26b03d908268d285f2840748643d587a9135a189433387c71dc107b660c81e598261f4c60b41e19de21d841d883b71e720d9419f8c0680d7013c83440678002168c2c884c70a82131202cc06b00ce016415b8de880d70164033921f1bc211f47b4406780ce01ac2cc80590b46137a0efc10104d9019e2348001206d0166234805900da019a0cdc00107760ea40ef81e50c8209a2085d289267e042a0a4c27717dd01b6000928480b30164234806d1eaa09b408080618376191c0c38ef1000201844ce41018002168c2c888352472132a036c05908d2123c03681bb1e9a191ca0081870cc23ba47c694010c962f8c02d826d095a00044ce823711be237447488850202049633c86f70d31040622880011f1220d414d406d80b23d3400090130eae07b2033c059000237a46ec901300ce18ac3ab8df480cf06ec02c8dd90c8e50043308df10b3210c42c887ab0b460ef43998df91bd23784a00864b0002404c17c848b0dfe379428691a91be9010e6f88dcd07760ec414f80431ba1016602c8481091211a400092851bc1016600082031bd211a4942404384ee2f9201dc7a90f4e1994092400180ce00ec02180010cd2500402c81e109120c7202ccdd9108a3d52000c0430002019c6ee8f6f091e3da2021c04300023da401d8043040e3c440dd803b030e07540eb86450c8201f40808059008601b41048149112e3cca0a4cf851f1e3e24070870d1cfa19dc8cb8a78820301640218f4c80b3010c000803b0376191c0c38f68808701b4000803b041206ec0218645030e3cbc08080591e9104060dd803b008619140c3800102023dcc7b782071e1a1c6403687ab0f4a052425684b10d8a098470b41498c5a00cc85e843c820300ec00081bb008619140c38f6f040e3c3438c80670f56168c3d485910d0a0404262849d1e9212bc53d8d79246a1c8a080c06d007600040dd80430c8a061c1048f2f00b305742868f6a808701b401d8209040e06ec0218101033619a40c394010c4e075c0ea814900b21c2c33888df2356056479581511d3d01667aa8ead006612bc02c8c44842b1c2c33888df2356056473a814b1d3d052603e80e10292025c10a82eb9e723cac738870b2069085610a871305d622bc472890b08ad08567848f271e46085473742eb89e612bc0ab8e74842b1cac9f0414980fa03842388f391e563d0c79a870b0291038621885910b3e) (ReplayFast.packedGroup 6 0x47a4849d00e23dcc2a092791c2d01c60058f49000e00e4040849d00ce016400084af183500e600580711bba03f4003800b1e923dbc01c8f7300b2000478680931c2e02ac772881301d6392a055d3a500020532049c70b0c5a233c5bd80931eee04c4725403980163d24316800700ce0164000854100c60bac70b86f5046e00e42588ed1111a46ac40388df0d36392c049813123423dda049d3f701a101c60038067000202ac08580711bda37642a0806303ba36ec37a864d01a101c6038809283bb10c4003806700021eac3d481bb0a82190403186250dea192c33080d11c51067621887ab0f5206ec7ac8f5d0c8219843124093800216442cf8f5f2192146a038c071008a0004049410b815610c4003806700021eac1dd87a9076206ec7d28f550a82190401e8e21030e189478c84b11de219847d4829f01f309dc5f440ab80b203e4055810b1eaa03c472b80fd01ee3c645bd8e208217042c7ae800700b2067477081dd01fa3c220eec70b0c524fb426c8e46833b000414592c304de3c24003870b00b2410412080f71c250496866810f852244da085c007095e1c2c342843100ce00043d587a90b22167c0dd80fd021e198431286450a3601c42c8859f092e4cfc2914093892e024a055c0f90d0a001c0338059000237a46f88dd90e1612bc08580ab0fd9042e6f486531b9a01f48668729185503e6003805901f237a46ec864d024a37440ce8dbb02163b420cec6c901de44da092c00701f2376425786f90d921a140338001054e043e3918c2a81f3001c37c86c90d0a019c02c800101f2043c1538723024a12bc6154125854e18a437c86c907760ec409280eb0546391c14593ed1dc10496153868507760ea41348e130966090463c410f81f2193431480070df219e4033805900020494322819d03ba3d8408788df11ba23a447781e31c8e03bc70984b30f5e1a520f1c6d104de0a0c1458ee083bb03e400384af0c9a18a402c8439021746ac085419d8df21b2434285910b3e3c2439184af1af2125c28d412581f2011400386f90d921a14218806700b200043d587a9037618940f1812504aa3c2439184af08be35e2092c0450002078c11b8629000e01640ce8e130966043c7ad8124833b011400081e3046e1934314800700b212bc09288e90217237c3f640f9808a001c37c86790d0a01640008f550c6612bc0ee8f1901f2078c6be8237033a388207cc685000e1be47aa84af03ba3c640388045086200041dd83b70b3e06ec322829b092e042c01480f922a10776364806700b216442cf82a70e4635e424b852b00b2019c6bc82a70d9200041d881bb030e372c778919304ee3312018c05b006106de18f8fc881c309bc13b828b1b99023691780f280bf016c1aa40078016016400087ab0776168c3d483bd0b320ec42c887a50f4e06ec0338f691e9a10c47c282b5000e3e2432086bd007a450c0c387331e22192c3308ee9053e3e447c6827726ae2fcc5f388dd08c222145f5876703dd001e15a82371e9a002c7b48f850c5a109c218805900021eac2d183bd0b3216440dd868506123e3c0038f8d0cf21bdc326810f11be237447491ab0d2e07ac70d82550e4626f43f4872b0e763e445fd81db0e65001e0058f691f0a0ad47a6862d00b21eac3d38661000e1bd438686f31e2209541498e1b1dd202340f54007856a06ec3d487ab00163da421886610c4a07740ed8f85000e0c2411b8f4d0c5a0164000867711be23748d581eb1c360954788805f0ca63ba4827828a80bf3e3c7a691ab14f239f479985910b3e017c12b851a80bf3ccc7c28f8f1e9a18b421387a51f221cac02f93211dd206dc482833f0fd2466c3448c0880bf0ec41db836506ce01f4070400780163da47c283091f1e3d34316805900020c74774932100fa434c19b83591d4e3e44395864f000e3e3486681311e22393c386805f0cda237447292e925161db4293852d24863e0424b85191bc1001e327872b0c5a109c33c810f11be46ac46b800726cd0c760058f691f0a0c247c782b5046e3d343168059063a18241b08f8d0cf21bdc08788df11d24ca21b0cf850c5a01641b088df235607ac70d82551e221c349f680ed1c9d0d8632987ab0f4e19b437a870d0de60aec788431d9f0a194c0db862d084e10c402c80010f56168c3d483bd0b3216440dd873300d618947c88e7d0cc21cac53c91731f190c260058f691f0a10c47a6805900021eac2d187a9077a16642c881bb0c8a43240c387330c4a39f432586611f1a1bdc18487931ebd0c267c88ee90c5a0ec41db8f3306ca0cfc2fe8c0320d6378424b8f80856b3d340058f691f0a18b4033805900021e940dd82b51c360bac7c484b503d646ac46f83091f1e19140c38c2d17b23ba4346856c861311c47a642eb8f561e949cb42b58002012c0f186451f1e15047c480590f4a0a6c3d7857718450a6e2c8859f0a35095e78883a90f4a1e9c01d92f906c1080e3168a790fe246ac2ff90ba833b39540f5419b81ba137a0a6c5a30b320a6a031c7ab0f4a4cca020c5a3276100f63d587a50c82095c362400b80b200040058f4d007a39d48648f550ca24fbc0208e130a823d64385867111ba486403180ed1c8d018e031819c8083002c000803d1cea43247b0804f1e9a019c3d2814d1e1201047ac84b308b105360508001001600f473a90c9009e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c3238187008600b402680951db5013600394010cc2054c0009013008606ec32381870b3210bc2c887ab0b460ef4399802d064200c4005864b00b2016c0318085251623942a940438002001c018800b133a08dca0080591bda377441a86611ba237a40a98df101c24102016c031000e5004323842f00021eac2d183bd0b320ec42c883b70376015c0168ddd1baa061c39986611b9a0d946fc833f008500b602b80310002001c4ce82372802191c21780590f561ea40168669246a3dbc7868f2f1eee054c02691f2807b05e40d9402d80ae00c4003802d00c23dba016c0570062002c00394010c960164000805d0a8200f470b8f0d1e5e3b94016871900be016c48782771efa197c7bb403d800e50043258001133a08dc3238053085e01643d585a3077a16642c881bb0e6619840a9803d00ce3c147a080971db9019e21780671db63be4820827b1c7a05440ab815d1d2a39ac77685450311019e02d890f1e4e028c7e1405d8002001c4ce823728023dcc78e8f3d1dea1984227805b01463ed202bc0310016001c323842f00021eac2d183bd0b3216440dd81df106a3dcc6f68f3d030e1ccc2498fa5089e18c2018c00708a200c49d381de806311443d58007085e1ea432382b70062015c6e881991bd1015e018800b00ae1c6402c80011f4a3bc42a084f11c41015e00580072802192c00080591e3a15043b48e0a806300c478c8059000e50040188de90016192c00080570cbe3e942a0803d2441015e02b80590aca3ea2018c059006201746e88dcd0aca37c202ec00b0002016402e80572076021401680670a820cf478e40679c16159471440578016000477a8ef90a82033c70340318016001ca00800100b2197c018805d00ae3bd42a0803d13f5015e003805d2802197c005806300ba016402b80f280c7001c3238059000200bc01e8541006a3a1c487806b1e79015e02c92c4807b001c3238059000200b43b5806b00c500c600394010cbe000480980591b9a37e4034890f1baa0c846fa8fcd1b71002e00394010c96191c02c80010b4616640dd8685001600c401e8de90e1618a402b8ddd09ba198c8168dcc80af37441dd83b1030e19846e687231be20a7c0a4403d8002001c4ce868507760ea40188269007a168c2cc80eb09bd00f60008007133a125405e826c806300c40008007202648e408081df001600f401c87570f3d00f634287a5093214346dd8de909661c2c87e8d9a8063000400382d51339002e3428007280202040058031007a015c0ef40639c42381c71893a91c1d00f60038647085e1ea40dd8dc10e4500c60058081000e018c018806100ce128401e40678e263c62018c00b0102001ca0081df00ce1284330803080cf002c00380390002077c0318647085e06ec04087ab0b460ef42cc85910942061c39981e11f61018e0058081000e5004385803d00af117c250403d80b200046104039800e191c02980010b22167c300400b8102001c0058493274d00c638586f91f51002e00380010b461a14136899d0b2202f42654007800201c4018828b00fa04940dd80710062061c313803d0072001c02c800b1eaa3c6401984af087a1c4c86b400b807a00e400380590e16015c003803d0e1606ec0388031030e189c000828b04de00e400580591e12018c79580770ce2238442d871080c7001c01c8f09007a1c2c0dd80710062061c3138001051609bc990805921a60d647b2864f2082085411b81b6806300f40388039000e016401880630e1618a40338f091dc24fb402d8e47121a13647ae4067800e00f402c803900e200c4031870b02b246ac46f856d23e23b6a031cf551de200cc31984af0077023421e4031807a00e4003805900623d540198633095e10f44468877218d00c601e8039000e016400087ab0f4a1e9c385862900c63b84329805b0ada00c446e88e104de221443b934d007612cc7098d7d01de18247238bf71eba1bcc27a85eb05ba07b201dc33700e200e4040806700b200043d38c1b185e128c01d8f650ece15c4613406380b200e401e80070e16015e85e8158807b01c4218803900b21eac3d481bb007a3d647d2803300c63ed433086250c8a3ee402b8ef50ca6016c042928b11ca40fa049c6530e32026202bc03d03761ea43d580710862018c7da86610c4a19147dc80391eb200cc7d2800700b2000403e90cd02623c7472d871900ae02143ff928b235623945428db91f3200d43c8820e80c700f4038800107760ec436480631dea0a2c4ea803d00e2018c77a800105161b240874063807a001c0498f59096238947d2862d007200cc02c805b0a9a243472d80ef1e3900f60498071086200e4003806700b200043d481bb0a82190401e806305d6450c0c38661015612c47108e291c16381c3168328815706ec0388641030e019c01e803900b23d540ce8f091dc2016c484409380e2019c00083bb076206ec0498f59033a190401e86c9030e3c2414f80f91dc1024e03884310072019c02c87a9037600cc0498fa50c8200f403182eb2286061c78c864b0cc23bc47d4809784ee017a049c0390066020403880070126128c03380590c5a484c8d588df012e018c0ee86f52341025e3168059012e4f9477a409780e200e402c81bb030e19147dc8db9006a1e4404b88431e79024e03380590002306a038c0390102001c033800b00b2) (ReplayFast.packedGroup 6 0x1ce417191d9147e15dc2b5838315062aac94683630252082c087909083132b0c0a88a6510be45d49d69209155628fc22990c081a310cc21785a90b6216d454d89570d66034204ec09d05b6053a04ec2f902a22b0c013801d0c4206241f581b302e6430477d87a706be0ce420a843f05ee02720c4c1511586053c30e860f2182061c36286df0e41061e219842f0b8e02ec263415180ae06b44ab414f829e255c93e814f12ae2af456187df02a1056605d8dee829f053c55e805714ca1f6456487df158605e40ac806b0ea20f8c0c38ec3147d061e02b8a65157a1f7c561837507de1f6456483c701de4afc2d48181103a21fc20d82ad236e28120accabd00ae29943ec8ac90fbe2b0c0bc805714ca03bc013801d026206cc20a8efb06be0a9451f904902562aaa098c37506ee28fc50f82ed0261053e310860f0c2e1874717805702f226ec0558791029e0564564414f80ae1f6453240ab886210bc03880ab1505015e0c4819305ba053c56183dd00ae287c1e680ef030e064c35891e90b5206dc0c0419380ae01520c3c05713c201540c98a050452053c56183dd00ae287c1e6816d0eb23dd42128a9b15920fb42018bd50f464cec51f414f8326281402b817901de06640ce81dd1e8e206c8ba814f0742069c4c483fd030e175c7308ac883bb183c00a89e10f5a03bc30e8617004e188471786bf05561a3408f905a833b06642da8057143e0f3407783d9033a02840c281b7903645d40a7419d87b206643d08193140a015c50f83cd02da03bc7ba92f9084a2b247c18a3f075a101c1718f4704c6262440d881f0386175c8ba891d10e2218c0cb93c504fe0c341a087c483330b443d6861d0c1e10bc4f08199014202a454d82dd0d7e13220ccc193140a08a415385b500ae287c1e680ef0c3a185c3078621030a208442788d91c5e0b644dd41939d3a101416281a71312175c200818703130e2c4dd418780ae287c077842507460f7456185b5278a4f0c0908127155639ec51f406b804e005408f405787ae26ec1c282d71ea601ac56489bb05ae0f5c0778a0500ae4a0451f81a71312175c09393c5259a2b0a035c9bb05ae01aa0aec4090549053e7ba92f9034e41da077c14f12ae044450f80ef1375056640581b281df03bc532810d029e255c0888159143d053e2e1810d035a299430e86170c1e18842178435029e148c0ae8ac30f1a43043ef87cb1c5d05760868435085e1d3c291415b81ee37ba085c375147d03be20b810d0c3a183c00a842f086a008c0bc810b15860e243ab8523066243042c585bf039a403454d80c30d8a278451f80ef01520dd480b415987ae0b5c1c28157884a0eac0aac757065d054e2e380bb031905460d68a64829f10bc21a9394829b0fa40c6414b86f2403a07cc3d701f105262e292be82631d441f1832e824b0bb42078f9a821f3f6423e84892269042e21784350eba170429141018f4a05c42e4918481f30bb41bc832e81e7100c1b140ef95861a4c4f040eb8712073419840e1818a064a068c0c10999033e2078f028157024424f40a3886610bc911409f8b764caa04bc2b9231501de218842f093601c403b81b114a901de2ed80770b7a17da03bc071086210cc2ed84df12960f1c06285db00e210c42178435035203b44bf91cf07e629ec2d98077103645d49d6819126e229fa03bc181021a01da018c031224102563e98a708127101490e4077885e10d4833407180e210c403b846d090a11fc8aa407780e210c421780772292122c8a2407788f211cc8a64071885e01c403b408d8b7602162ec85f680fb1f845674077886210bc8a391570902454a038c071229611bc8ad407188ea11ac8a7406380c629ac3ed8ad480c71f8c031406d8bc2169a035c38507ae3dd2034c61d0c2e183c31080671c5e3c4c561406780ce1f5c3e98ace80cf2b543ee8ada80c71f5c53b406189123cea02fc9150a4501761eb93ea80b70b340e6826680b310c4217933680af0ff40d3898880a710c421985e701b6137a026c6df09b9010e3d385dd230900fe39c868501423cb2018d12d0a624212016c67b0cfa0a8a005c639007e48dc9a340079fa63f42000c00b1f0a002c0218f3300623e0400080072192056c73e40078016001ca00864b00b23e3c81f800b00b2001ca00800120260be40188f811f1e18ac0168f8d0752010c1db832f1e66237c46e88fb24321cfc3958f910cca199c7b48ee905660554285814f11da3a9c19b8f110a4e023c25081de808700c400080072026191c2c8859f064201ac28f402d8cc2198c32f8f69056600b47c840398ef61542018c00b007200c47c740398a1a001a018c031000e000480983a9076e1ce4287832e8063002c000800720260c847c78031280200e43338f910c561cac3d5842f0f52191c91a8f8d0c960be402c86fd233219b201cc00b1f0a1e440058001000e3e4480983211f1e1cac77482f900b218ac8cc93e48063002c7c2402f98821f4c61f402d8e564b04922873e8017002c04f8007092a01b2005c00b000e00040188043005a3dbc03088351f4900b60218001000e191c016806b20260c84018800b2802192c4ce8237085e01643d587a900723dcc7bc8e79106a18ac0178f0d0e32024c1a38ee511c248d442d8f77056227640a5826f1c963a8c1ab91da807300b4003804d03be124c01c404d8376)) (q (ReplayFast.packedGroup 6 0x1ae02680ab00d615dc70240278bd6014c0d9401580860054394804d05b6272200ac043002a013401380531331009e02680e90bd6063c011d27d036500766fd93ac802b010c0268069154a005427480a2802b010c02680690e3a06b44b48685154a16ac37a8431004e00742178015015227c41ec81a70d62266456d85d107aa4be409f8a512412049c1fc882921424f1484d90a71226044423782030f610056021871d00d2013400a802312d204c406183d9034e1ac44cc8adb0ba218d497c881b06022942098c043009a10c4217901b2032407c23780a3952601644e44095a24e446c237911e80e30f5c0a5406980d2010c05189c50086013403487d3139101a6021804d014601a42188433085e016403581e101ee03c448a84c680d72a3c3e98a9280d301ac02180a3009a01a456d87e114ee0b743944069885e01ac63685ed0992028421993230086028c02686c9012a1f4c16e896300a601a2035c04301460134035818700e103a604a8adb0fc229da04ac7db012901c64b487d312c501ae021806b014601340388adb0fb6069c5384071809a1f4c3f081a714ed01ae021871d0d661a14051804d0d9201ac2188433085e499407685bf098d01ae219842f0b16131c0bc80a10b96162c0138015085e10d403487d30fc23cb431a899914ee1ce440d91752412294497c83d700d501a62d78adb13d6264c20087db07a229c40c1881b22ea247477581950f8a292c090876108060e04098406381ea05ea021c043000e01f4031404380c601c42ee84330862137c00e80ed0bea010c07a800880c7018c30b861d0de603a43078431086610bc06e891509be131c26285db017602f435f93850365018e30b861d0de610c421980630bb6066a031c0690c3a185c0f585db000e136c2cd858b00c61bca0f7c10d014205fa031c0630f4a187430b860f004e0074310840507ba47a4360822b05720efc212829d06a20dfc97541eb8c2e187437984330862066a0ccc3d105f5040600083bb07520ae413240e9886210cc2f380e909bd01c603b800700e204043eb8e05151104067028077000e01c403e8a9281270ae4049407d80fa1054152807d1df601f420a85e9004e00740a280db033d01f60268027003a06640f58e85027e09542f281ef0ba2082c5358a45144a2abc2af93dd02222574080807c841717940f785d1009a083c414881d04161f8c50a420ba16e1f8c1058101128507be02681ef131909de2d7818884af0e0c90d4255886210d42f087770ab501f63f1807c8417082c53541eb8332013412a81eb04171f741054255833209062f58ec10365083e904820f07e628d210ac3d7031506660268199131a1f749c28992833346dc742821507f2066210ac5d10bca4f7c3b08409054a01343d384310866083c415886b0fee137c10a82410abe04a429b857d04aa28943ee9385145509569e18ef3127a05c4734424194723bcc50c421587ae0e1c07a8424841f482441e8a3884171f8c53841ef8fc625e20f5cacf0fc229aa0f0c431085e0784943846f03c711f47f141e1886210bc8a2806122a9077e20b81b28157009c00a842f086a17043a780aa82b7157c0ad93ac83bb105415241b78aee126a0cec5ad0b5629c40518a5a83330ff44fa41898be6468c85b415b904e17ca0a7c40f07021de4098c8ab25f103be1fe93c281a304440b1404d886210cc2f2804c814b16bc2d5894e80af1abc8b0400780ae029400a8027000e10bc21a85c101574b34035c11f0a45015e052800700ae1704055405792ae015c532800706de1d440358130815702944ab805714ca034407783c7002a009c011801d029e001c05190090b66060440e887f0c3a185c3078621083602ac50282a91c6605461f390ca815702944ab80ef00ae29941e38015004e008c00e814f000e028c80485b303021ce4055881f10c61d4450f83132706070c17189bb147e042e0fb838304390346068814e8157053c16d89ba814b49f400340a38b8a028a003c007137502763d39338800f02940a88a65013a287c0a782db07120164541800701562b0c077875702b6255c7a3881f2182205c3cb81990ef2042a087c757189d02960a88a65013a287c0a782db07120164541800701561064040855d158603bc0b48815103a3d1c0ad8956800f10c421786dd000e088c4f082a9140a07dc51f8375021e387c7ee409d9586054453283c9029e03bc2178435013a0b3c05280d106ee106c0c4887f1102207443088171e8e255c2e181990a361ce418890c105c63bec51f419981de10c4217855d0aee05a47e98a82831326240a7815114ca2b0c06883c9083621f48ba883d155643042188027003a10d422985e10eee04fc2ad40a59586054453283c90f42053c07780d1014a255c0b68f471036430420c81b310ce225477d880b140a28fc3b082e3219d029604e80b902a2299407781890d0a029439c85c323b215742b58377155606844c48193a75a04a481140d187e20fd41f98a05159222544c440a5829e02741f28ac301a24d8448b8863029e02741678ac302a229941e480ef004e00741bb83130622070c17082e32182098c51f8779075a0e0c2298efb014906260a7809d07ca0b3c133826907660eb40d089890b86054453283770002070c04e83e502e22b0c1e480ef08620074217818d230a172c0c48313061a) (q (ReplayFast.packedGroup 6 0x187c30c8611037a006c31181bb004214a4295852d1436254c56281110fb238bc10f80f701222a0439486af067a40240548ffb1ff212047fe452d837a06ec3ed8a2d12ca044485b881f043e205c040809102d2158c548452b837a006c01281bb06be0ce4078821e8a534bf41c481a102e6021400483eb096a1462292c7d314d9147e3f187db15a114763f087db15ad146624f8ac50fc22b5a25ac7a7082a4632236c413037a06fc67b414d8b920532210c5630ac22a9a1edc4b514220ddc518416b8fba299a004c00902d60e841c384ae83971f44717416b801210142018409080e0fb49c281cb13ce2b5c513898f148e05ac50441cb83960024202840308120fb43d083db02de17442108a2d13da293450683cf04520b8c3f38829241110863e981ca87b7072c0048409080e1f4c4ca41cb810a002420284030812101c1f689dd158a261451d8a01143605ae171816f0f464da44148eea81e73cc440d4009801205ac1c580f3010a1e943d389c30317271c3e989b882d700241d4842481e700241d4818a81070f6c4f389e30d16275a004c013037e006c0e0802101060f7425483bf0056002434287bf0185020e079816b037e006c0e08421010503ce0b580f303950f6e1ed8acb0d1e2a7a1edc6930d1a2a720e5c1bf00360704041c083077d03ce97e80f282d705ac210922501e505ae00981bf003607041df8425001211b4050816b02e205cc009801b07160e041c3896b1262270c4cd81cb134a268c1e887a10c6a08a41fe933a81e7270c1ed89310b6a0f5c4d18421034e06c44b589b91b6a174440d9175241203cc4d24515837e07041ec939926fe0efa288c40707ba4632286c38b0f3d142e0de801b004a07040a08fff028914161aa850515ad12665368a670fa229ca079c1bd003600940e08403093203ca282c7d9159513d63b3910a89e715d42db932a81e706f40e080f289e31d9c24a44cd8aea2bc2265c5b12625116e095849486ab1f543ef8ad0810b02140d781b1013e0d540888a13144e16dc2ba90db09950d5604f8354810b06bc0d8809f010a0d5649f895f05df16dc2ba87d521b62592042c1af036206a40128013023e027c266845b14da25d47a3881b22ea15d404282ef14ba0d5441e840114e5116e0d4845b131e16dc2ba87d521b6265222dc3f3079a06a400d802509e215d40428ab102824eb409493c31052412c2d9881d0ac22a7c0be8a8b0142116a042c5b7010913c61f987d50b6a4f0c26d84571569136e2ec856f26c5133604f8a1312e2289c2db85751e8e206c8ba93ad010a285a265c7d51459129e25389c2813f15d404f44c58c3e184447a830507ce1b02177c2ef146112fe3a78fa6897b17849a444b586e60dd450944af838206ec3ab832c895305c43d283e92319129e3ea89c6893f1f6c3ea8abe89334e241b2449585c64d12249c7750ede080c182448986e24a6a243c69d090e472c2c58597235a0e94341448787420eb48d6858f0d0511fe14f91ee88e31e1420c446f83ee478a236c17502ee00a403192ac88c30a8c091829c88bf40847a3445b8b6e110c8d985730b3a14720c4c5d10b5e158c0c444599a461f846a184578aea0eda22ac233094d113e1fa83f1077a352a220c1af1a8606b469187e124fa352221ec4f70a4505e60bc87b888771e143c0814a887315542c685f6886b4d449b0443388ba448a218c7770e86097c20c40ad8a3e02b428d442f89f249c220cc5e10f750ef68db8ca68777408c0ca43b78bba4d8a12fc6eb0dca052a129c25304be0efa1bfc9a7137e1f644e343798bca1ef21b0c7b70b16164c3dc918d053500ee8c19270806700cc241803a86b30d641b08c150fba305a1b0c7e30fc230fa1acce1d18750d5e1f389d3254e46b4352814a82f3197c8d6867b02f10d563bc88f686a319ec330814a868f17448ef85f28637179425486e509c5001e003831a8683001c971433d800e4bba195c0071bf908be003822e8653001c5c34321800e3dfa18fc00720bd0c7600393748627001c9bb4309800e1f3a17dc0070e910bae00386ec856f001c36a42b5800e3702159c0070a29034e00380d28563001c22d429f800e1e1a14dc007097d0a4e003892c8247001c09141f1800e07c2148c007088109fe003914284ab001c36b420f800e3722105c0072541080e003875a83d7001c34f41e1800e1d2a0cec0072371066e0039114830f001c920417b800e12f20bcc00723f1052e00386248053001c01441318bc21692074c6db0cd502de9b4887e81630f54054916c81470ecc1d2832a813b001c05880b680a7001c3208122804f23240628e14802b08ac15d82a2800f00540298027000e06cc0b885c3013a028a055c4112379019e3bf8256802b00540138007270a019a035c40300d5029620282b9232501f605c826280ef04340c0406b86f2182a033c07d00cd01a6200883c80b30b641c5822480a30f74028404d81ba0a8200ac2dd002a1c9a021c475091e3f8200ac015000e009e2ba8076802b010c02681a7008601a400a85cf004e1f6c02682dd00b21f4c0528993035a258c03585f303122324515917500e24824525406b8ac601aa052c043270a013602680a381d249f40554059814a06b40ce4027802a1f6c0348027035a296c2748a5500b226a2013c0150fa601a401380a3270a2a82051c04309d2) (ReplayFast.packedGroup 6 0x1b7c210c9a704d7271c3ed89b882d705140b593cb0396107c211851d23d1072e07d826b054e08fc0e5426b837e06ec13541cba2c21bec0e58a6714ae273c29e85731f25072e30f86190c22188c21081cb236e0d5424ccac50fb238ba210ca970fc62a720e5c421140e2ae41f883551d0a072a210c61f0c32184431187e31402254c0cc8e328397278c4ac8a2106d229020b5c145037e06ec07d93cb010612640b5825b236e06bc01080850b2210842c1408388460b440d880830396003425345258e2a45fa0e5c5250c3e18643088623158a072c55f425b8c3e186430886230b39051630f86110b2e0b4416a825b028a1af411f859705aa0b4416689a713721f8c4df41458c3e18643088623239e05142cec16b14c2391455f459781f603d4342861f0c22165c36086c505ba0b6c164899f133626c44d3859924fa24c22ccc0a91ce62f522cbc61f0c2246ec2e285130e3a1afa2c9c0bb1dc5164652b8021152d160e533893f139e06644fb457394ce29842768a568a7b273c49f80a914ad0d7e1af833882d714f43f0816a8a7b29b43f18aca85470a8c86145258a4a2b5c3eb8aca8a4b1f743e98ad08a3b16442c9918c834b069401042fb8dbe3aba151c51d0a4a29ca150c3210a7908ce2b5879c84230b242b986e30b1e177c2c180dd09f215ac150821126420bec8814211854215ac3bf840b253a0a8c10882328b1f13e42b585df08c600e2119c23306421e6a2c1c6e3037a01322bcc2e306e64cd22b9c2c3263d14f62e1819d1f4d0bee990853c85e70f7417d40e58e4e19ec39440df81ca037c014831f05e515b616185698446011410e45678e9e1e522b2c4fb11fd132680984c88ab70c7c46a448188ba4c6a1b1c59706c5094e0008252816316cc0584061890201821aec3ab06b912be16a84ae828b0f9c0a244bf8b8212fa2aac3d91e9504961be81248a9717142a5455388822cba2a7c3cb26a109161e8824485030fdc140428587ee0a121c7c7a519950c5e1c783168a630f2c6f5452f8ba621e2117c2b5045d04b61b9812c8a530f0c913451f882a441228cc3f91de5145e1f38f5682ef032c85c817702ea119404e8029089a485a28ac5e10a230f742048178886713e42b4843282f305e490344558bbe458a14fc5170de2115414f44d18b5a17ac2888c1709a20d62288c5ad0b5e06b457b45058ec20a52268c5ad274616bc57b85a909a22f8435980c1266113462f5926b0b5a4e8c2d78af71d0a134420b92b9071a0f840a944d18b5a17ac9358e8518120fbc1e282370b5e2bdc1ba84d117fa141420d82a705522fc4285c6e10e4d141617183ef0b5a160c2c0887d10fe45d49b4889917e222545ba44d19d761fca1b6c1bd06d90dee1f3837a895f02f475e44a7837e07043d38409077d01f61f2807c8933141424c449f87120212244c515001111be1f9934b1ba510e63b08488885f0dc4171938286f71ac49cc4145837e06ec0a2426b87ce09aa1b4c37112890d8e2ce84d10aa10d5628f8a730fae299a1a2c1c103764c9201dc45d007508fe2bf8084847b05cc3d28510828b1aec1354141878e16cc0c0413f8222117a010c1410ade04fc0a085d9047a004c0dd8021010a12bc1d083df028a0d544f385b9153e030c95a80a9068a291c1ba9017128a08fc8054345837a07043bf8364828b021409f84af074205043ea87df054a2b440a289c6827f0d1409f435587e60fd41f7898f15ae14bc523413f8282176400d8025010a0df40d4813f08710d160a0808507121ddc253414188ae0502177c37b08dd05060a0836f05de0d144e187d9028a2b2a1a2c7d505df05041b78ad7138e0d540a2c2db25f905060428619037a006c0128623038205143c5837d095e0e841b181a90281051604281450712129a0a2c025003602141778145047a12bc1ef834515621f5455a4345878e06f40dd836915ae29344f687a10b6a0fbc095909920ca41e41a2842f08360a9c01889c6885f05b443e887f10e2207411d93b886d31f54523876702564262177c1bd06fa142c1b4423d92be0bbc11e442187be09aa19ec777085d08f63f08952806306f40dd92fd06de0cf428c81a1035e0e0c3c78793043e024407b874f006214a4012801b027e00240dd89cf146225d452981270ac6400c836823d210900c6012801b027e002430f86190c22188c5308a81157e127c3ef8ac51c5e12f42818aa708ce108429880308a9b174490445418552106a28cc5190e9e0cf228cd2fd0712002497e833d0e7215041f58085036612d428c454186de273c49f8a6d07120e0c1e885b5142628c46da811105c647da25ac173096914c64ee82a9140114be20681bd038204ec3c4452d85522512295c5d90ace17da19ed2fd00120e241c18085067a273c5098a3114c20f2c171852d12ea068449f816d216e1fe498b89f704520fdc1cf87a30a5629ca296ca3105c629840c7816f07f217440d99209105220ac4358ef30ec225b453687a10fba1f4c9b48a6714e6140c4fb433d80124bf41c48085067a06cc1c1836f0c3e1864308862312da127c2948a1b14762afc4ee8ac5130a1e843ef81271c5e1c9c3708a0105523c3a294c1bd03761f84523898f1132049c415821f102e020404881670ac62a2a19ed2fd071202141b781a1067a2774295852c867b009497e80130712068408f808506de)))) (q (q (ReplayFast.packedGroup 6 0x1f7c55d44c58fbe1312266c4f3099a1f8455444cd8fbe13cc3f084c5a4562aea237c4f3158e0a6c93e8ad9035a11b63f08a74853708f44a884f312aa10b421584c512c20a6c4a685ab099a25040ae896708de11b43d185cf0fae16244ad883105ba4e1c775893a899b13cc4aa87db0fc6259c915895a898b13cc4aa87e10fa61f744a089671eda256a14dc4f312aa1714262894105361d644b387d712b5131627989550fb6080c4b344a981ba05da1cdc7d5158d0a4e27985ad0b622a6211ec23d02520a4c095812109890a4e0d0829281a7034c47f43958fc21f6c56c429389ba08f4149812912ee1f8493e8990852704a41cd423d89ba0a4c11e83950737068c9c289910fa61f742548996872b0e5426e4317862e0d321cac293047a49f41ca87e109990e560d0899086a31a4c25d40d389fa034a11ec29306a2250411e87db12cd08f61a889410fc2258449787e3101608f44ad4351925e0d441ca429f8b820a7a1cac51112ce17a42038429085a173429a88b910de4e1477d93df12c224ec3b087a108620e541cd8495069a24e41b783d7084a24cc16c87dd12b514469c287d312c10d462d68321a70a25820bcc5e902f10a4e214842d0b9a14d445c883102de0f6c0ca8dd322f20e5c1a885ab0b5a0a4c4b38941129a25842f28178852706541fe917905260c849c28ad8852706b45378a3313f229641f4854b05251376279895509e613740d0898689bb13cc1ed849e89a746dc50144cd834225da262c92f1276130e2f380db0e8112d63ed8a6e89533db44c544a791621d84299449f835a298a24cc12111550c4e18988b9106220f41fe91b713f110c621684290861124e0ee8976891348ac534447f9e8e16d483a446f82da05bc236c941034e24ba1a8c42d08520d42031c0cb02ee035c03144678e4a1d0c0b5443b87e20fcc4b74431856a4402211cab307b6264220fc5d710e90f6e2ea831324064eb21c7c76122150dfe1e38377231236d21bdc8b711050db6095852886bf086425143578b7617da1aac2ed1ded0d4615a88b30a690d1645284ba8683117448a80f109410ca60b7842d085616244188194864345e40ca83f314e90c7e3bb9270863b10b4214812f0a6a22e44188dd2862710b421481290a690c262f28ed685e70b3c0e6892685d70f6496442b79b6a3c2c24a42b5885610b442e428587921e841f98375050a377a0bcc40907ba17140bc42b38566361c3ee8d8c85671f5c3e88d84856306a45dc42a181e213820e4ced90391002600482a08547002417940df8012037a0bcc00902f10a7e00485108537002428a429380120a7a13fc0090ab505de004817684f3002423f426b80120d4212fc00904bd096e004843a84ab00241ab423f801210c211ec00909250276004809c800f0024003422f80120d02107c009045d082e004838e8407002419441eb80120c820f0c009063d072e004831c8383002418941bf80120c220dec00905d506ee00482b68357002415a41a580120aca069c00901a5067600482b08337002414d418b80120a4a0bdc00904fd05ae004825482970024107411f8012082a042c0090405020e00481ea80fb00240f0406580120672018c009033500a6004817a804b00240a54021801200a200dc06525a9004e1d187b50e6d002600481bf010600c403e8021004a06ec13183e7002606f410f80f100360a8a03ec083001206f40dd80f7043d00960048083037a06ec12d838b04f100860418009006206fc0dd807c8027020c00480310382021424f810e801300244d380210106004c012816b138606a40d0826b126212d41f383e31df60d144d1838d07b6047c088905682d700244d380210f5a1f840d289b8801300840418009047a0f644e184b50356062a010c08300421e940b589a7001212241bd8409036226fc4e387d7137105ae1af81cb06be24c44dc826b0fc626fc11f840f02d508fe010808306f6266c236899f05520f1c4b583f3082e26941aa882922ea207443e9171083604341b7823e86ab374c1aa435f92d6008404181bf037612a403e899b035e26e413587e30826103c4df899f134a3b0415489a3028a0d5691589b48043270c1aa89a700421f840d789b880430d544d389c300421f844dc43559386020c0df81bb00120f6413286850056129c0d8818a868b266c4d3808305524c5c4cf425b810606fc0dd931d001108fe1a293d8839708fc010401b803600941af81b282d7114c3bc8efb06d905161e1846e8107187c308808302d6051435e86bf05a2133412d414582d61e940a281cb06fe08fc1aa437f883e108c8c643558c3e1864308862306aa126453041cb828a072c0b580f50c3e18642cd930d0de60b04162837e828b179407a81cb24ca1e940a286190036110c23384c181960ebc15241cb898a05ae0b581cb0843398417dc3a111e9072e27982dd05b610820b5c0830e3a0b7416a81450c3e184436284c1098605ac15180f5168505ae252801b0f4e179473087cb05f613741d784d3241a1522041c08301f640e2041c4f302d6170404182dd0a7905ae279816b0396020e041825a839747a40e5416b89e60b6c16e8de7084105160b582db05ba14740a281af0042269a0a2c51d02d60b740a2853d9bce0a8a28ec16b05ba0b6c28e83a11cc2269c11f826a8a3b051407a816b05ba0b6c8d685bb0a26) (q (ReplayFast.packedGroup 6 0xf4411481811b8a0e7a17ac29b104a08f40d190b7145210b4215928f10520b4c0388a49034e3bac4c8429b834608f42d7816d085a10ac3d185cf0b110a569c2815182f20ca40d1823d0b5e05b4216842b14ea1e8c2e787d308da21d4537881b034617049d0815114b22f544e84179865208f40d182950fba05e4293815d054a04c43bb85110756104c4fc85fb040629640cc89d1254e0954104c23f1f2e097a0bcc23d052a1f74194829b02f24e14288417986520a5411e87dd0abe0bd40bc823d041213b41898991063a3a1452443139d0a080c4c0831d146d082614d81790a0a082214dc2f502f2297c4bb83130536297a17ac1a3047a16bc213842b034e29bc17a85c1060a08bc28b868514b2274445384b685eb08f4276820314b10a6e2af823c8413068c11e85af085a10a4104853282f308f40d185cd0ba2144414d898314be10540bc8379236e069454a89ff254e06644ed429b82ba124a14ac29505ea0ca432a922b1eda1f2c52f89770ec20a6a14ac2f5065208f4534815d155a173414a876102560e6c9c28acc853708f42e6842d08520a6a14ac329052a29a217ace8505e90d160f5879685eb0ca45198f6d1485051e3bc900d0b2a0bd40a392690db21b4c04292cb00490bd617a8e88865308f43f087db0fc60d141f983ef06520e544c88efb14910ca61f783f107e60e5c194839d14863bec4c5439d87de0fc41f9839d12e622544f9439d9df61de4281843a8653068c11e85af02da109c216842b15a6265c5078a4f27022adc2e685c1060a4e8443a81510d0a2a8c450832913dd0d1611e87e30fb61f841a2434186821eda1b0c7a5257e1bec1f187510b1a162c354869d06c2066c1d587370f761b640424345847a11bc1a283db073a2acc1ba855f14923bec2114345834608f42d7842708562b6456985c1060a4b349d081510d0a28bc55189ef216e02a41a28820873b068c11e85af02da10b421483db1566157c2e6842310163bec3b08a490a6610c409588b9073a21bc1a643db847a068c216842908424b345568a230abe0f6c85b898b1036129c405446f88de0a941d088f524562b32237cad915a60c86182856b0ace1aa434e82938ef61dc4012423d89e608f45318293158e0c84237423184620782190c4f306422a6411e8a6305262b1c3ec93a115750c86279823d14c60a4c56383210fb22aea21cc10d097d0c86279823d14c60a4c563846f034616cc2798427085610e441088a508fe277c0548321097511fe1f388f48873068c2d984f31b6a2f542444329815212ea190c685060908f62798293158e1e8c0d181a7130e175c200823d155204a41908328847b068c279823d0b6a16cc5608a990f4a018a11ec1a309e6069c4c38293158e10042eb87a3047a0ca440d8121024e36d451e8a1d00d71dfc0354369834605b4216842b08fd0c862da9385158108f62798293158e08f4190429389e60a4c560842115764e1453188f507ce277c15785c1257e287421c8aa906d2261c0a284cc86d313cc1498ac108422aec9c28a6311ea0f9c4ef82af0b824afc50e81a3045e3bec54c8a3d07de0da2240d38f1cc110e627987770bc21ee41d0829311ea2b0220fc6d3090d034e225844d04be034c9864293883e13cc1498a630caa137220fc4f3130e0a4c531841f0baa131220fc4f30526298c1f981a30b6a1e8419487df1d0a2aec51e922b025e2aa2149c1a30b6a1e840b684f3085a10ac0ae8aa9034e261c2ea885d105213cc0ae8aa91d0a0a4a1cdc1a30b6a1e840b6842d085210ac45a4321834e261a149cdd3147908f60b7842d08561e8c20f41a3847a13cc1908ac10526261c4aa81a314c61f7c55d8439087e0e6a21cc4f30dbe0e6a149c23d09e6255424f843909e608f44aa85c30526277c1a8c3e501720632149c3f3047a13cc1908ac1079205bc21c89550b8612041a88def031a28741d48377052621f420d87d50552134c563429382de1e84279823d12aa05c4216842b22ea21d49d6829301962aa2266ce851479120627985d50bae1f7c2408aa886a302843d084f3047a2554213842d085602ec05c8a9905260d4221cc4f3047a255421c849e896b178c08f819e887308f42798321158210e455487df0faa120655d922b158d10e6279823d12aa047450e832115821f5456387df1d0a2aec51e86550f9610e44c3432189e608f493e8954853704bc6e992030a7508f614d823d0aba158c2af894912a213e4190831f12cd0c8614d87db0fa60c844a0446d8fb6147214dc29b047a11b493e8ad90aba158c2af8a8d067a2aca236c29b047a49f42368991034612d2236c46d0abe2aca236c4010b9e1e8c2ae8563151a17bc1948121024e120452442b5885a10ac4cb8a4f02de4af4904429b8fa608f42ae829b0ac6157c15a899712fa0cf44c142b583461f4c236823d0aba158c2af86550fba2a1c19e8aac85371f842e887a10b5a05bc15a8829035a29d42af920914be114c519423d847a13343e9829b035a08f42668515096914763eb8a688a2b49f414d44cd847a0a6c27981ad14c649f42374489943a3b2c4ef435190ea277c450835088df1f54560423d853608f4279927d08de133428884891552057453144898912297c7b687dd155912260ae87dd09111446559815d14dd133627984cd15822acc91587e3159913162628aa889bb) (ReplayFast.packedGroup 6 0x2f4c29e855d0ac6126c6c6453d8fc21f6c2ef85ab07e20d1c09081271a9a1dfc979433d8a5a0fc43f187e10a7a48ac2298d9b1a9216ac09383470aba158c19e8d888a7b48ac5e7452d8fc61f6c17d83211b3a1d3c23f830512da3234342859916d111c6005835520f611c42a885150a5a15742b1853d093713e42ef845d24e24dec24d8447052606ac8b5452d87fa0d1c09081270bbe15ac94e877f09cf349c3e98d2488e30d5483d800b08e20a941f681310eee114c2738127068e15742fd86e50bfd139e69287dd0dbe1162238cbaf0fba48ac5d64355a4fa0d5220ccbd518d108fe3a6823e85f70bec15243558016437a105c5eb0dbe107c2f0841904164e4a174d2091a39082e23883a1041606ca005c52d01b621640ee800b27761f6c3f08d9f19b616ac1748c8f05520d5431042e98a5a077400587db0fc2036c42c8cdb0aa2178c16a84e70c1d002e29681dd0c3e14b40ee858901b6216430b85490fa6002c0d08b408017349c1fb8c690d260f4c11487a102da2f54054881b10423cb43138871109e229417c82e9049a002c25c45498c2e14b40ee80db10b235dc6338d2507fe08a40d08d770b9e1e8c633858920f6154459f816d27222f542b5881b103a21c446582e30be616442b18f3f1aae11742a48ea48c2f14b40ee86170aa1183e27c856b0c1e449482282752225185e16a85e3007315ac01c4309882a036c36f9033061114b630b81dd0a5a1f6c3f1832119b114b60ee86170fc61f6c06d81a110b211fc19083f116d2352c6468d9d06ea14b230bc61703ba186665b87d7064232ca30bc47f01b6068442c81dd0642053430c86250c2e05b41fb822917aa06641e8881b1aea1e8c43882e3259a33c2313c16d1a4e31a467a83f704520f447fa46118c2233d2312cd230fae349a311cbd51b6a31321aac94506fe0dd41aa462183422daa273c2d50aba158c2738d8c86ab346c1aa8d4c8c3f32d43e98cb68c3b105405a80af01da12d230ccb3d0fae2d0230bcc650fae31a2308c7d719e105366af87d71ac5013e9d58f3f0eaa0092025c1e7009e012c0a642b9864e471436d84e084d749541354101880a0ae411583d90202099487c83be8c1f177c193860f2245134e39a84d28c1f0c9c97a46078f562f6a2d1c45d2172168a136c26d126e09922d1c45d0bbe3a9430391830b45182e9048caa895701cc8e1406d8f4e01b208fd007026a12d4255811e8147073405191868c0f117448a4603843e4f9c8e246019a0a1f74681403989f21c9c0e086610071070639480e5038217fe0f58794890b4494893848522350ace2f582b31b121f4c6c545fd8b1a162c01c45f9852607ac3cc45f58fa6366a017c02f0fba4f222f7c6092021025e202822b07b2025c131802d0d7917660e68e3f230d172e5bb87d316e916f62ef857109cf1174393872926f61b6c0bd41fd864e476c88381fd23ea139a2dccb8b0fa62e222d4ccbf0fa632f22d2c7dd1a99168e95786f28b3f0484035459d96ee1f5c5b9426384d21904131459b879e0f3459f459785c604449a9459199ea1f4c67945899ac21f4c6b145838ac60d1a013c0270be50de61c4837884130a941d581310eee08222a8c5510fc61f6c3f08db28aa315443e987d71ae515466ba87dd1aed08269538209053514f629e8d58808f126c02384a0859f0b3c39445178ebe145a03dc4f90aa201ec94e45738b1e083a2adc7611015152e35883048a93126c22381aa8a7b1f4c6ab453b82ea409a060c0c1023514d60e68fb2818305c42e380c10657129419545338fc2366a1aac37d06a9141e35c86a700490cae28384c686333a4c195400180020c620f1d28700c2078c8a2428f87ea0ffc9e0411f8272047c0c3828e8a3b0dd41bb8ce68a2f112c9e6451597621f4c5d7451189ba14165e887dd17a513763e987d7179d134e0c383be893f1b6c3934317893e30ca144c3f1024e0c5c1448190899b16cc1bf4289905a45d43b0885510fa0a243dd41bb894a1cc40dd4255a54e066a0ded2a704aa274c0de87750d6913168db8cae897f04247b344938d6e1a94012443188621f8c3ed8da883f307e437084131bb61f243b7817a88db0fd423640d38f4e17a42b280d282a3124c0a844bb96b61f5c5af44a78fba2d6a24fc7d7186d0a263648288862f0fcc1ba8127032220b4415917510aa21ac43e831682a30544303449382a21fba244c22d03c10ca6394868503160ca20d1c3d90345121e1698f7488df1d1c3aa81aa8887110c301446d87e2333a1c8c3f709290a261c8828888771f743f08d66886335ac3eb8d66885b0ae415a442b9a1642dc5ad44298fa62d7a213c2d30429108e2d78b5c87b71f4c3f08d6a873b35a43ed8daa873736ac3ee8da8872f1f5c3e98da6872b20a441587e710d64dca1bcc2f30f390da6349859882af0e1c0ab4329a4b21ec218ed2a7034b17940d243138d0a0cb40e1824c85eb4dbc90441a58f721dbc0d242b5870e415214dc5fb04a90a563e586df0ede17ec0bd871e847b1e743948ecd0e4e197c0bd41a385a64be20bcc0db10b105460a88179052a0a6c56c82f50f42068c11e85af132e17441b482b5021a044451780f98eae03e217ac1a702a10a6e14a823d02a21f4c3eb8acd053620940d1816d085610b411e85af0f46173c43990b714520f5c1c3875700ba282c1ff82f513d2))) (q (ReplayFast.packedGroup 6 0x2da42e88111216e206c8ba92091a960e042aa8c8d01621ce49a742118422001a2cbcdb517aa315a2b2c12707f20cf2105c8c9119645d440e92091b6a339a005c22b2459001e005815d000e002c1058cc90fa64e14663420b80164e14003820b08bb10cc66d87dd19b110ce3e987d719ad082e003800b0aca165c16e85ab0866117465f84e90ac6082c0d385b88867336c16e85ab034e068c2dc8cab0ba20fe40938363278a16a408885710866326a2b2c00b000e1f4c2b281ad162d15962e787d300160b7400385ab0aca1174624902f0b522f5427493c68acb1f4c16e85ab034e068c2dc8ca908023bac093882906c620742d490b70ae23264219c3870479082e2e885f304ee232464d917500e2182a003c007001606b430a40ed8c6a2f5464740278ba2009c2768d191a9604449ee40278ba20d1c13b812719cd001e0059385004e002c00380ed02ba06266ce87dd1b3d03b6003802700163db416e8d9f035a2d5c2ff83fd0ba203b469c9209024e20a49e2881d0222055c1eb8d0681db100c3bf838125f201c41d180ed1a0d055e85b8f471a0e04340ab4007804e002c0ae8189000e069c2824007801605740c48027000e082c15384330fba3234114869307a6166c255cbd50152092a105c20b086736cc6478199035a2daa105c3fd0ba205bc3ee8c8d045206b45b48bd502aa206c68c917500e248246a5415587a61a4c3d08bd50152206c4108f2d10e2213c7e7400787fa17440c7815d07b20b4497c820b1a9a4824093882906c6207415984330b1e168c0d69275095603545b58007216e055468d420b85a20f6497c85d10fba352c904812710522074489820b070e08541d583ad035a09a45b4420b9a3236d42cd41898312002c16e815d004e186422e85fd045215941c381ad034e2f4c575820b0d260f4c05488211e5a213c39c824d03864f3a2b2c15d0aca069c5e9456582ba15941fb86210c1d15960ae85fd035a08a42b2860f0c4a05740d38aea8c4b0f4c3d0816d17aa206c43882e3034e2e5a307c1a7174515960ae82dd0bfa0f4c34987a10806069c3bf838125f206b42b28b9707462bac105836702da02a4088881b02423cb443882ff08bd17f60d38b828b7b43fc7a341898016009c1fe85d105ba05740c482370b7a4824093882906c620745ea845d035a2d322dec3fd031216f411b85d105ba057422e8d2f09d2158c2f988cb103a06b423845bd8ba20b740ae84030efe0e0497c81ad07460d9c090819506c620a440e8bd5169a15ce2b885fc83130ff416e815d0312323c0d18d4d024e0d8c2de8d8c83130ff42e882dd02ba183c3128189070e08541d58e930ae509a61ea93c50c6a0434050832f262a09a22b9cf3f0ae5189662f812706c6117463a418987fa174416e815d035a062409383630c4a2c945a682f50ae21d848ce8af88c4b17449048829103a0ff40938363216e16f467e418999ce2ccc2de8d2f09d20622307c2dd02ba100c0d1877f07024be403881ad0746315c58780ed86ce044409093c4804f009c3eb87d3001603b42c1d3851b3503b60059385004e1f4c00582dd0ad630b41c587270f3e039436d81ea804f009c3eb87d3001603b49c281a7035a0b5c1ff8b67179e160c6c4857101224c222c1c4e906c606240938d1700e235221b1c4e90b0503b60059385004e1f040174027801606b400593850016069c00586190fa60d8c2b582dd0c42009c5748b81176e02a42748563203a03b430740278c4a13a42b180268c4b2d2c63991d51a59009e1ff85cf004e183a310c56b0bf9186616880398bbe00e230bc3ff0f464e7230ad385256517f63bf85fc82ab0e1c0aa449987024be43bf84988bff069c5df45fd87021e7222ec45d0ae21ca407290e68b3706b45b44597835a2c622b2c5631771155e5ea8ae88a9303c4111453d8cc63962299c217000514b63a1802489e3035c8e2449b8aa62f5462e447196662f5462f420b97062f54575407d96fe2f54573403b80fa38e2005c00b041600ec3f187db0fc2366c9158d9e889f1f8c299403b864200ea005c4ad001509ae30a826a864b0f342cb4001864a0002069c17301a5102e3d4856484130fec10443418aa247fa17dc3c30b350bbe20582ee847f0dc47874209825613c20adc5d502b500ee005820b0fb61f8c17d8d9c8017002c27684e904161f6c3f0803b041248ac1908d8c841332ec6c58d8907e20824229823f18e234ac4b682a906ea25145a4403b8ae2126c10584710016011c227857108ba1f6c2f684ed0aa22f441a0803b24fa34640628b691c3242da280c2a906fd11c62b8836303ba036c01dcea50b46197c01d444f87e20fd41f98b8a863f0fbc227420b8016082c18f84711a9e13bc6af922b0b1111c6005831f041613a42768d571aaa48ac3e98d58863f15c424d820b0aa2011e22e85710eee0c7c2ab803b0a0201cc02380d500410d8e2b8849a86ab18fc394433d82224f12105c3210416002c19e85eb00450d0637d92bf0bfa496c82e433d829a178c27484ed1aaa036c22e85a31d4a137c32f857106c5082e0ee820b00160a941d083411abe13a419e8d5486830a941d084ef09da353c19ec23f0ae20d02005c00b067a1f6c3f087e306aa336c9158cd6867b002c19e8cb50fa61f7465b922b19650cf617d86188017002c23887db0fc214b419e85511b3e) (q (ReplayFast.packedGroup 6 0x1f4c9d985ab05ba00c40e7805d070e085403883ab07da10745c08ae90b7202a4393872904521a14237844987a20f5c9e7832f038604340bf8821109e093220ec2dd00d2112441787671f6e1c9a0e7c5ab0fa60b7420e81cf0e520394874441d883a206c2d18ae916462cc42abc76705e9073e2d587d305ba0e042ab8ae9039e206c3938619123a1e5c36485b90ec20ffc3e24557880201a4417892509c33b1439340cd8aae2e02018c2dd19022f145ae8bd50802206c8ba891d22f215340908d3f07024be420183a306ce1d8424487c480170b7403840018a96002c0d08001000e002c0d384b3049e13740188cf50b561d5c2af85eb019a13a46ac857709a71e7c08ac38903d9033626e8d770bd617cc465881d1e8e043407581ec806335dc1ea855f0b5642dc13b8111103e209427488171236356416a87290e4e1a1435681ab0f621ce42bb87950f3e1dcc1b78e491a4d0006003800b034e12cc12781a109ba1f4c0188cf30abe16ac16a80cd0be613a46ab87270d9211bc0008d250ece04ac8308923102e1fdc29c857708a21e7c08a84a0819b1f4c0188cf30abe232448e88b10eae000469287670256418429c86c908a2036c270400187be05cc206837d05da44348c0832d1d2e3a4c000814b019900c63e9855f216e044440d881f10ce205c10485e701b60b54692840d033e048409b813302c200c431044b387b635a215ec12b027d08f609582b68017152c00385ab001608f415e81ad0a2a35dc094840106c601946ab42bd835a35a211ec00b000e17ac15e81b30b560b4c0d1861909662f4c5b58d4d19b604a41fc80ef06c6346c6c68387047912ce00393b305a6068c30c81430abe16ac2598b8917422ba41ff876702560adc5ca838709a613a45db823d8aee08f2269c5f3215a4294465878d103a07bc2e544b383460b4c034882f124a112483084898d921c9a224c0691052207420085ab02520d8c5988d2d1b6a1944672441da2ea219c0348ba104122e521dcc82f124a418215ed3b30b5635a45ae8dab178a0b440d184011a7e4824414882f103a24943938db50d9234343e283870ec2029e23787968017001c3e980a7057a06b428a83b907da0ff40058cb687731f4c09485ab06c601946ac42bd835a35aa053c0a7057a4c7a053c7d30cae17ac0d9855f0fa64ecc2d582d3034612240a185f3014e2bac5d1812b0e4e1ca436d86ad041e04fc5cb838708de0bc46278b76827f0dcc09f40a789d2068c169855f0b5604a432c8829103a244c0538b4d0e4e1ca43428269070e11bc9394269964a4d8457c87390aee1432053c4e905a60f642d583d51e8e18d408680a1096612c43d88739014e109c1c383ab075a0fb413440a785a60ee46da81a307b233f42bb872701123aa411e909d0f2a1b6c20e8449014e134a105c5f3068e082c1fc8b328913068c1ec88c9119645d440e865915d612242138387075616f232cd209264e20f232bd3b30b5635ac5af8bc7034635041fc812706c64f146c081111a1e19461c384818eae49ca042c3e90b921b7c24091ad0f961cbc04286650c9f2244393464d855a2c2a325c41721bd07e637081f924d238321c8c12b0721191e63387dd18c9116e3b0845a8c8b037416081f7249118de16b92808c6703d419c46318242036c19c45e38256178a315cb170fba2c52314cae71b6a2e4a2c1c3d905a24be22b6cb5d1b6a3432244caeb1b6a2e5a198cc9b216e2c62161c2cd071207ba066c489019901962e180b907ca0b5403242319bae0df433e91cd1c7d037e1c182c303ee15b406f883904624aaa0f7c1cd0bb207bc198420b919620746da820b172d06366a58dd317a104561b79364817f34fc3ee8d3c80cb02fc0c68115011201940c391508113035c04480fe8a370c14282c5670d521a740a5421185ba4e1a0e7c2dd034601c428240b186ee0842003c0b1000e48a40e787db0fc21f8c6cf83211b39073e00392290162073c30c814c857736d4675421186ea33720e7c211016205740e78189a70a06220e7c0b104221f4c3eb858282732b8c6da8b8e826b07741a040b18c5208440588007082217ac06c8fa3034246dc1a0851b082203647d18139026a216411582bb0062047c1f381cf208d18a60d380b0827704ec63487e1191d04ee3ed87d318cd019e09d80668bc70dcc0b1451b8f4a178c0b984f90ad617043a785a7015a146c8d7863f26b5189e2c781ea8c4b031495545ff8bfe31a43f18c8c8bff1f6c3eb8c648b4b13743f08b6a86bb1f5c2d240e183ee486c1b2812101c20d72058c007245217fc05885eb042249f41a04621810203fa30cc2c9263d183e16480dd21c9182e1c182c103ee024411145ff8162437a2fec5fd0fb61f8c5e845fd975a1f5c5d845158a2a1f6c3f08bd289bb2cfc3e98b40883310645a0449981ba4742058c1ad000e02c40ae821109324e1426e8bd28933057424c93850b9f2dac3eb8b6689330b149c285d1080a08540ae84991b66346c27690b704ee206c2ae9175241235343bf919d005d12662e882150fae345c85b881b22ea48248bc84991a9116a646488cb22ea20749048db519c9168e6da8bd518a9126e46488cb22ea2074904849a8b37174413b85f3277a338a238c8c9119645d440e920908e114166da8bd516f102c600382c5080a1eb40ae82110fa61f7428282151a32) (ReplayFast.packedGroup 6 0x206c8ba80979d0a025a020c0bf0b560b442c18215012e4b6402040bf97861f745e240978ba2482405f404188561f742b640158002005493e80070002005408093b30416025c15f84ed00824e146ba4041808213b42d58069105220749c292cd0c462cf215fc5ab057e17cc465881d270a106215fc5ab008204a42008346845718dc18b420b800211fc00a418d82224082080c55f012f4e142184041a70a17f2013cd3d0fae350200ac5eb068206b42888007022a04a42af93b3002a009c02084ed0032025c0c691a7191901062d585f3068e100423840278a2204a42af85eb0682009c03882a7058a01042768019012e323466c83331b65025e3e98069234e322a020c5ab0be60d1c46583fd080220743158bd51895009e094855f0b56009c27484ed0566006402080938c1600ba020c4331a3203bc66c40278b5617cc1a388cb080220742cb839a802b144400381150252157c2f58341276616ac2c18015004e13a415985eb0ca20d02013c5eb06820f6428882d1072d005628881290abe17ac1a085ab041613b400a802700332da43e98b66802b0b441ec840501ba08ac00a809701260afc37486ef016a4c849758041217200641df810105ee183435e40278abe16ac219802707fa3362219c4330fa603bc68b439b96d21f745b54397868e0fb497c821504170d1c200820a822b0e5c1cd40018002195408a41b7888e06da199c3d50d2608a4255411d87b2121a08ac00700020474199843d0abe17340d68031022a398436f87cb073e0fb43b084510a7222e4418883d0e4e0b6c5b6443d835a3bbc16d8c108667001c000811d035a0ccc73381ad022a157c2e68e610f960fb43b0839f08a214e445c883110de20f45c6849517310e7e36f864e807707ac01d4333975233b42e88e671a3e3acc17a411d800217ac7b681b2822b04ac0948b98816717442b2403b8aee1e52018c77924d20df4009c6d30db20d12000c0130342004c0008007035a00c476084b30a2a04a40b7855f027616ac4438143007635dc69387a107a61a4c1fc8dd306c620a44178d591226268430c8739196e08a41cf82e107c237bc08e84810aee02cc1998389239242ba01dc1290abe16ac3e984011a4a0d8c3b38d57107e13dc2bb88d08063000400981ad000e4ecc018803b24fa04ec28a859102de04546bb8d270f420fe46e982e310524da430c8cb6822b1f4c2ab8d248077004c93e80070002004c0d680310abe4ecc2d5813b0a2a04a401d8d770b86306416d8383097217cc1a381151192232c1f683fd22ea22c44898cb7134203840fb87390ec2497411185371012272c21e44b989d21ca407286571ab10456094855f0be60d1c46483fd22ea32dc3128db6807704a42d587d308020d8c6ab8c1705b60e0c048872901ca4e5c1124031a4fa12ca009c001000e00c40d38115259a00ec00380010062069c08a824f0abe16ac0098b41163612e45938767025608241b9886d10f622dc40c85f30a72059c274845101024e9c59a44b98a0a2bb2009c55f0b56188c40d881f102e12e428982db0e4e1ca40098cf51a4e04442f140138d521b24433891d0ac60ffc3e281ab11ea1d8427d80128a27188c40d8c1910ce05b43d185130ac60ffc11488f5078221c460082e317e9158e2b182090c3232422b1c6191939144e62c8209189912e62af85ab0c46207446585f30972141616d83830e4e1ca407286a902961e5c3a181f124a512e627481cf181900ee00380010062069c08a824f1ad62ce46308bd51036247425c86fb257e09a4354869d0b1a347c1fd80db0a261b2436d81ab0f8a1d8401d44b9800e000401881a7167231845ea881d1196208445280a9022a093c25c84e91aa2036c60882db01221c9c39480ff0dc64ed40fa82250706180a25cc5ab0be615742b18d510e9e0c140e7879f0d0a0e3425c8091086e128a08ac24f0b5617ac09d84dd096602a41e8855f0306207446585f309d214142de8d59022a12022dec13b0abe16ac05483d10306207446585f309d214142f587d31aae12041c481e48a0b036c2f380a90b560f440c1881f102e206c433855f0b2204442828d771ab21a4c79687390aee1e7c1b7845f024204ac803840d1a4d14162af85eb0fa60824692840d033e04840b1816106de02040f282db0e52089420ec1f501fd00c6000803121bd09a63a886fb06fa1aa434e80ec839f0c142bb850481db052c3cb4031a70a001c01893b30b560b7407681cf07ae01741c3821500e20eac1348b8317a62bac5c58693015208a47968739089109a62d5865910522074489826917aa2dac4d087290e7203947dd935f0d8909a66478b0f07aa06043938729021a03942378fbb1d7e1b120e7c55f039e2e0c5e98aeb172e1a4c05482771e5a13a439c8bb90aee14345bb41cf8abe16ac09481cf041613a420e85bd10522074489859716d62d3434982688b7b186432c41cf8abe0b742d5838125f2100c1e083a5039e13a420e85bd169a1ca407286578d8a18862bb87528b7b04a42cb881b104245d4427883d07260ff431085bd245a336a2dec0a90d263cb42de824c8c43186464d45bd82220c1c22f441d961e315c07786191895073e094855f0b5617cc1a388cb07fa2074916833081db0b746d58bc719062d7c0b780a901da206c8ba86190a9a333c6a083fd045201c40aa8d0e8063))))) (q (q (q (ReplayFast.packedGroup 6 0x18c40f583ef056e314c2cc8c9683d7329c2cc8c5c839f2d9c68b8d4907de08f20dbc007000200c4020806510161d843f187e11b4e3bec69e831f259a2d6c2d58d0b0c620ada032c64b0001010620b85eb08620d0493e84170bd60d043f187db16d2010420b85ab0fb61f8c2f5834100ca17f42af90b7103e205c06d80d1024204ac803840d1a9501961f993c300834b3468c403180620194042804082b70ddc1e1841a808301940208000820319540d9406582020684080803100021f6c2d5800703d6157c0ad84e900ca186496681b7039e036c10541cf961e2c645a68b2507e2049443e88670aee073c2b3845b1665082e2cb881f103a205c43f820b01a20484095900707da10341bf8c5f055232aa105cc57024a326a0adc007000200c40f5855f0b9a1f6c2d585f31196234c40e87fb00ca186496685ab0b2e2c94198815b161d07ae3ed8b5f0c32333c236854b190616641548685128a1bec0db4101806249f408041b786ee14742828bfe8203001c9d9803100021f6c2d58065020206dc9d68aeb170607ac30c8b8a83d70fc42cc82a90d0a0dfc37d8b96836f16ac414881d036e4b3430c8330836f4b348ba887d105220742cb8b0f164a056e1bb812482032d7c5e38c8317aa206c8ba92091a8209a42828c3680cb11fc018c0650caa00c201dc375024900c6032803b00021f8400381010bda17c414a815b036e2e0401887cb236e3a141cf876117122e84228812502560dec29c41b7800e00043f080650076040414a815b0be217b49d6812910561fdc0b1c7cb0ec214e4228839e82b72f1464091b71d0a333469f83751132052e8bb8124820316ac14a81010b9a157c0ad85f31702232446988670ff600c40928b890dc2140c934876117420fbc0958495069a2e541708b7507123942092c3c507e21502018c37706ea2e540188ba08203320408086e105921c9a080cbc5199a0aa436f87cb0bca3a141cf83351a7e0c9c1ba8127051241f414190aa80cb0004003803b0fb61f846d5806503422f4a032c5eb082e1f843ed85ab07e64eb40ad917509d221f46c6806502760f14080841b054e0aa439386e319b504061b7837724d6346c16d809101ca1ca46e786c480cb1f6c3f080651b1900ee00080070076010632a864a80771f843ed84170b5617ac6d585a50b9a157c325803b02762f5440f881d102e232c2f984e91b1a179c06d804101a2346c24080eb871249aa068c37701a10106090812b033e10346a6403b8fb6105c2d285eb082e1f843ed85ab008213a46c685771da60b54393872901ca336c36d86ad03d600ec1f8814b0ec2353409582b709a6346a020c55f0b9a17ac3f087db0b5617cc13b88cb1a3620743ab8141021a03ac93540018002068400a4001808200540008007024a06dc0b187d709da16ac080880b0ec2082c5808b391df61a3c2e6855f164e17cc09588c91196233445888a3102e14dc2c384f7259a17043a784b7163610dc1b9917d0a45082e27685ab041617342af85f3119620749668622820316ac080824f278e10620b1c1b7024a010400a80010b56001c59e8d6718ca17342af8bd5103e207440b88cb0be6179c06d84e91aaa157c47a83a107c6067c678812102221d3c2bb816306de1e7a0dbc47f024b010400a80010b56001c2f5834100fa10544058efb0b9a157c3b0829f024a191c5ea881b103a22c446585f309d213b46aa8d23034a04ac29c8451036d0a7e59e87dd167d049602080010bd6001c03e855f0b9a16ac09284ed0fba17cc59f88cb04ee2074679875705860d62092c015008200040038b3d0bd60d0477d8d2300fa157c6b9812b027e33c42e684150b561d5c09285f309d23554047c0db034a15dc19c84470946023c2904125919620747a3810d011303ac1ac4041834e0056020927d0082005400085ab000e06b403e80cd0abe04a404484ed0fba0d1c1fe91b7196902260008015008206b4066800700fa04a42af85ab1ae602243618c650d263a140a18d23215e0fe41b185771aa902260008015008206b4066800700fa04a42af85cd0bd616ac1f28e851a460fe41b18d55236e17ec05c8359059a024404491c504460dbc1dd810d1c01010600a85eb008204940d9420b98c2066426241258bca0a7a066cbad0fba2eba020c001002a010486f407d887635a2020c20b0d86001c020855f0b9a16ac092807d103a232c2f984e909da2ed45bf8bcf1d0a1a4c0a18b9f025615dc857407d80fa1f74066412580821734204833309da0bdc10a82c505ae033c15f8829103a2bd45ea8bde819f49a4067853d02490bde27684e90b9a10242d585e51d0a06949ef82bf062e1d84414838b103a0bdc17a862119f50cce094855f0b9a10242d585f3068e232c1fe881d06661f741cb8bd50b4631241628214872f46dc31543338abe16ac2e685f31d0a126a105c0070082157c2e685ab0b060ccc1058397103a232c2f984ed15ce2f3c5c982bd173d0e5e31487dd172a42dc574420ba686157c2e685ab02520c5c105433388120b4410a43178b9a13b415f882b10d620a440e85ab05ee17949ef87610a322fea17bc5531b6a338a15fd209107a0ff41de420b868e17cc1fe83f904161f7459885a9085a32a2105cca70aa610b42cd4041881202fc020820b0b560afc3ee8b5d190202a49dc42bf9b4e2d6c4a38c7e8417) (q (ReplayFast.packedGroup 6 0x46ea12ac5d725a5090e2ef80678a76177c748926504d61194033419f90c220740c0817d061a0c442c082430476153a036c5e10b8a1e94252930d24ca14ec18d8465013a22a412f825b09fe273403640d19c06215c93040a98bca0374878408990a63382033c09d266100ee2ef80bb02e20caa016c4ad011232141e2927d16c22f54054881b10422074433884f10fe095401d8daf0f460fd40338d4306ea251409282a71872334406c8411011e34443a892bf0df60e242c5802d0576067c360812123ae3932047c16d078a044413c40678112321493e8b61095a095401d8daf07ea1e940338d1107c6023a033cbd5103a21fc40f88170b660ddc1bf8125054e30e466883830c16019c06c8d831b424aac2b0812101a100ee5ea881d10fe2084427881b10ce02a41e28efb0076202c6a1831f1b421d841ba812b069a12546888c390ea20e2415d4255990a2d845ea881d10fe206c8ba8bc907e620f46d0803b1b5e095477591791a86048412bc77f04ae30e201dc4532452350c01d8cd08113022493e8b090b66093c58481df1df607744058c5b18fa1d841f7812b056e4b34628424f8fb23222044c24f011249f43ec92ed16ca0b1c6a3424990fa16141804089849210340b9927d049e12b43d282f707c60bb46eb837d01110bde157868f078a1f645b28d150b6612ac1c9837e849349f412782af05ee0f8c176875106fa0cb40e1824925bd0bde73682af0fb22d942668d14849f3a1493e82c303ba202c3b092cd055e1a3c1e282e90b6612ac1c9824f06fe29f2174cb1f16b20db459642c786ea093a161c4170045052e6428cd1029605bc2a9935d052d012e1f485c922ce012a15fc2ad0552321215dc2e107320f8c189860485371b24055429799a2321468880b71a850a2621c911884f316cc05493b9103e218c3fc837105c60c34937894484ab0fd43d187d9190a2d846688229055216640ab86850df634420dec413037a162c90587b90dce0952134c2971a2908f61e38371083621f48ba823d0979094e1568bec845b08b48a8424f855e2512122c1d504bd08f609081950b0a08fa118d2a707ce17ec18e829b075608c48fd852d0c0908c62c686a509261ecc12a87368417318c0548b3a82ab08a40aa41eb8772374a0e7c6ad0e5106de0d58726831b0b8c27a418981ca1b120b3c2db0e51058e0548f7b17a902de1f8837105c602dc09241578b6602a41228944829f089c40d413f858220e2059c085008200040d681ce810b010401880850062195400080f9029e001c05985cd02ae059c41587f7027e157c0b18030808300c40008007008206240c9855f036e16bc74281cf03d61f8c69a812b031a4b3468141eb8b5e157c68e812b031a4b3467541cf889e35843ee8d5e836f2cdc3f18b528327356c3f18d8e8313062432a8030831b36d440f8817029a034468e41898082437a0b3d3ad05d1055e5de87e1174d02ce6c887e11ab501069c2804080a30b5c0284041834e00c420480010082085416e82d718561f746164041800e000401880b30abe4acc0ab812b02ce2d543ee804082cf05347b68600829b0dcc0a64157800e000401880b32566053c69b8cdd16522e6c3ee80ef1a6a328416e850a829f3a14018414d831a36d2059c4091b222d3c5dd87dd0ba2363c16e8215016633fc934814f02221b8409093c507fa330209fc12b02522e6a059cd911a622d3c5dd80b319fd04e630486d904f103e67b6803080833db45a94031800200c40208d9d01f21f8c6b140f9800201040188188808300c400080410fb60532047c75104621bea044c6fb0eba19f41968253239901069c2800100620102032c10d01f101063eb85f4806300c493e80010082367c3f08d63035a00c2020c03124fa1f6c0188001035a1622018c0310002001c3ed87e11b262d5c6cf8041259a341a020c55f06ee42dc088881f103a064c40b887f177e03440958d390a9631ec0928cc901be30ba018c001008200c40008065034e4b342c4406580ca00c400081a70b12358c67580891036219c1048d1d11ea0f9c2828c0e81130aec59b40658062000400381a71ab500c60008041000200c45d38bbf270a1f4c5de403180ca4b340328031000e4ecc000858907ae017400580891b3e1964414881d16ae0b740ab408980d21f4c4178d37124a41843648c2d05b21c9a032c031000201945d38bbf02722e3c3e9881b177a219c108820917350196018800100ca02249c28b368113000401880650abe001c9d980891ac6341c108811127ba34e2044c40127864e1467540658b1201945ab87d316a90196094855f00ca367c68390b7022203bc09f881b08be332469c917506de0b1c6db9201185e03141d2883880cb10043e993c31a0901062d78615166d00c600380011b26356c3e993851b21000603281a100ca49f40008031000e010403287e10fc602242af8bcf275a45d443e91b71d0a335c2208375032604940868c8b07ca02e47004089a4fa369a032c007000200c402087e30fc201940db8167259a3bec2af85cd082a1f8c3f085ab0bd62d9c3ab80890be613a40478d8881131d5c20b88cb103a05045ea810d0112322a0b3c55f0b9a202c3b085ab1df6073c0f58b210aa60ddc09588ad10da21ec45b88190be614e40b384e908a202049d38b4883d716ac77d880b0ec211fc1828685236e) (ReplayFast.packedGroup 6 0x3410882df004638ac0ab8e8503b2024401181d9006e202410384a30ae238ec0a1907f200a427c8548525216100de1108327094215c471d814320e2428c85490b11f961c54191400d84220b7c1c1821906de008c7158157054e00340ec8099054a0fb401b856b03a500de0ec81ff008e32146ca8945006d011e3ef93d2806f052c5e4400d87060864109820d08d2011c0068e3b02861dbc83f90b1200a41c47e590a9006a196c3178715006d074e7f8915f0922457204cce3b028642a4858848f1f950036106821304320e0c0e9800d08d2089c71d8143215241fc858900520e23f2c31787150ca600de01b8098844f08643d387770bc215c41af87950942190c33080250cfe47b20e9c1311c76050c854907f2162401483890b503a63f2a108c1571bcd07665d9816f03b107fe6ae8d6d09d6354a0abc15700460714742838c83b336146378cf91a5232e46a987a1016d071616682db0d85055e0ab82d502c7008c166835882af0a9c01186c3062a0b6c38e82c9232249a40988edf03fe050c71d9079212a40048328c3b17ba304c5b88bed180a08ec141828482a302d40ec410b8cbe009206ccc1304a630e2064c37506ee3382011c47f0045031e20781e10159008e9668022809b0b24371804c8157171435785590e863aac1d092d1083e066c7b18024811308a41e584ab02c61fd434881c50192031c0a8402d87a212aa011d385021600b493e802318c6314462d8b0907de0c8421093a118fa322463b8767025602aa011d27d021600b40118cef19c22c7c1ba83ef064210849d088f5060a342468a8d01074a1a145ea89450b32206c1538c9522ea2474044906105362e42011d27d00462cec0858d21005a0c8421093a11aca35c46ae876702560fec055c5b3056d008e011927d021600b41bb832108424e8447a83050e9e4bb41d183a1074a1aa40ab82e3015605b40888269054e0aa410880d9053a11840f487cd0ec23f04434881d2682089a108c16d25da33543d1821081572d645b28767236a0ba436482a7055202ac5894157a5da2cb469d8d471a66174c3d18bd5128a055c40d82a701b202ac48e84610d923c1c3e64227879621848e387e68423055c04780b71985055e6528d3304520aa40ab419f9dd647f4217410b805a084408541478592171435792d108ce1562085c02d0c32042c0cf8c128217067c5ee927d033e089c11c802d028e095c9d0810b049d095e68a8b1f07ea25149d08d00849f056c0928278821721fc40e810a84730aa45f6422786ee2fe20cfc505005902b606d9006805b4b34056802d00aa35b209fcbf905c6301209bc401025e1d9c9259060815b00b411c80ad034e318a056d2cd0472069c11c802d0f4a02b409b8d5d0b8a0bdc0168239015a04dc6ae85c504fd04de67783cb026e34841b982e3236e35c43d183fb03422cec0b68bd51036089c1608c12826f0364609813f074a23d2056c02d19de0f2c11c8cb1055608a41278d5d0b8a068459d816d026e34841b982e307ee067c4328921064a1ce412b8d710f461b2c29888711aca206c144857b0f8a15ac27c8761015a4e3212bc5c510164b442ac86a3033504de01682391962093c6ae81338b8a3bec18040d3882a036c80380d3026e04cc04e424f8332068459d4243858a0ad211cd3850045077e1628070821730a45ea8af2807700ec0a940b18bca0caa025c3731a4100b601680b11b2a3214121804b02162f242e2826b1a860dd40d08b61082203642e287a504d20a9c96888f5060a0e8c1d286a308c24934149825a821702c40258d43049e00b46ca85c5190a36bc2eb816f07ea1e8c1e2837524124afc41491751a22218443e82e302b61f9c11c830f025a1ce49c5404b8162090c0168d950b8a09fc0588bc903be02c40168d950b8a4afc058824f1b5e0fd41218c85078a3444025837704ae106c153810b1871095e058824f1b5e090c43e917522f201a409082571b4109a61f783c50836067c43f4243816200b46ca85c5057e093c6d787a304862f240d08b6102da09a414b42bf816200b46ca85c504862f2418080b104863bec5e442438162334415f802d1b2a093c6d78cd107e217143d284a5058e21f48ba87f500d203141218da0858f056c135d2bf1a21093e058802d04063652058c0b104d6093a161c0c5027d09ae058802d062631da058c02d05860b1c058826b25ae17143d282f7882212a412d426b858602c416382af24fa00b4879826a833f05b40cf426b9d9e2d44699816d07de0bda058c2c7058649f4767802d06224b5c2e280b104d346bc0bec0db0bce09aa058ce09055e09a443f881d0162171496f817d05fb028406d831682fb05f408882fc862f179c998826ba61a09ac93240b196a205b4058431186220c4e2e282c705861e9418980db00d90c4e20a825a86230b1c70482af24fa3b3c0168b5102da0bde96680b0858f0b0c01682c70b8a0bdc13fc0d910b2179c46a84a509c604dc0999265013a490c07191bb088a09fa17bc2c3005a0b1c2e282f70603103406d85e7200e129427181370266499404e826b26610bde77d82c2858f3bec96b419f82220b8c0cf40b196a234040588d330222056c171819f10fd0aee22684c684f30fd466a4067894a019a12dc5e704b509a697682af08361f64134425b82e6129406d90070b4e12fc8c140d381a6))) (q (ReplayFast.packedGroup 6 0x85213ac1ad002909ce00a823102ae09cc1eb8da70fa636a41c38409084a0b5c619427387ae1f743eb8dab070e102421282d7186909a602584e28033173c3ee801884b3177c81c86850056052c39342579e7e1c9c0d586ab0e5108c600384f91e7e15ac2c78517004a1eac031414982ce127c04140ab87ae09a200ac149000203ac05581490462005412b87e11b21095e1b087db1b25005600a8d5a8463001c0a4c0ab0462052412b87e10fb6089c6d54257829235a41ed82278dbe1f2c2fd876f044d08c605584a50bbe3cfc27c856b0b7e163c28b8083004a06ac473422781061c7a111c3ad074231aa0bbc5ad0b5e2ba2055c06b02ee02ac6b387e102ae369a0ebc0cd0fc22f3a0bbc7e3015610c403e8ec102922ce40c9819904623182055c007044e1e9c260406d8b5a108a033c5df0f4a1714036806680d701ac055817719321f743e9825882ef05dc03580ab0eb2325c3eb8203193505de055841700d603ac00a8c9281f31d6407c40ab80d632443f187db0fc2325c64d8c9901560212035c1d7070e0f5c075822304ae174403587d31eda05dc667812905ba06b410a8b1907560fb4135d0ff278905de11182571eda1f4c07c85d105ba002c0d6821519562c641f68127278a04340bb406b83ae03ac111825701f2055c7b68cdb00d6333416e800b195201de24481ea80d7336c1eb806b22f220a440e82dd035a085458b83ad0b5e31ac62483d100ee05da035c121024e01ac65442578446055c7b685b88447055c22e8409042a088c3ee82d717dd088e0ab845d0812085416b8bf083af03ac0eb85eb0366056404241d78446055c0eb422384ae088a134c38505b23dd212dcafb055e2c5212ccc971eda326a12bccb3029246fa111c001195903ae0d3825702c603ac1118cf104b2080c3ee8cf28447088c12b4259800233aa111c1a10446010212bc1a702c603ac30881a702c603ac01893a10b21094e59187dd1641094668c87d31a2d093e3ac8030847b08742b4939a84772ffc3e98bfc84732c943e98b22846b31543e98c5682c7058c0d0804101a71e9c0b980cb01a5089e2a885c5044d058e0b181a70aa200c40ffc1730bce052c0ff422f880e109a0ffc0db1f0d07663f187ea81d703ac0ff87e103b2000468241ff83fe08bc0ff80eb0fc61f8468b82238bd2036c815421180ae346a0ffc03101d61f8c3ed87e11a32346c357816717fd03ae10880eb044608d40ff81d78fc6075a11ac6550445089e95f85508447052410cc7db0fc2336a0a5c6db094a102c0d5808308963e2a075c0eb02960f8c78d81d8829708440a58655017a105420b85eb087e202c713865f0a0e016c1ac414b8caa052c108c1a10081052e2f487a707e2105c0b985eb0fc61f8409a8099101635246d382110ec217342af814b09ee23fa109c2a90c99084615482ad1915034e20a87a70b7e034c12d40eb82c603aa106c2d5260103ae20b8551016617ac06d85e71f0e499423780eb0f3e07b416d801f0f2e0c9c9518222840f0e2416d820583aa3eca0ffc3e31e35076602090310061075e3f08cd683a71dcc92741c58fb61f8468d41bf8fc2345a0bbc75720a1058e0a4803082af1d4495f896d0b8a01020a5c375025614dc45c87fb10de20ea083c16f024e0e540c8827504e645ea064c0bd0d66132425740b19c9a465204ccefb0681022617183f726d2133a01dc5d70f460ff411483cb17aa206c8ba891d10e245e43fa82e105ce0b9409083670ec21f1436786cd04f60222019c5b506fd007e1c1816703161e5a009c779002649a2006c099007600341668c12801b00cc0068023068204d477d80f5101618cc08385e9082a1e9c21f81a1003e0fac411851f0d01026e7b8840b0a0d012e25285bf23ce49448dd400d8066008c04d800d017a0d043d3804b036502a61e787a1122610d204dc0330076008c6318341175633bc00680f5013602a4658409b804635bc3d3816f0f420ff47428d2105c64da44148dd302ee3592025c1710236171c058403b8066008c6f1802300660d0415380c900960b04011803306820034153814b1796334c04d83f30f4e008c0a28da3054a08f41d08b630b8e00ea0a5c02300660d04742804b059a00cc3ef82c1179205bc3d08296819318cc4058efb02421d8406485291a8903263ef85291a85026e7428d44809700cc025401d87e6007201bc2db03d900ce16d8c1300660b6c011926a80670b6c5fc86551d0a0b6c609802318762dc40b782c917da1e8416a8bdd016e3012006c033001a008c02a834080670b6c16e800d004607b2006c00d01fa052c0ab82d700460b340e282c1019203ec3198033040a202a019c0231c5608844048033006e1e0c3bc809b22a206fc0eb81e080673f7c8a09017227e444489c862d096200ca0abc00d034e052c02540c9801a032416882cd1df60e32064c157001a18cc0d381630582202c011841502e61e9c083835b03ba007c8fd80c882c700340a58633082a05cc3d38023087e0b7c14681a1071a0fac9834157801a052c319841502e61e9c01181c50d86096412882d1077e0d4c1c6414b8caa0032064c235077e06841f5400d801a026616e8054801b03ec10881630019012e0118358808f3fbc7f684791fcd00368db800c806f03240258cee801b03f401b800d0422055c74280231c5602643bb8232806f) (q (ReplayFast.packedGroup 6 0x6ca035d1b7009501460df8cf0809702649c2804b00d6013402880eb84a21f743eb8d1a80a3013401b804b003216bc22e809901de069c288404b9d0a01ac026803700a2012c67187dd0082080c672404b806e09fc02880eb00d60264026803704a616bc02081330a9a20a440e814926860b5c99783c103060284025414997fa1f745fd4133972a1f745c94051813210240268037029204cc65387dd195201445f24133a70a04cc3ee8219162d052601b827f0a4e05240a18099009a00dc2e681d926860b5c997828f02ee2e7c1448552851f0a3c3ee821915d22c3409482ab06e63a02147c21905c60fdc1e08b6715ce0dcc09587a1020e3a020ecc28f03b21f7457b82198b5e08620eccaf50b5e0762147c28f02ef1f74598817717410a3e2e68b9f15ea0a266a4827b87fa04a419e41d981de2dca0a4c1a7013104ce66b8b150abe0af204cc04d006e173404c806b02661f8c3eb81d90b5e09ec0188cb719ea17142d0855f04ee03bc2ff870f0e362ec411482fd029109ee01b827f0131076613f8b40826701ac04c804d006e04cc3ed827b0b5e09fc0188cd903b216841f885010bfd0a0e154801c84ff080c02042198abe086213dc06b162a2da459083f1078601041bb85a102ea056c00e887d15ce219c77d880b0aa61d849ea413380d60264026803719e22cf4659855f008216bc0778219175a04cc691427387464eda068c3fd01a1026602680370bd608ec2d7806b0abe09cc13d87e319ae345c10c80ef0132352213dc2730abe16bc2f58cb50422086407780991a4909ce2af85af0bd61f743f08cb319e208640778d230133026406640858bd60d0413987e3010909ce22c8d4884770a7c3f187e116cd05de2d780ee809b01340bb805d00d505de01b804d02ee1d640204177806e05dc064804082ef186402682dd006e05dc1c080410476007c0b3872724a61d140f8423b84e609ec01b85cb038a16bc11d93c301de4e7a0f7c18b0e5105de139827b009a00dc13f855f02ee13440e2823b043203bc5f241778abe05dc0f78add04322e5c3e98b9484ff0b741c581670e4e08f433181e684e7069c026422384e6302a0f3cfb3047a4d7c0f3800f2389071657c87d315ed013602693a10445013613d8157009a06060e28590809b09ec01b80410bd60134221809103d9013613d8037022e01042d7852703fe013428a818127850136371804d01ba44ea121cdd3025e05bc1e1814506e20b8c121427b844e088e01b8040843304ac0a6416397fe1f5c5fd4037a4fa17ac01b80b3017606b41a0809b044502163ee8d24806f09a40b1806b010a06b4064813b006e040c936821906ee0aa400e81a10a2900de134816300d602140d68591019204ec2af85c7017617342f581a10a2a05bc0c08129107a20a42c988a90d0a09d40c5827b1aee32d43d1936905c249340d580370e4d09ee489818102de1e843e985ad196e4d849b4830305fe0eea13ac2751aee32d430b8d2484eb1e843e98cb7273a349a134c2270109096e3ba8f6282c746dc0b1421199e61f746784163835a49f430c855082071f843ed821103b1032635982cf0191035604381028137179405e85bf1ee2058c45486a701aa066c98686eb04be026c1da924c84ab0a3c65b83f71a4d058e2df816283030fcc0c0424b8ba2095209cc613027101ae17c806a802b0be400a4001895a0002116c0af0459090e1fb8394848315ac2fc41c98c720722111c5e5042712942df816301aa09a20ebc2d70449060620083fd196d05fe1718fbd1ba505d6109825a82c705d427e81d682b3198c792415782ae056404241618dc6183a0acc15902c1055e0ab82f900d6058c8db855082c706b40b0c2f900d6058c12190de82971de4177414987a2092c9dc41178b4a1f6c26e40f988ee455a022c045053101e603c821e813b09fc17b407f8c1a18243c5406b81f20f5c1c38157016601ac17680710c6e0b443ab832d1f7626749e5406b81f2055c059838707ae005403580eb0482060411182dd035a08541d583ed00fe045c04e846f0e4d02761eb809c822f20f4417892510561fdc40b8829103a04a42af85cd02921c9c3a38ecd0d920cbc3cb810d0ec2058441f85390f8a16fc240850f0afa46ec1a380a108ee05fc5a6409d9f761ca203fc18105ba08541d783ab02ae02cc0d682230482149c0a1838707ae17340f781770256172c0b381490e4e1a143a38ecd0d920cbc3cb87610b7e045c0a5850f01aa13548dd80a1013a03dc03f81e904ea1f4c1a78b8115d20e64224427597062bac114844884e71f4c60441ef97461f4c5d041818482055c2e6851107fa04a441e8829103a06b400c8757030200ba06bc2731a9103562df84a501ae035404e82bb004106062d7838707ae0b5c0f7821507560cbc08693c503020f449e88c8a84e71f4c6a542419eda102410a8157016603ec168804b809646c2111c3d7084e0eb463541d78f4e179427240f981d603e486f8159016503360eb87e3019903e60758240802b005413980f905a60854111808484632f143e98bc681f309cc118801507ae01ac07580f905ba09d4036827b0ba20ff40058283050a0a243e98d41070e0854093828d875609aa144c3d7190234fc1e8854d070e085441483ab103a43fc0c0428588522d72141c2dd04f109ee07c82dd178a1f4c5e382798812) (ReplayFast.packedGroup 6 0x473642d980024592163c00126d90b0e0008e2a857f000497642bd80023b7a15dc0011c21071e00081c6856b000462342b38002334a151c0011b590a860008d96853f00045b1429d80021f9214dc00116590a660008ce0852f0004694428f80023482145c0011a890a260008d46850b00046bd427f80022f0213bc00116b109d60008d6484d300046d042598002368a12ac0011b49094e0008bb284a30004572424f80022e72120c001172108ee0008baa847300045e44235800235ba118c0011ab908ae0008d52844f00046b642238002342210cc00119dd084e0008d10842300046894203800234520fbc001190d07660008c62838b000464241bf800230c20ddc00117f1065e0008bec832700045ee418b800230120c1c001187506060008b0882ff000459d417780022d920b1c001168d05660008b5082af000458f4153800230f20a4c00115e5051e0008c288277000461c41338002307a08bc001162504560008cd08207000465840f580023652077c00116c103b60008d4281d700045e540e18002361206ec0011ae1035e0008bcc819b00046d740c980023662060c0011b6102fe0008cd481670004644409d8002360a04dc0011b0d02660008cf8812f000465c4093800231ba042c001035e344203ecd8927ae355203dc00109e635ba036c7a90f560092035c41309ad019e1d08ff680c70004609405180024852026c0011a2600c40c68d448097181c313402f800200ba020c0011f8d00de0008b7080630004982402fa6322f32013c7a70bca030200fc5e50136089c1094019870603b2003c371000d00560b7817e800f0f0c87640018002005400f8027005e0b5c1c5800702ae006407583dd0b4217143df8041003e00040178007004e055c00a801901d60a8c2d08030803300040178157003e001c1c582d700320f742d085c50f7e00dc020c225101207d48dd4037803e0004017800700320a8c2d0815700630f743df82d7071608f4334866305410066000802f035a069c1c582d7004e007c00a85110032174485b881b22ea1534018877f080618dc07083a308ba0d9c1fe8ed4805f009c00a802f02ae058a017c001005e0f7402092f9034e06b40138015006e16742d781112232206c8ba854d180e1f5c6054041800200bc00f8007004e0b1407a8066806f2bd43eb8af8805f009c00a802e80630d7406b4027803e000416e800702ae0324013838b02ce039411e87270d56198c12040278002007c00380270002007c00381ad0eb200540ab80310472032411a83d10b5e0b740d38037105220740c180a104b100de01b87d319ca15345ca403799ce15345cb40318002007c00380270002007c00381ad002a1d640e290b7103645d40d385cb0a9a088a013c4030efe0e0416e92f907460d941b38619094a39641458158803f00540008037003e04541ee8157008200c40d685c509761edc85b8739103e218c192822b004d010668587d71a1d007e00a8001049e000416e8015006e00c40d6828500da055c0648051216e0f34026881b104a45d448d8041276608c4904804b0702007c0b3823d065207dc666401f806e005400f40519a1e1f4c686404d802a00dc0008031035a0a1416e90b7103645d448e8041276608c490483fd032a0484025840307024be41d1872706ce1b243b0818b0f8a059c61b404b9a821f4c69f4041834e000200fcc370fa630d200ac01f040609a4000815d006e055c02080370002057413481ad002a42dc40d9175034e025c05f40419a161f74686401f800206b40204015894e2d72000c001002a1e9400f80630061007e00080150406001a000c037003e10c400a80010406064a00ac01f006e17ac1a0804b2452013400a80510fc60842026c01f0bd600dc0258135019a17441a082a50742114c04287770bc202cc9048829103a12f42b5807b216e47040a9823a809701f43f187e11b4d007e00f804b028e01aa025c01f009600dc026800700af037422a401f8096024c003809d0fb61f8400f8cdb0d5e059c5f9401f809600dc00a8093000e007c9d08180803f007c04e8037002a024c00380c900964e841f8813b0132045a00fc09d07e2012c01b80150126001c06487db0fc217ac0b880570206171c09d82a902b621f48ba81a10a2a17442a681971a9a03142ef81bb003e49aa04ec0ef012602742f58179036503be04e8037002a024c00380c902e202ec2e380ef05b60e0c00f81670e4e08f40f887a9094a177c8f691ba81df012c049800700ae17ac0f6409d8126012c04e83210c3d027601b80150126012c04e83210301027604e804b04aa00dc00a8093000e03249d084e70276045c17d82e3045205b485b881b10e21e8c3d08d76813b012c12a8037002a024c00380c900ae0604273813b034214540b7854d04ea20a204cc5af0a01024e01b806b00964e84026406b809600c2026c3db0739012e210922b006e000402587e10099012e000804a809b089c6c8404b844e356a01bc06b0096013404c82c5080a0854077809d0fae1f74025809900d6013401b85cd270a00642af821904ee35342778093056502760258099080a0b1410a806b009a0274077d38501d5027601b804d009602640d382c500d64e1400c8511216e086440d80d722ea4be40178db7074a0b0a04cc03700d601342a887a5009617ac2e08031013a)))) (q (q (ReplayFast.packedGroup 6 0xecc1d1812b01ce02f207ac0f901da10fc3e4838f047102f604e83b3004604ec31d91e1017a461a073c09d05461d5413180e701721e7c08680ef0aba117a069c0d301b3008c18040d38046089c0ee826906821e9c08a80d910fa45d49d6823902e6105421f880b1c4e197c18c81a101de034c07a40d9822a03e407682a3044e0f241ba83ef0836049406c810f038907760a087770eae43da0edc085071204ea0c2d1b7022903d60e280f5058616620a8c3270bca12942fd84f109bd053e489884d07a61ec46f9824681f3008c07c8efb034e0d0207cc14f004603e402a834081f308e40a782a3010a114c13485d501f2038c0d6811504f603ba0a7c023060a053c1eb80e30c6e033a0a7c2a3019a069c0d6823901de053c032c829103a01947a3414f80d245e42cf8268827f069c11c40f980460c12018c03104e9011e02381e301f209247f440e98e0a42ca071c1b1015f18640ef8054815b1f440a9408f83ee07143e880b281170084075405f806203aa02bc7d5169901261ba8377053100e601c810307fe037201cc3f507e202fa018c0490046008406d81a7001a216402f808b00720a8c145821100620c2417183c302fa068414f816d0222015c150813f0b66023c40d881f029e0dfc0fb886710e2218c15980c704e20c9427f877106921ce439b8121075602b202bc057041a0acc05b81f68117069c02f80db10b2008418f8309057d00e6024800d0046036c0d3805f026a068442c83090faa186405f8039030901260ee8023034e04d406d8049013a2164769808b00df0e2473b86dd00de0ae2045c0db00923b4c42c81fd1e7e022c231877b01d1022e116809d07be036c107817b03b609940a883ad096901260f281a700be008c02481351d4202ba024c1a7004604d40f280db10b2069c02f802300920584057404983ca036c0d3805f00460b6c02480ff011602bc20880e30969012616d81e5034e017c0d080db004602bc208922d0dc6499c1d983a507120122057c0af017d07960d081a700be036c42c82bf030a1f540e0c02100460a8c14f828b047e0dd4154894503fe0a820c2c2bf004205dc14480b3019a0dd4154894503fe03220bec7a30f42030208fc04103b103f63ea80e081ef05fc0bb87d5053d02be3ea82b280bf02bc01180db0042089c02f88590c32037407b82db03c903de79f8727035607b4394838926bd031e0e781b6815f06840bf816d00be008c010822701b6216430c810301ba0a3c1fd807b001a08640ff858f0ad608c40aa81c103b1017e0108655044d008618881a7048a040c01081d900461bd41a081a102fe0664069823080430814188817d048a069c37a80fd015e3bec01180210c82478421f4021887e027403188f3004617bc20a821f23c2036c11680ad1bee0244045863f0c7a008408f8109020a447402f40af81fa091405780b5018e23cc13081a7013a03dc10f806281fb03f40d3817d046216c412281030626028405780b9016a18740bf827507aa031c147821b07ee0864171812b02220dcc0c2881b10ce156c1a6421b834e0c4c122809d11e6018c0e680f70712086a189c1a7062e03f40d38219079e027413381c302fa08c42d88efb051e0dcc17181a1240a05fa0bec31302f90c5e02d8062862710547b886b9034905f612286f502fa3dc2188c7df01f90c068db8340829f05b41b982e3029e36d207ec0fd048b46dc102c1a700461bd41a040fd834e008c11a82fb01fa1bd418080c1082a0c1409a880b0bf6069414582590ec20db410882f70712081207ec1a700460c04060809d0dea10fc07e86f105bd03f6006838900460c04060843f0c66202c97384151c4e03f412282208603069c01187d904690bc631e879485ab17dc2ca88bc813b13cc04e42d19aa22cd42ea812927890b361ef82f10e8e0cb2124c1e308ea3fca0f1c04701f2122c2398fea81f3123c24680f8813b0b4416682d505ed011e0238fed092211ec8aa406184920272021c30103c6018402143059d0a0d02180c1e30602120c2358fea86033f9423b914885770aec08183fd047503d607a83010362357a046c56f01190c06180857501e90c061828d9d01ea176c1ab8300860b0edc07a43018faa366a151c02305450b160838006856b0b140ec82ad05690bf601182fb0c8a060a17dc235055a0aca162c2ab055e040a124c1a9004603843ef81a7045508fe01181f68303060403581a915bd05d62eb84011e6e0652035c06b058a2c02035c2fb161601ac3ec8b0e80d70bec58581810bba40340358aff160e48a457d8175000e2bf42bf87df1619001e0938007049208fa17dc2fd058a2c040c085b70a562c1c09493ad1056436c4358b0f05f615fc2b3851b15fa1d844568afe85fb15d40c0406b961606042ee900d15fe0fe42ea93ad22ea21f43ef8b0d0afe2bf417a815b0ec201ac0ba42fb8faa2c32162c1b10301065e16282d7032d0bde011835885df09a43ef8258827f3d1c09f42e989b21c9a109c3a31e4105060118340827f05041504085842602140d48b92810b084c2ba8213010a136c6854085842616dc0428b21027e33c41f9883d105220741778d1905d2314c5ea8af11a050bbe86d821285d311fc3ea8d16827f06c41094001800204fa06cc00101b10036000800c80470004011420b8002082a173c0011c750156000805485cb) (q (ReplayFast.packedGroup 6 0xb5c0568182807f1bd402a807100460e1c10a83ad035a023c060815302ee07348c38065007e3d3a047c38700e2008c3e881830eae0192038c6f50046024c04780ed07ae0e1c10a807107560ebc1d883ed080a06b404b87d105160acc14f81990d960a840f580cb04b1025e01180c1017e05dc34682ab045206642da814f019220a441e80cb04a9024e010802301d61f4406b406d8d56020c036937c809b05340268935056d02360d480210c32021203ec0630faa054a023c4a1008e00a2021c49d008600a2030c2e307e60ddc1e182c48053018403e822b0052115c6ac402980c201f4014806b1aad00a6030807d012e2e94200822b0052136c6a840298a4e024c01485b500fa018411582d1278604340468ce8812f01f403081a90455019616581cd279d01860d880930052027c04c802301c248cc40d917500c2019407c815d050a069c077406580c2027c04c80930052008c0709233103645d405781a708a6025c1298b7d0509018604f8099012600a401180e12466206c8ba85b500c20b7404d806501f2100c1c081a7015e4be41298b8507464f0c8bc916f0509019601180e10136027c04c8093005248cc40d91751dd6019204fc0610dea024c01483d700160b740d380f90082094c09383f9013e026c2eb8387051a085204fcf6d00c101960d3825280c3008c070808500c21f4404d406180c2094c03280f907f2024c014802301c216d420482a5050a4f0c04c821505ae04ca032c0930052008c07085b500c2094c04280af012e0ff43e8809b08a60a149e1883d00ca0262049c1af00fa06b4115407d80fa024c05e84db013d02f622b809280fb1f64035809309b601f41fa8093017a175c3ea8d7f00d220bc611892505b61c9c364857503d61f1407c876123a502f604981a90faa2eda03ec7c1082e01ac03e40938046038407e809b0fbe0214049922b0509024e07e809b012646dc04b40938046038407e809b0fbe021408a80f906ea02f4129880b033a1d840968099001a0e444358881039e0494049412d81fa026c01180e10fbe02140ce841504b609bc08a8207026502f601180e1079203f404d87df010a045407c83750f42105c0c7801d04860aa404c8133017a024a08ac1390ef249a4369813307060d1207ec02301f9027e04f8029035e026a04fc09f00d6363204fc09b013e06c46ac409f9b02026c15885b501360fcc2ea812927864f1467e810d011b16dc2ba82d480d7027c0114057a052423484881c7211d00a608a8ae100ae2d2c0b1812d169a17740148b35011a04d45a4910900d6483c1548b10826b015c5a5816300522cd415782ad160606f4588412d825a2cd409a80f902761f645a4413b80ae2d2c0b1857f22121414577413580ae2d2c0b1857f163a04b459a8377022a2b842dd818d0a562d12046c163011a06c459a408d822a2b8402b8b4b02c615fc58e83c306ee00740468b4480af015c59a812d8362058a02bc05708ae058a08ac1a902c503e6279829681eb008404240ef9ba6094a076c6f500a9039e37a81a300810336105823080df0f241e981d880bf017c10c83c702ad017e1e183cd02fd0106011828b019a08d41ba804101d6021402f82590342195406080e700de084417184892369039e16d818280df0a2c1f786190566060c06d806f0381017e020805e819b010401181a701d501368cf832480830214020802305160134108837305c6049c1fc8f6d01823bac415886b069207a40c182dd00460e2c10e81ad038604b414f404d8046060c011828b07f20b741c280ab0182175c775882f124a1d5c2704041831e0214011807b05160dd4026804101a646dc15980bd03ee0f14154801d0199034e01181828083008c145807b06ea0fbc0608eeb22ea21f4069841b078e0f1407b80410522060a069c02300f60a2c060812706ea063c15380d303ee0aa415981ed071206cc07380ed04b213d41708e5081db0e2484880231e7e03b43cb879f0aba15c42a1817501c211f484640e78712050c79f80e701db1d540b5872681cf1e5c2a3879e81a7008c0c781ed017b0a440d9404d804601ec108828b010a01343e080d3017a0a72069c37500460434088829f0b8648ac1a8825903ee051494d82a90ec2140c15940bd9252221449588fb004608441e182e3024e0dd41f780bd102a20a4434887f02be064428c83490cb6231c92f40bd804608441e182e306ea2184217830d0c7202f4066d22b04b102f61ba929b0eca1cf2026c02300f608441e1828b05c60dd41f7816f018205f4775804d105245d412c88610fce21f492f80bd0046043408880f70b863e9c1a88739061e07da05ec5d705ea1d849ee819f0aba4de2042c0bd010a0be402a40bd8282061411380cd047202f40a040cd810a0f0c07c80ed07de0dcc1718007020e1e8415140bd81f203b411383ef010a008c1518135101609a40d08761025603bc2da82b6810b021405e813b01f203b40d3823907f206b407780d307ae0a8c16b8385084a0eac20480cd0bae09aa069c0f901da049c09f40bd810a076c01182a3044e0774134834101f203b4095837501a60b841d580f5017a06943aa80e70472050c88590970ec21ebc058909281cf071407c80ed04d204ac1ba83ef10161d841a691b710d604544408124817b03e4076822706ea077413480230682034c17083ab01ea) (ReplayFast.packedGroup 6 0x15412b807704ed0156489818100460a7c006815913421ce4196814902ce07540c44029805200ec00d4029800e069c039825105b2008c14f87a1001a0a6c0ab82e3079e0dcc02a811707ee015c0bb80291dd60524414882b07161f9c435834903d209f42a4904280af4d0c0a4405580ae05dc0fc805480af001c14d808d04a20fe4039815706e60b8c775882b10d60d240f480a50dc6006a013c0030081001e00d807908060b7410a815703460604035829f25f20e047b68177034e038c16c8251022e10041148149000e059c07282770d0a01fc36280690252388c3208e4d1052009c02c925d123e02a4078805680ff1aac0e981b680f33db40bb836f05ba052400382770ba6038c08b83ff034e127c128872701ca01a4364882f124a3c1c1a2400785ba4be41d483a70746068c03584030ae61dfc2ef816706ce0d94726879d0f2e1c9c07281f1102214fc362926503e603c400340738536049c12840718caa006a024c049051e0dcc10c40678faa02fa021c79700fe38da01dc05d034608bc0d8803b06f200dc1c3805d05a608540d6803b03460de403386a107563a4c3cf879d00861c9a033c1b101ce04740d182d300ce02840c5814902a603cc31a403b87b20b4c10a81b101ce06b41d58387023a08bc0d1805d0eae15ac01d832f05ce04340a48f47103645d40239179006d0196011808b0081018e1ea83d30301011e12a80d716fa02fa006c2a700360b7416d8047013a01bc0068065003e006c32a8063057a06fc00e803680cb006c16e82db00b7008c0f6400d801a006c16e802305b60b2406781ec80972474428929910e1011e00d82db01a5010e397810a802b0fe400a403f82da055201dc38500c9009e1c58026806b05b401d402987ee041a013c09103ad007e91584f30037000c042400785d2010a001c6f50046007c1a08027000e000c006838900b5000e37a8002800f1bd404e80038046007c1a0800324d204c4010814305ce001c38b80e8800f422c37e908680071bd400f82f7004e0dbc37a8023003e0d0401083890706000c01a80070e36006c91482bb05f61e843ef823b0432040c17183cf020d006e0a182e7214d001e013801f070600d40018021000e1f7c11d812700520e2410c800d07063c5c00d90871fae3ca410b810521a24164088830b02fe44c42e1804a8053009c37a8023003e0e0c01a8021000e1f7c11d812700060e240068341010200a400d9087245249d401f939b0c8207d48f080ff036601cc8e0811a800f009c37a8023003e0e0c01a83890682008403d80eb04220514003825924520aca01ac01f00460a3c3ef828a8053000c0138389001a44bc387800d224d006e0a182e7210d000e37a8023003e009c1c4800d06821c5c38a8709005601c401a9129071200341c187a70046011c36191e1046e074431f911f064e087c88793110006446c043802904ba490c24288330eee1514442912b0036420a023c00d008e020488f8327043e136420e4047801a3f5488f8091010e032c92140358e2a1c5c01383890706008403c8451001a020423e8029008e15c401a407980f21c5438b8027071200342998fd480f3114438a87170dea008c00f8027071200341c183410042070c01a82a50bc20e841d684bd003e009c37a8023070600840388389001a1c2401587150e2e0d043d3803f01223ca401481092252025492881f304d900fe03c8602806b050c1739082804f1bd4011801f068246dc00f86f5004200fc3ef823b011e0a3c04b802703b21a3403787a100460d0415a8103006a04c413a812f0bca1eec04c86c323f6024c0cd4099845205bc98680c501a2380c37e8703050244f201ac01f007e1f7c01381d9020608a415a86f5004208ec047828f07f2025c346806f02de1e8401183410d92179437280350eee066c13a812f01a2031404986c31f5e438c0a8879f24ca088424b836a8127024c00681d51d7e1d54324850f0f3d024e19a9088806b1b2401180b1006a024c88b833f06762122049c00d0686024a04bc01f0dea0bda02dd1b705bd009e37a8023003e0d0401f87df004e46dc08140278dea027400f8021007e1f7c11d8023068209bc04b80b900b608640318e85051e009c09383730132026c133806703a2069204dd35f23c10266098814321021c1484a405b80460d0417b80b902e202743d381cd0146461c2ec805b059a084c0898119075a19f40c387550632066c04393e70f91025e00f80210365024e12f876f0e8e1e5a047c6f50046007c18240718dea007c06c403f807e1bd4010802301d6007c1a0807b05ee01c4177812901260b04899814b047e0a2c0a182af011d024e37a8023003e01ec01080eb00e20bbc9d6917510fa0acc049823f024a0c141ba828a8127007c37a802305f60084075807b00e20bbc094809d060a0a2c0a1808f86ea4202038c01f0dea008c17b8341007e0a941d5810f007e1bd4011801f1e7e0d043bb82a502620bdc05891fb0bf6097c0ea804e807f1bd4010802301d6007c1a0807b042200fc914845305660bec003828a807f007c37a8021004608441a0807b06ee0f0c07582ef0252007438b82fd0286424200fc6f500aa008c00f803f0812085416b8182803f00fc37a801f04f2015200fc03f05ae065c04e82a70046064c3468229035a03ec0a4802d003e051a01fc023007e))) (q (ReplayFast.packedGroup 6 0x661d182730a7a0d9200ac011000e003400a840325f20e043bf83a304e60d9409e90be802b006400e81cb002a0e1c053401d803219ec0068023002a00ec1c382150d8a0c54320804e803300343944015835a000c37a8041000e004e00280370316054c02281ba8023001c0b080e322b2002600e807d000f001c20b80550029001e003800900220e2437a80070082059c00681ad01560f5c02e821500064d7c39380e507561b242378797065e0a4c0868f47103a2484414800505ce011c8bc824f20c209fa008c6f5000e01040b3868500220e2c0d6800307aa16d402a80130f2e1ce43d88911123245d43fc92330031004e02a800d01ca1c9c0b3865f00263b24012863d0ad6143200cc00504060a647758240802700343b88067000a0b9c3b080550dea01040d680030b6a003439386c907160bac2aa83ed124e070c00f824b067a012c14c81eb04450046003800980aa0022003c00500460e0c00980030042074c008807b0476001c06e82190b6a10049e1801904e900461c181670d0a0014006802301c6100c0d192c9047a016439383c100a607c409182250f2e1e7c1aa808101e21de43bf855d2546004448a9183036a148c086802701d6030410882b3047e00d41504027800a16d47a3881b103e20948ba88171236011c0b487b1060e090403482228043074c0108013000a0f5c0d9402185da0e0c00680210e4d004e00982ed07060f84006872703a600860d5846f1f55004e0d68219004209d4002823b0baa04a400687270d920394002823b0706004c06e840103a6008c03d83cf02de1e840b386850dc6127c0d5802702060d1404187530c8207643b082310aba08943e285b101022484491891326d2205c3d8830305fe0592010c38300331dfc1194015803a1f540a980050012003400c80bf00360e0c24f80e5002a011c3bf8344802b003439386c902ce1a140048383003a0f240318829105a21344898855002a02cc1548229231e45a414340198932006a00ac009003a003416781cf26061a1435080c909960062004c05b000a002400a81b31dce006a00ac009003a0014006806f002a0a3c06e823b03b205bc00d8619020608a40b38727093e1a14364802b0042171c05d802904ea14bc6f78218805312942ef806c8043001411d85d7001a000c2b281eb0432095c13a4015802a006c0048021003a01bc0028023005e1f5408f8039017e0a0c12a402180420074011817d000a003401787d504ae00ca010c0290039002600e80290042002400e802302fa0014006801b005e1f5408f861902ce05bc05f80b70e4e127c30d8057040e06aa010c01b003a00240ec8005047605bc147812701ba01bc011817d001a18640b381030e4e127c30d82290d9206ac103804904320224297876104ea15ac035400980420074002800d045a00c414780dd0476049c2eb801b0c321c9c072849f0d9200b4024821905c60cf409b800304ea02e406a800880630074006801b0c32127c016803100520074011817d0faa00ce02b8061017d00c60028023005d00b61c48534804f0034063401d804e008c03d80c100c600b4108801b003a00cc0188499030500ce3bf85df000a008c07585d702b621f48ba819502424bca018c023001a00c200ec023005a084403d837700360014075800d04b2007430c803183a6031c01f402d804e00b44438002805b001401e4021805a00160d380330042021400680e50e5200c43ab8005011a008c1c4879726be0bcc0ff86c4807303741ba8288806701c402d40318042021432a8005031e01940d08003034e00cc147821901ba48cc40d8867041200c2019c005031e019402881a7011a00e4002818f00ca068400185b502da017c02487a100661f549198289017e206c171933d009a219c138812102560d2c97f825480d70bc40b3406787161c9c39486e30db6079a031c2e5000a0afa025c20305ea0a22022c5d70ac900b616382e50475007e12785790481001600f81a700d601140028063005a00fc08f82a900cd00fe0fb82a9056500b607a806b00e603040bc82590ba6011403182b3000a00fc01c840d034201ac0fb8229078a0a84060817d000605b45ea8945005a206c1b786850096003495b407380c600fc002804500d60684001811f0faa02fc1b480c880c703d403580df03d9016604181fb047900fe0ff80f4800b011407a806b02fa0cdc11a81a1007e023401c81ff03b2040c11480030b6a05b403780cd04624ee4349881b10423cb4438884f0e5a093431c81c90e7e00140dc88f8807f03d40ff806b046a000c02281d90462023401c803f0205011607a81d3001a011424f817a808b003402c80b504ce036c0224059898608b40f0405784061f5410c4055801a3bba014c28f0faa0a2200ec3c300390036279800c800f040400d40038046000c0c0800700360a5407b401f881e398400d40038006021400f829b1cce001c03580f6803f0cdc013801f000e06ca00fc00702fe023408b82a9000602143d6833701ee10fc00f819d0db200a40ab8207029100a613b880b0ec2001c1b6817e800f001c08b80158c32006a003c05502ae008c14f802900c606043d08007053600540d38250802b0b8c11483f702de00549b482771052007c775817680ab003410a8387034e09441eb8029000e0a6c1d5840902ee006c7758829001a) (q (ReplayFast.packedGroup 2 0xe00a800b001a000c01d83d7042a0eac003846f0085000e0d68003000e002c37a80130081002e00a8011000e00342018381001606b4001800f0a12048400380050046005c088803702a6100412593c50305005e00381ba801f100c00692f9070200643be81ad034642fc1008075002e003c07f81ef0185) (ReplayFast.packedGroup 1 0x279801b0002015400440019eda003439380070d920054005800306de0e1c00280370316054c0008137037d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40491 : (runProg 6 (evenMask 217) (s40491,get4 s40491 0) p40491).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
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
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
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
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3935 := (m.poolC true [35] [16, 32] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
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
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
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
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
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
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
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
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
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
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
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
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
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
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [12] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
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
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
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
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h20 h64 h72 h76 h80 h103 h104 h106 h116 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s40491 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3357,Z6921,(R u1 Z3 1)⟩,⟨Z985,Z4402,Z985,Z985⟩,⟨(R u29 Z1569 29),(R Z5352 u20 20),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2497 49),Z6038,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z141,Z3616,Z7332,Z141⟩,⟨Z1165,Z4570,Z1165,Z1165⟩,⟨Z1830,Z5497,Z1830,Z1830⟩,⟨(R u113 Z2720 113),(R Z6210 u116 116),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z406,Z3849,(R Z7543 u104 104),Z406⟩,⟨Z1316,Z5091,Z1316,Z1316⟩,⟨(R u109 Z2122 109),Z5620,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2847,Z6444,Z2847,Z2847⟩⟩,⟨⟨(R Z694 u16 16),Z4219,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u124 Z1446 124),Z5220,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u45 Z2300 45),Z5778,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3037,(R Z6604 u104 104),Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3455,(R Z7011 u104 104),(R u65 Z29 65)⟩,⟨(R Z1039 u116 116),Z4454,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u80 Z1644 80),(R Z5378 u20 20),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2518 113),(R Z6080 u116 116),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z247,Z3671,(R Z7362 u104 104),Z247⟩,⟨Z1197,Z4616,Z1197,Z1197⟩,⟨(R (R Z1869 u104 104) u116 116),Z5523,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨Z2764,Z6258,Z2764,Z2764⟩⟩,⟨⟨Z512,Z3882,Z7653,Z512⟩,⟨Z1348,Z5123,Z1348,Z1348⟩,⟨(R u106 Z2186 106),Z5658,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R (R Z2888 u116 116) u128 128),Z6482,(R (R Z2888 u116 116) u128 128),(R (R Z2888 u116 116) u128 128)⟩⟩,⟨⟨(R u80 (R u72 Z805 72) 80),(R Z4260 u20 20),(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R u93 Z1484 93),Z5256,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2324 109),Z5853,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6648,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3500,Z7093,(R u65 Z62 65)⟩,⟨Z1111,Z4498,Z1111,Z1111⟩,⟨(R Z1737 u42 42),(R Z5414 u20 20),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2555 113),Z6124,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z293,Z3737,Z7494,Z293⟩,⟨(R u72 Z1233 72),Z4703,(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨Z1967,Z5553,Z1967,Z1967⟩,⟨Z2783,Z6362,Z2783,Z2783⟩⟩,⟨⟨(R Z560 u76 76),Z4147,(R Z7718 u116 116),(R Z560 u76 76)⟩,⟨Z1370,Z5147,Z1370,Z1370⟩,⟨Z2220,Z5697,Z2220,Z2220⟩,⟨(R (R Z2972 u42 42) u60 60),Z6520,(R (R Z2972 u42 42) u60 60),(R (R Z2972 u42 42) u60 60)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4300 u20 20),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1500,Z5298,Z1500,Z1500⟩,⟨(R u109 (R u106 Z2361 106) 109),Z5962,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨Z3211,Z6694,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3564,Z7307,(R u1 Z100 1)⟩,⟨Z1140,Z4534,Z1140,Z1140⟩,⟨Z1799,Z5458,Z1799,Z1799⟩,⟨(R u113 Z2613 113),Z6162,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u103 Z341 103),Z3795,(R Z7523 u104 104),(R u103 Z341 103)⟩,⟨Z1254,Z5063,Z1254,Z1254⟩,⟨(R (R u103 Z2026 103) u104 104),Z5593,(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2822,Z6412,Z2822,Z2822⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4183,(R Z7810 u104 104),(R (R u12 Z587 12) u16 16)⟩,⟨Z1406,Z5183,Z1406,Z1406⟩,⟨(R u12 Z2251 12),Z5723,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z2999,Z6560,Z2999,Z2999⟩⟩,⟨⟨Z931,Z4352,Z931,Z931⟩,⟨(R u93 Z1532 93),(R Z5325 u20 20),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2420 109),(R Z6000 u104 104),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u64 Z3280 64),Z6839,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3382,Z6947,(R u1 Z8 1)⟩,⟨Z1017,Z4414,Z1017,Z1017⟩,⟨(R u93 Z1583 93),(R Z5361 u20 20),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u113 Z2506 113),Z6054,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u72 Z174 72),Z3632,Z7338,(R u72 Z174 72)⟩,⟨Z1172,Z4576,Z1172,Z1172⟩,⟨Z1834,Z5502,Z1834,Z1834⟩,⟨Z2742,Z6218,Z2742,Z2742⟩⟩,⟨⟨(R u65 Z447 65),Z3857,(R Z7554 u116 116),(R u65 Z447 65)⟩,⟨Z1323,Z5097,Z1323,Z1323⟩,⟨(R u106 Z2173 106),Z5638,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u64 Z2851 64),Z6456,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R u80 Z709 80),Z4236,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u124 Z1454 124),Z5233,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R u45 Z2312 45),Z5784,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3044,(R Z6612 u104 104),Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3462,Z7057,(R u65 Z34 65)⟩,⟨(R u29 Z1044 29),Z4463,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5385 u20 20),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2523 49),Z6088,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z267,Z3689,(R Z7372 u104 104),Z267⟩,⟨Z1203,Z4675,Z1203,Z1203⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5530,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2771,Z6268,Z2771,Z2771⟩⟩,⟨⟨(R u12 Z519 12),Z3887,(R Z7662 u104 104),(R u12 Z519 12)⟩,⟨Z1353,Z5129,Z1353,Z1353⟩,⟨Z2197,Z5667,Z2197,Z2197⟩,⟨(R (R (R Z2892 u104 104) u116 116) u128 128),Z6494,(R (R (R Z2892 u104 104) u116 116) u128 128),(R (R (R Z2892 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R Z4272 u20 20),(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u93 Z1488 93),Z5262,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨Z2329,Z5859,Z2329,Z2329⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6660 u116 116),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3506,Z7177,(R u65 Z66 65)⟩,⟨Z1118,Z4507,Z1118,Z1118⟩,⟨(R u106 Z1753 106),Z5429,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R Z2574 u116 116),Z6134,(R Z2574 u116 116),(R Z2574 u116 116)⟩⟩,⟨⟨Z317,Z3758,Z7502,Z317⟩,⟨(R u72 Z1237 72),Z4708,(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨(R Z1973 u104 104),Z5558,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2787,(R Z6372 u104 104),Z2787,Z2787⟩⟩,⟨⟨Z564,Z4151,(R Z7735 u116 116),Z564⟩,⟨Z1381,Z5153,Z1381,Z1381⟩,⟨Z2229,Z5703,Z2229,Z2229⟩,⟨(R u106 Z2978 106),Z6536,(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨(R Z907 u20 20),(R Z4312 u20 20),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u29 Z1504 29),Z5303,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2365 109),Z5974,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R Z3259 u128 128),Z6770,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3574,Z7311,(R u1 Z104 1)⟩,⟨Z1145,Z4539,Z1145,Z1145⟩,⟨Z1818,Z5463,Z1818,Z1818⟩,⟨(R u113 Z2617 113),Z6182,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u103 Z346 103),Z3811,Z7529,(R u103 Z346 103)⟩,⟨(R u29 Z1267 29),Z5071,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2041,Z5598,Z2041,Z2041⟩,⟨(R u103 Z2829 103),(R Z6420 u104 104),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z4188,Z7846,(R (R u12 Z591 12) u16 16)⟩,⟨Z1410,Z5189,Z1410,Z1410⟩,⟨(R u106 Z2270 106),Z5741,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R Z3020 u60 60),(R Z6572 u104 104),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z936,Z4363,Z936,Z936⟩,⟨(R u93 Z1536 93),(R Z5331 u20 20),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2424 109),(R Z6008 u116 116),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3318,Z6849,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3390,(R Z6951 u104 104),(R u65 Z21 65)⟩,⟨Z1023,Z4422,Z1023,Z1023⟩,⟨(R u93 Z1593 93),(R Z5367 u20 20),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2510 113),Z6062,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u72 Z186 72),Z3639,(R Z7347 u116 116),(R u72 Z186 72)⟩,⟨Z1180,Z4586,Z1180,Z1180⟩,⟨Z1838,Z5510,Z1838,Z1838⟩,⟨Z2753,Z6238,Z2753,Z2753⟩⟩,⟨⟨(R u12 Z471 12),Z3873,Z7583,(R u12 Z471 12)⟩,⟨Z1330,Z5105,Z1330,Z1330⟩,⟨(R u106 Z2178 106),Z5643,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u64 Z2855 64),(R Z6464 u104 104),(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R Z745 u16 16),Z4247,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1470 29),Z5242,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2316 109),Z5805,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 Z3088 124),(R Z6624 u104 104),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3467,Z7085,(R u1 Z38 1)⟩,⟨(R u93 Z1082 93),Z4470,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5403 u20 20),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2527 49),Z6096,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u72 Z277 72),Z3716,(R Z7383 u116 116),(R u72 Z277 72)⟩,⟨(R (R Z1224 u8 8) u20 20),Z4686,(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨Z1937,Z5537,Z1937,Z1937⟩,⟨Z2775,Z6276,Z2775,Z2775⟩⟩,⟨⟨Z538,(R Z4126 u20 20),(R Z7675 u116 116),Z538⟩,⟨Z1357,Z5136,Z1357,Z1357⟩,⟨Z2209,Z5674,Z2209,Z2209⟩,⟨(R u113 Z2927 113),(R Z6502 u104 104),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R Z4278 u20 20),(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u93 Z1492 93),Z5267,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2337 45),Z5868,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3183,(R Z6668 u116 116),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3536,Z7206,(R u65 Z70 65)⟩,⟨Z1125,Z4512,Z1125,Z1125⟩,⟨Z1765,Z5438,Z1765,Z1765⟩,⟨(R u49 Z2578 49),Z6142,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z3763,(R Z7506 u116 116),(R (R Z325 u8 8) u39 39)⟩,⟨(R u72 Z1241 72),Z4718,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R u103 Z2015 103),Z5577,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R Z2810 u39 39),(R Z6379 u116 116),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨(R u12 Z573 12),Z4167,Z7761,(R u12 Z573 12)⟩,⟨Z1388,Z5160,Z1388,Z1388⟩,⟨Z2236,Z5711,Z2236,Z2236⟩,⟨(R u124 Z2985 124),Z6544,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z922,Z4327,Z922,Z922⟩,⟨(R u29 Z1508 29),Z5309,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2386 45),Z5984,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u64 Z3266 64),Z6819,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3589,Z7315,(R u65 Z118 65)⟩,⟨Z1149,Z4548,Z1149,Z1149⟩,⟨Z1822,Z5469,Z1822,Z1822⟩,⟨(R Z2651 u20 20),Z6192,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R u80 (R u72 Z384 72) 80),Z3821,Z7534,(R u80 (R u72 Z384 72) 80)⟩,⟨(R u93 Z1287 93),(R Z5079 u20 20),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R (R Z2052 u8 8) u39 39),Z5604,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨(R u103 Z2833 103),(R Z6428 u116 116),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4202,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1414,(R Z5203 u20 20),Z1414,Z1414⟩,⟨(R u124 Z2276 124),Z5746,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u124 Z3028 124),Z6582,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R Z959 u20 20),Z4368,(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R u29 Z1555 29),(R Z5338 u20 20),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u64 Z2452 64),Z6016,(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨Z3326,(R Z6858 u104 104),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3437,(R Z6993 u104 104),(R u65 Z25 65)⟩,⟨Z1032,Z4448,Z1032,Z1032⟩,⟨(R u64 Z1624 64),(R Z5372 u20 20),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u113 Z2514 113),(R Z6070 u104 104),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3645,Z7351,(R u65 Z221 65)⟩,⟨Z1192,Z4603,Z1192,Z1192⟩,⟨Z1859,Z5519,Z1859,Z1859⟩,⟨Z2757,Z6248,Z2757,Z2757⟩⟩,⟨⟨Z502,Z3878,Z7643,Z502⟩,⟨Z1341,Z5114,Z1341,Z1341⟩,⟨(R u106 Z2182 106),Z5649,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z2859,(R Z6472 u116 116),Z2859,Z2859⟩⟩,⟨⟨(R u80 Z755 80),Z4252,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1477 29),Z5247,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2320 109),Z5810,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R u124 Z3101 124) u128 128),Z6636,(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3493,(R Z7089 u116 116),(R u1 Z42 1)⟩,⟨Z1096,Z4492,Z1096,Z1096⟩,⟨(R Z1733 u42 42),(R Z5408 u20 20),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u49 Z2531 49),Z6116,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u72 Z287 72),Z3724,Z7489,(R u72 Z287 72)⟩,⟨Z1229,Z4694,Z1229,Z1229⟩,⟨Z1947,Z5546,Z1947,Z1947⟩,⟨Z2779,Z6288,Z2779,Z2779⟩⟩,⟨⟨Z556,Z4139,Z7692,Z556⟩,⟨Z1362,Z5142,Z1362,Z1362⟩,⟨Z2214,Z5679,Z2214,Z2214⟩,⟨Z2946,(R Z6512 u116 116),Z2946,Z2946⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4294 u20 20),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1496 93),Z5276,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2357 109),Z5954,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3206 u128 128),Z6680,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3545,(R Z7232 u116 116),(R u1 Z90 1)⟩,⟨Z1136,Z4519,Z1136,Z1136⟩,⟨Z1789,Z5443,Z1789,Z1789⟩,⟨(R u49 Z2589 49),Z6150,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u72 Z334 72),Z3773,(R Z7514 u104 104),(R u72 Z334 72)⟩,⟨Z1245,Z4731,Z1245,Z1245⟩,⟨(R u103 Z2022 103),Z5583,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2818,Z6402,Z2818,Z2818⟩⟩,⟨⟨(R u12 Z580 12),Z4174,Z7789,(R u12 Z580 12)⟩,⟨Z1395,Z5178,Z1395,Z1395⟩,⟨Z2240,Z5716,Z2240,Z2240⟩,⟨(R u106 Z2989 106),Z6552,(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨Z926,Z4336,Z926,Z926⟩,⟨(R u93 Z1528 93),(R Z5318 u20 20),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2409 109),Z5992,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨(R u64 Z3273 64),Z6829,(R u64 Z3273 64),(R u64 Z3273 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3596,Z7321,(R u65 Z128 65)⟩,⟨Z1156,Z4554,Z1156,Z1156⟩,⟨Z1826,Z5477,Z1826,Z1826⟩,⟨(R u49 Z2682 49),Z6200,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u72 Z391 72),Z3842,(R Z7539 u104 104),(R u72 Z391 72)⟩,⟨Z1307,(R Z5087 u20 20),Z1307,Z1307⟩,⟨(R u109 (R u106 Z2110 106) 109),Z5612,(R u109 (R u106 Z2110 106) 109),(R u109 (R u106 Z2110 106) 109)⟩,⟨Z2843,Z6436,Z2843,Z2843⟩⟩,⟨⟨Z671,Z4212,Z671,Z671⟩,⟨Z1440,Z5209,Z1440,Z1440⟩,⟨(R u124 Z2285 124),Z5757,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u124 Z3032 124),Z6592,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z969,Z4379,Z969,Z969⟩,⟨(R u29 Z1565 29),(R Z5347 u20 20),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2490 49),Z6024,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3337,Z6907,Z3337,Z3337⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3359,Z6925,(R u1 Z4 1)⟩,⟨Z986,Z4403,Z986,Z986⟩,⟨(R u93 Z1580 93),(R Z5353 u20 20),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u49 Z2498 49),Z6046,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨(R u12 Z150 12),Z3618,(R Z7335 u104 104),(R u12 Z150 12)⟩,⟨Z1167,Z4572,Z1167,Z1167⟩,⟨Z1831,Z5498,Z1831,Z1831⟩,⟨Z2731,(R Z6212 u116 116),Z2731,Z2731⟩⟩,⟨⟨(R u1 Z408 1),Z3850,(R Z7544 u104 104),(R u1 Z408 1)⟩,⟨Z1317,Z5092,Z1317,Z1317⟩,⟨(R u109 Z2128 109),Z5621,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u64 Z2848 64),Z6450,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨(R Z695 u16 16),Z4231,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u124 Z1448 124),Z5221,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u45 Z2301 45),Z5779,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3038,(R (R Z6606 u104 104) u116 116),Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3456,Z7029,(R u65 Z30 65)⟩,⟨(R Z1040 u116 116),Z4455,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u80 Z1646 80),(R Z5380 u20 20),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u113 Z2519 113),Z6082,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z255,Z3672,Z7365,Z255⟩,⟨Z1198,Z4619,Z1198,Z1198⟩,⟨(R (R Z1870 u104 104) u116 116),Z5526,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨Z2768,Z6260,Z2768,Z2768⟩⟩,⟨⟨(R u12 Z513 12),Z3883,(R Z7654 u116 116),(R u12 Z513 12)⟩,⟨Z1349,Z5125,Z1349,Z1349⟩,⟨(R u106 Z2187 106),Z5659,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R (R Z2889 u104 104) u116 116),Z6484,(R (R Z2889 u104 104) u116 116),(R (R Z2889 u104 104) u116 116)⟩⟩,⟨⟨(R u80 Z806 80),(R Z4262 u20 20),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u93 Z1485 93),Z5257,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2325 109),Z5855,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6654 u116 116),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3501,Z7107,(R u65 Z63 65)⟩,⟨Z1114,Z4499,Z1114,Z1114⟩,⟨(R u106 Z1749 106),(R Z5417 u20 20),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2556 113),Z6128,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z298,Z3739,(R Z7495 u116 116),Z298⟩,⟨Z1234,Z4704,Z1234,Z1234⟩,⟨Z1969,Z5554,Z1969,Z1969⟩,⟨Z2784,Z6366,Z2784,Z2784⟩⟩,⟨⟨(R Z561 u76 76),Z4148,Z7725,(R Z561 u76 76)⟩,⟨Z1374,Z5148,Z1374,Z1374⟩,⟨Z2223,Z5698,Z2223,Z2223⟩,⟨(R u124 Z2973 124),Z6524,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z883,(R Z4306 u20 20),Z883,Z883⟩,⟨(R u29 Z1501 29),Z5299,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 (R u106 Z2362 106) 109),Z5964,(R u109 (R u106 Z2362 106) 109),(R u109 (R u106 Z2362 106) 109)⟩,⟨(R u64 Z3216 64),Z6696,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3566,Z7308,(R u1 Z101 1)⟩,⟨Z1142,Z4535,Z1142,Z1142⟩,⟨(R u103 Z1808 103),Z5459,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2614 113),Z6164,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u103 Z342 103),Z3797,Z7524,(R u103 Z342 103)⟩,⟨(R u29 Z1255 29),Z5064,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R u103 Z2027 103) u104 104),Z5594,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨(R u103 Z2823 103),Z6414,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z4184,Z7825,(R (R u12 Z588 12) u16 16)⟩,⟨Z1407,Z5185,Z1407,Z1407⟩,⟨(R u12 Z2260 12),Z5724,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3012,Z6562,Z3012,Z3012⟩⟩,⟨⟨Z932,Z4354,Z932,Z932⟩,⟨(R u93 Z1533 93),(R Z5327 u20 20),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2421 109),Z6002,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u64 Z3284 64),(R Z6840 u104 104),(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3384,Z6948,(R u1 Z11 1)⟩,⟨Z1018,Z4415,Z1018,Z1018⟩,⟨(R u93 Z1590 93),(R Z5362 u20 20),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u113 Z2507 113),Z6056,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u72 Z179 72),Z3633,Z7339,(R u72 Z179 72)⟩,⟨Z1175,Z4582,Z1175,Z1175⟩,⟨Z1835,Z5504,Z1835,Z1835⟩,⟨Z2748,Z6220,Z2748,Z2748⟩⟩,⟨⟨Z455,Z3861,(R Z7555 u116 116),Z455⟩,⟨Z1327,Z5098,Z1327,Z1327⟩,⟨(R u106 Z2175 106),Z5639,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨Z2852,Z6458,Z2852,Z2852⟩⟩,⟨⟨(R u80 Z710 80),Z4239,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u124 Z1457 124),Z5234,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u109 Z2313 109),Z5785,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3051,(R Z6614 u104 104),Z3051,Z3051⟩⟩⟩,⟨⟨⟨Z35,Z3463,Z7082,Z35⟩,⟨(R u93 Z1070 93),Z4464,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5386 u20 20),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2524 49),Z6090,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z268 u8 8),Z3690,(R Z7373 u104 104),(R Z268 u8 8)⟩,⟨Z1205,Z4676,Z1205,Z1205⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5531,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2772,(R Z6270 u116 116),Z2772,Z2772⟩⟩,⟨⟨(R u12 Z522 12),Z3888,(R Z7665 u104 104),(R u12 Z522 12)⟩,⟨Z1354,Z5132,Z1354,Z1354⟩,⟨Z2198,Z5668,Z2198,Z2198⟩,⟨(R u49 Z2895 49),Z6496,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u80 Z813 80),(R Z4274 u20 20),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u93 Z1489 93),Z5263,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2331 45),Z5862,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6662 u116 116),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3527,Z7181,(R u65 Z67 65)⟩,⟨Z1119,Z4508,Z1119,Z1119⟩,⟨(R u106 Z1755 106),Z5430,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2575,Z6136,Z2575,Z2575⟩⟩,⟨⟨(R Z321 u8 8),Z3759,Z7503,(R Z321 u8 8)⟩,⟨Z1238,Z4714,Z1238,Z1238⟩,⟨(R Z1974 u104 104),Z5572,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2796,Z6374,Z2796,Z2796⟩⟩,⟨⟨(R u12 Z567 12),Z4152,(R Z7741 u104 104),(R u12 Z567 12)⟩,⟨Z1382,Z5155,Z1382,Z1382⟩,⟨Z2230,Z5704,Z2230,Z2230⟩,⟨Z2979,(R Z6538 u104 104),Z2979,Z2979⟩⟩,⟨⟨Z908,Z4314,Z908,Z908⟩,⟨(R u29 Z1505 29),Z5305,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2382,Z5978,Z2382,Z2382⟩,⟨(R Z3260 u128 128),Z6774,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3575,(R Z7312 u104 104),(R u65 Z115 65)⟩,⟨Z1146,Z4540,Z1146,Z1146⟩,⟨Z1819,Z5464,Z1819,Z1819⟩,⟨(R Z2626 u116 116),Z6184,(R Z2626 u116 116),(R Z2626 u116 116)⟩⟩,⟨⟨(R u72 Z380 72),Z3813,(R Z7531 u104 104),(R u72 Z380 72)⟩,⟨Z1278,Z5072,Z1278,Z1278⟩,⟨Z2042,Z5599,Z2042,Z2042⟩,⟨(R u103 Z2830 103),Z6422,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z618,(R Z4190 u20 20),Z618,Z618⟩,⟨Z1411,Z5192,Z1411,Z1411⟩,⟨(R u124 (R u106 Z2271 106) 124),Z5742,(R u124 (R u106 Z2271 106) 124),(R u124 (R u106 Z2271 106) 124)⟩,⟨(R Z3021 u60 60),Z6576,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z953,Z4364,Z953,Z953⟩,⟨Z1552,(R Z5334 u20 20),Z1552,Z1552⟩,⟨Z2435,Z6010,Z2435,Z2435⟩,⟨Z3319,(R Z6850 u116 116),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3427,Z6952,(R u65 Z22 65)⟩,⟨Z1026,Z4426,Z1026,Z1026⟩,⟨(R u93 Z1594 93),(R Z5368 u20 20),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2511 113),Z6064,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z191 u76 76),Z3641,Z7348,(R Z191 u76 76)⟩,⟨Z1181,Z4588,Z1181,Z1181⟩,⟨Z1846,Z5512,Z1846,Z1846⟩,⟨Z2754,Z6242,Z2754,Z2754⟩⟩,⟨⟨Z491,Z3874,(R Z7605 u104 104),Z491⟩,⟨Z1333,Z5110,Z1333,Z1333⟩,⟨(R u106 Z2179 106),Z5645,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z2856,Z6466,Z2856,Z2856⟩⟩,⟨⟨(R Z746 u16 16),Z4248,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1474 29),Z5243,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2317 109),Z5806,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u124 Z3094 124),(R Z6630 u116 116),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3488,Z7086,(R u1 Z39 1)⟩,⟨(R u93 Z1083 93),Z4471,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5404 u20 20),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2528 49),Z6106,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u72 Z284 72),Z3718,(R Z7384 u116 116),(R u72 Z284 72)⟩,⟨(R (R Z1226 u8 8) u20 20),Z4687,(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨Z1940,Z5538,Z1940,Z1940⟩,⟨Z2776,Z6278,Z2776,Z2776⟩⟩,⟨⟨Z550,(R Z4127 u20 20),Z7680,Z550⟩,⟨Z1358,Z5137,Z1358,Z1358⟩,⟨Z2210,Z5675,Z2210,Z2210⟩,⟨(R u113 Z2933 113),(R Z6504 u104 104),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R Z4280 u20 20),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u93 Z1493 93),Z5272,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2338 45),Z5871,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3201,Z6674,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3538,(R Z7207 u104 104),(R u65 Z71 65)⟩,⟨Z1128,Z4514,Z1128,Z1128⟩,⟨(R Z1786 u39 39),Z5439,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2579 49),Z6144,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u72 Z328 72),Z3764,Z7508,(R u72 Z328 72)⟩,⟨Z1242,Z4719,Z1242,Z1242⟩,⟨(R u103 Z2016 103),Z5579,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2815,Z6382,Z2815,Z2815⟩⟩,⟨⟨(R u12 Z574 12),Z4170,(R Z7769 u104 104),(R u12 Z574 12)⟩,⟨Z1389,Z5161,Z1389,Z1389⟩,⟨Z2237,Z5712,Z2237,Z2237⟩,⟨(R u124 (R u106 Z2986 106) 124),(R Z6546 u116 116),(R u124 (R u106 Z2986 106) 124),(R u124 (R u106 Z2986 106) 124)⟩⟩,⟨⟨Z923,Z4330,Z923,Z923⟩,⟨(R u29 Z1509 29),Z5312,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2394 45),Z5986,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u64 Z3267 64),Z6820,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3591,Z7316,(R u65 Z125 65)⟩,⟨Z1151,Z4550,Z1151,Z1151⟩,⟨Z1823,Z5471,Z1823,Z1823⟩,⟨(R (R Z2652 u20 20) u60 60),Z6194,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R u72 Z385 72),Z3823,Z7535,(R u72 Z385 72)⟩,⟨(R u93 Z1292 93),(R Z5083 u20 20),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R Z2053 u8 8) u39 39),Z5606,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨Z2835,Z6430,Z2835,Z2835⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4207,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u12 Z1416 12),(R Z5204 u20 20),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u106 Z2279 106),Z5748,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R u124 Z3029 124),Z6584,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R Z960 u20 20),Z4375,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u29 Z1556 29),(R Z5339 u20 20),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R Z2457 u16 16),Z6018,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3327,(R Z6863 u116 116),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3451,(R Z7001 u104 104),(R u65 Z26 65)⟩,⟨Z1036,Z4450,Z1036,Z1036⟩,⟨(R Z1627 u16 16),(R Z5373 u20 20),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2515 113),(R Z6072 u104 104),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3647,(R Z7354 u104 104),(R u65 Z226 65)⟩,⟨Z1193,Z4604,Z1193,Z1193⟩,⟨(R (R Z1865 u104 104) u116 116),Z5520,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨Z2760,Z6252,Z2760,Z2760⟩⟩,⟨⟨(R u106 Z503 106),Z3879,(R Z7644 u104 104),(R u106 Z503 106)⟩,⟨Z1344,Z5116,Z1344,Z1344⟩,⟨(R u106 Z2183 106),Z5652,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u64 Z2860 64),Z6474,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨(R u80 Z756 80),(R Z4254 u20 20),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u29 Z1478 29),Z5249,(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u109 Z2321 109),Z5812,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u124 (R Z3102 u116 116) 124),Z6638,(R u124 (R Z3102 u116 116) 124),(R u124 (R Z3102 u116 116) 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3495,Z7090,(R u1 Z43 1)⟩,⟨Z1101,Z4494,Z1101,Z1101⟩,⟨(R Z1734 u42 42),(R Z5410 u20 20),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u49 Z2532 49),Z6118,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u72 Z288 72),Z3729,Z7491,(R u72 Z288 72)⟩,⟨(R u72 Z1230 72),Z4695,(R u72 Z1230 72),(R u72 Z1230 72)⟩,⟨Z1949,Z5547,Z1949,Z1949⟩,⟨Z2780,Z6350,Z2780,Z2780⟩⟩,⟨⟨Z557,Z4143,(R Z7699 u116 116),Z557⟩,⟨Z1364,Z5143,Z1364,Z1364⟩,⟨Z2215,Z5693,Z2215,Z2215⟩,⟨Z2953,Z6514,Z2953,Z2953⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4296 u20 20),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1497 93),Z5279,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2358 109),Z5956,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3207 u128 128),Z6682,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3547,Z7233,(R u1 Z91 1)⟩,⟨Z1137,Z4520,Z1137,Z1137⟩,⟨(R Z1791 u39 39),Z5449,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2590 49),Z6152,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u103 (R u72 Z335 72) 103),Z3774,Z7515,(R u103 (R u72 Z335 72) 103)⟩,⟨(R u72 Z1246 72),Z4732,(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨(R u103 Z2023 103),Z5586,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u103 Z2819 103),Z6404,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u12 Z581 12),Z4175,(R (R Z7797 u104 104) u116 116),(R u12 Z581 12)⟩,⟨Z1396,Z5179,Z1396,Z1396⟩,⟨Z2241,Z5719,Z2241,Z2241⟩,⟨Z2990,Z6554,Z2990,Z2990⟩⟩,⟨⟨Z927,Z4347,Z927,Z927⟩,⟨(R u93 Z1529 93),(R Z5321 u20 20),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z5994,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨(R u64 Z3274 64),Z6830,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3613,Z7323,(R u65 Z129 65)⟩,⟨Z1158,Z4556,Z1158,Z1158⟩,⟨Z1827,Z5480,Z1827,Z1827⟩,⟨(R u113 Z2708 113),(R Z6202 u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u80 (R u72 Z393 72) 80),Z3843,(R (R Z7540 u104 104) u116 116),(R u80 (R u72 Z393 72) 80)⟩,⟨Z1309,Z5088,Z1309,Z1309⟩,⟨(R u109 (R u106 Z2115 106) 109),Z5613,(R u109 (R u106 Z2115 106) 109),(R u109 (R u106 Z2115 106) 109)⟩,⟨Z2844,Z6438,Z2844,Z2844⟩⟩,⟨⟨Z688,Z4214,Z688,Z688⟩,⟨Z1441,Z5213,Z1441,Z1441⟩,⟨(R u45 Z2297 45),Z5774,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u124 Z3033 124),Z6594,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z971,Z4382,Z971,Z971⟩,⟨(R u29 Z1566 29),(R Z5348 u20 20),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2491 49),Z6030,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3339,(R Z6909 u104 104),Z3339,Z3339⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3373,Z6927,(R u1 Z5 1)⟩,⟨Z988,Z4404,Z988,Z988⟩,⟨(R u93 Z1581 93),(R Z5358 u20 20),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2503 49),Z6050,(R u49 Z2503 49),(R u49 Z2503 49)⟩⟩,⟨⟨(R (R Z164 u8 8) u20 20),Z3619,Z7336,(R (R Z164 u8 8) u20 20)⟩,⟨Z1169,Z4574,Z1169,Z1169⟩,⟨Z1832,Z5499,Z1832,Z1832⟩,⟨Z2734,Z6214,Z2734,Z2734⟩⟩,⟨⟨(R u65 Z434 65),Z3854,(R Z7546 u116 116),(R u65 Z434 65)⟩,⟨Z1321,Z5093,Z1321,Z1321⟩,⟨(R u106 Z2170 106),Z5623,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u64 Z2849 64),Z6452,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨Z696,Z4234,Z696,Z696⟩,⟨Z1450,Z5225,Z1450,Z1450⟩,⟨(R u45 Z2304 45),Z5781,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3042,(R (R Z6608 u104 104) u116 116),Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3458,Z7039,(R u65 Z31 65)⟩,⟨(R Z1041 u116 116),Z4456,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R Z1654 u128 128),(R Z5381 u20 20),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2521 113),Z6084,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z256,Z3675,(R Z7370 u104 104),Z256⟩,⟨Z1199,Z4620,Z1199,Z1199⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5527,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2769,(R Z6262 u104 104),Z2769,Z2769⟩⟩,⟨⟨(R u12 Z516 12),Z3885,(R Z7660 u104 104),(R u12 Z516 12)⟩,⟨Z1350,Z5126,Z1350,Z1350⟩,⟨(R u106 Z2188 106),Z5661,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R (R Z2890 u104 104) u128 128),Z6486,(R (R Z2890 u104 104) u128 128),(R (R Z2890 u104 104) u128 128)⟩⟩,⟨⟨(R u80 Z807 80),(R Z4266 u20 20),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u93 Z1486 93),Z5258,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2326 109),Z5856,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6656 u116 116),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3503,(R Z7145 u104 104),(R u65 Z64 65)⟩,⟨Z1116,Z4500,Z1116,Z1116⟩,⟨Z1751,Z5422,Z1751,Z1751⟩,⟨(R u113 Z2557 113),Z6130,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z300,Z3741,Z7499,Z300⟩,⟨(R u72 Z1235 72),Z4706,(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R Z1971 u104 104),Z5555,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2785,Z6368,Z2785,Z2785⟩⟩,⟨⟨(R Z562 u76 76),Z4149,(R Z7733 u104 104),(R Z562 u76 76)⟩,⟨Z1375,Z5151,Z1375,Z1375⟩,⟨Z2224,Z5700,Z2224,Z2224⟩,⟨(R u124 (R u106 Z2975 106) 124),Z6528,(R u124 (R u106 Z2975 106) 124),(R u124 (R u106 Z2975 106) 124)⟩⟩,⟨⟨Z900,(R Z4308 u20 20),Z900,Z900⟩,⟨(R u29 Z1502 29),Z5301,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2363 109),Z5966,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3237,Z6704,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3569,Z7309,(R u1 Z102 1)⟩,⟨Z1143,Z4536,Z1143,Z1143⟩,⟨(R u103 Z1809 103),Z5460,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2615 113),Z6172,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z343,Z3799,(R Z7525 u116 116),Z343⟩,⟨(R u29 Z1260 29),Z5068,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R (R u103 Z2028 103) u104 104),Z5596,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨(R u103 Z2827 103),Z6416,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u12 Z589 12),Z4186,(R Z7835 u116 116),(R u12 Z589 12)⟩,⟨Z1408,Z5186,Z1408,Z1408⟩,⟨(R (R Z2263 u42 42) u60 60),Z5738,(R (R Z2263 u42 42) u60 60),(R (R Z2263 u42 42) u60 60)⟩,⟨Z3015,Z6564,Z3015,Z3015⟩⟩,⟨⟨Z933,Z4355,Z933,Z933⟩,⟨(R u93 Z1534 93),(R Z5328 u20 20),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z6004,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨(R u64 (R Z3285 u60 60) 64),(R Z6842 u116 116),(R u64 (R Z3285 u60 60) 64),(R u64 (R Z3285 u60 60) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3385,Z6949,(R u1 Z18 1)⟩,⟨Z1020,Z4418,Z1020,Z1020⟩,⟨(R u93 Z1591 93),(R Z5363 u20 20),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2508 113),Z6058,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u72 Z180 72),Z3635,Z7344,(R u72 Z180 72)⟩,⟨Z1178,Z4583,Z1178,Z1178⟩,⟨Z1836,Z5505,Z1836,Z1836⟩,⟨Z2749,Z6224,Z2749,Z2749⟩⟩,⟨⟨Z459,Z3866,Z7559,Z459⟩,⟨Z1328,Z5100,Z1328,Z1328⟩,⟨(R u106 Z2176 106),Z5641,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z2853,Z6460,Z2853,Z2853⟩⟩,⟨⟨Z722,Z4240,Z722,Z722⟩,⟨(R Z1460 u76 76),Z5236,(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨(R u109 Z2314 109),Z5788,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 Z3081 124),(R Z6616 u104 104),(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3464,Z7083,(R u1 Z36 1)⟩,⟨(R u93 Z1076 93),Z4466,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5388 u20 20),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2525 49),Z6092,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z270 u8 8),Z3691,(R Z7375 u104 104),(R Z270 u8 8)⟩,⟨Z1210,Z4679,Z1210,Z1210⟩,⟨Z1924,Z5533,Z1924,Z1924⟩,⟨Z2773,(R Z6272 u116 116),Z2773,Z2773⟩⟩,⟨⟨Z524,Z3935,Z7671,Z524⟩,⟨Z1355,Z5133,Z1355,Z1355⟩,⟨Z2199,Z5670,Z2199,Z2199⟩,⟨(R u49 Z2902 49),Z6498,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u80 (R u72 Z817 72) 80),(R Z4276 u20 20),(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨(R u93 Z1490 93),Z5264,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2332 45),Z5864,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3158,(R Z6664 u116 116),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3528,Z7202,(R u65 Z68 65)⟩,⟨Z1120,Z4510,Z1120,Z1120⟩,⟨(R u106 Z1756 106),Z5432,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u49 Z2576 49),(R Z6138 u104 104),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),Z3760,(R Z7504 u104 104),(R (R Z322 u8 8) u39 39)⟩,⟨(R u72 Z1239 72),Z4715,(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨Z1975,Z5575,Z1975,Z1975⟩,⟨Z2802,(R Z6377 u116 116),Z2802,Z2802⟩⟩,⟨⟨(R u12 Z568 12),Z4155,(R (R Z7742 u104 104) u116 116),(R u12 Z568 12)⟩,⟨Z1383,Z5156,Z1383,Z1383⟩,⟨Z2233,Z5707,Z2233,Z2233⟩,⟨(R u124 Z2983 124),(R Z6540 u104 104),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z920,Z4316,Z920,Z920⟩,⟨(R u29 Z1506 29),Z5306,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2383 45),Z5980,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R Z3261 u128 128),(R Z6798 u104 104),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3578,Z7313,(R u65 Z116 65)⟩,⟨Z1147,Z4546,Z1147,Z1147⟩,⟨Z1820,Z5467,Z1820,Z1820⟩,⟨(R Z2649 u60 60),Z6186,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u80 (R u72 Z381 72) 80),Z3816,Z7532,(R u80 (R u72 Z381 72) 80)⟩,⟨(R u93 Z1281 93),(R Z5077 u20 20),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2044,Z5602,Z2044,Z2044⟩,⟨Z2831,Z6424,Z2831,Z2831⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4192 u20 20),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1412,(R Z5197 u20 20),Z1412,Z1412⟩,⟨Z2273,Z5743,Z2273,Z2273⟩,⟨(R Z3023 u60 60),(R Z6578 u116 116),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R Z957 u20 20),Z4366,(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1553,(R Z5335 u20 20),Z1553,Z1553⟩,⟨(R u64 Z2443 64),Z6012,(R u64 Z2443 64),(R u64 Z2443 64)⟩,⟨Z3320,(R Z6856 u104 104),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3433,(R Z6953 u116 116),(R u65 Z23 65)⟩,⟨Z1027,Z4428,Z1027,Z1027⟩,⟨(R u93 Z1595 93),(R Z5369 u20 20),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2512 113),Z6066,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z194,Z3642,Z7349,Z194⟩,⟨Z1187,Z4599,Z1187,Z1187⟩,⟨Z1848,Z5516,Z1848,Z1848⟩,⟨Z2755,Z6244,Z2755,Z2755⟩⟩,⟨⟨(R u106 Z492 106),Z3875,Z7625,(R u106 Z492 106)⟩,⟨Z1335,Z5111,Z1335,Z1335⟩,⟨(R u106 Z2180 106),Z5646,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u64 Z2857 64),Z6468,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R Z747 u16 16),Z4250,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1475 29),Z5245,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2318 109),Z5807,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R (R u124 (R Z3099 u116 116) 124) u128 128),(R Z6632 u116 116),(R (R u124 (R Z3099 u116 116) 124) u128 128),(R (R u124 (R Z3099 u116 116) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3489,(R Z7087 u104 104),(R u1 Z40 1)⟩,⟨Z1091,Z4472,Z1091,Z1091⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5406 u20 20),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2529 49),Z6108,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u72 Z285 72),Z3719,Z7388,(R u72 Z285 72)⟩,⟨(R (R Z1227 u8 8) u20 20),Z4690,(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨Z1943,Z5540,Z1943,Z1943⟩,⟨Z2777,Z6280,Z2777,Z2777⟩⟩,⟨⟨Z551,Z4134,Z7688,Z551⟩,⟨Z1359,Z5138,Z1359,Z1359⟩,⟨Z2211,Z5676,Z2211,Z2211⟩,⟨(R u113 Z2934 113),Z6508,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4290 u20 20),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1494 93),Z5273,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2339 45),Z5907,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3202,Z6676,Z3202,Z3202⟩⟩⟩,⟨⟨⟨Z88,Z3540,(R Z7209 u116 116),Z88⟩,⟨Z1133,Z4516,Z1133,Z1133⟩,⟨(R Z1787 u39 39),Z5441,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2587 49),(R Z6146 u116 116),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u103 (R u72 Z330 72) 103),Z3765,Z7509,(R u103 (R u72 Z330 72) 103)⟩,⟨(R u72 Z1243 72),Z4720,(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨(R u103 Z2020 103),Z5580,(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u103 Z2816 103),Z6386,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R u12 Z575 12),Z4171,(R (R Z7770 u104 104) u116 116),(R u12 Z575 12)⟩,⟨Z1391,Z5163,Z1391,Z1391⟩,⟨Z2238,Z5713,Z2238,Z2238⟩,⟨(R u124 Z2987 124),(R Z6548 u116 116),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z924,Z4332,Z924,Z924⟩,⟨(R u29 Z1510 29),(R Z5313 u20 20),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2395 45),Z5988,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R u64 Z3268 64),(R Z6821 u104 104),(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3594,Z7317,(R u65 Z126 65)⟩,⟨Z1154,Z4551,Z1154,Z1154⟩,⟨Z1824,Z5472,Z1824,Z1824⟩,⟨(R (R Z2653 u20 20) u60 60),Z6196,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨(R u80 (R u72 Z387 72) 80),Z3825,Z7536,(R u80 (R u72 Z387 72) 80)⟩,⟨(R u93 Z1293 93),(R Z5084 u20 20),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R Z2055 u8 8) u39 39),Z5607,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨Z2840,Z6432,Z2840,Z2840⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4210,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u12 Z1419 12),(R Z5206 u20 20),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u124 (R u106 Z2280 106) 124),Z5749,(R u124 (R u106 Z2280 106) 124),(R u124 (R u106 Z2280 106) 124)⟩,⟨(R u124 Z3030 124),Z6586,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z962,Z4376,Z962,Z962⟩,⟨(R u29 Z1557 29),(R Z5341 u20 20),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u80 Z2474 80),Z6020,(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨Z3328,Z6876,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3452,(R Z7009 u104 104),(R u65 Z27 65)⟩,⟨(R Z1037 u116 116),Z4451,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u80 Z1638 80),(R Z5376 u20 20),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2516 113),Z6074,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3649,Z7355,(R u65 Z232 65)⟩,⟨Z1195,Z4606,Z1195,Z1195⟩,⟨(R (R Z1867 u104 104) u116 116),Z5521,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨Z2762,Z6254,Z2762,Z2762⟩⟩,⟨⟨(R u106 Z504 106),Z3880,(R Z7646 u116 116),(R u106 Z504 106)⟩,⟨Z1345,Z5117,Z1345,Z1345⟩,⟨(R u106 Z2184 106),Z5654,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨Z2870,Z6476,Z2870,Z2870⟩⟩,⟨⟨(R u80 Z757 80),(R Z4256 u20 20),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u29 Z1479 29),Z5253,(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u109 Z2322 109),Z5813,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R u124 (R Z3103 u116 116) 124) u128 128),Z6640,(R (R u124 (R Z3103 u116 116) 124) u128 128),(R (R u124 (R Z3103 u116 116) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3496,Z7091,(R u1 Z44 1)⟩,⟨Z1107,Z4495,Z1107,Z1107⟩,⟨Z1735,(R Z5411 u20 20),Z1735,Z1735⟩,⟨(R u113 Z2553 113),Z6120,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u72 Z289 72),Z3733,Z7492,(R u72 Z289 72)⟩,⟨Z1231,Z4696,Z1231,Z1231⟩,⟨Z1950,Z5549,Z1950,Z1950⟩,⟨Z2781,Z6354,Z2781,Z2781⟩⟩,⟨⟨Z558,Z4144,(R (R Z7706 u104 104) u116 116),Z558⟩,⟨Z1368,Z5144,Z1368,Z1368⟩,⟨Z2217,Z5694,Z2217,Z2217⟩,⟨(R (R Z2967 u42 42) u60 60),Z6516,(R (R Z2967 u42 42) u60 60),(R (R Z2967 u42 42) u60 60)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4297 u20 20),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1498 93),Z5283,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2359 109),Z5958,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R Z3208 u128 128),Z6684,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3553,Z7234,(R u1 Z92 1)⟩,⟨Z1138,Z4530,Z1138,Z1138⟩,⟨(R u103 Z1796 103),Z5450,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u49 Z2591 49),Z6154,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u103 (R u72 Z336 72) 103),Z3793,(R Z7516 u116 116),(R u103 (R u72 Z336 72) 103)⟩,⟨(R u72 Z1247 72),(R Z5057 u20 20),(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨(R (R u103 Z2024 103) u104 104),Z5589,(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2820,Z6408,Z2820,Z2820⟩⟩,⟨⟨(R u12 Z585 12),Z4176,(R Z7798 u104 104),(R u12 Z585 12)⟩,⟨Z1400,Z5181,Z1400,Z1400⟩,⟨Z2242,Z5720,Z2242,Z2242⟩,⟨(R u106 Z2991 106),Z6556,(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨Z928,Z4350,Z928,Z928⟩,⟨(R u93 Z1530 93),(R Z5322 u20 20),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u109 Z2411 109),Z5996,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨(R u64 Z3278 64),(R Z6833 u116 116),(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3614,(R Z7324 u104 104),(R u65 Z130 65)⟩,⟨Z1160,Z4565,Z1160,Z1160⟩,⟨Z1828,Z5494,Z1828,Z1828⟩,⟨(R u113 Z2714 113),(R Z6204 u104 104),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u80 (R u72 Z396 72) 80),Z3847,(R Z7541 u104 104),(R u80 (R u72 Z396 72) 80)⟩,⟨Z1310,Z5089,Z1310,Z1310⟩,⟨(R u109 (R u106 Z2116 106) 109),Z5616,(R u109 (R u106 Z2116 106) 109),(R u109 (R u106 Z2116 106) 109)⟩,⟨(R u64 Z2845 64),Z6440,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R Z692 u16 16),Z4215,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u124 Z1443 124),Z5217,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u45 Z2298 45),Z5775,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u124 Z3034 124),Z6596,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z983,Z4388,Z983,Z983⟩,⟨(R u29 Z1567 29),(R Z5350 u20 20),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2492 49),Z6034,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3351,(R Z6911 u116 116),Z3351,Z3351⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3375,Z6946,(R u1 Z6 1)⟩,⟨Z1016,Z4406,Z1016,Z1016⟩,⟨(R u93 Z1582 93),(R Z5359 u20 20),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2505 49),Z6052,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u72 Z173 72),Z3620,(R Z7337 u116 116),(R u72 Z173 72)⟩,⟨Z1170,Z4575,Z1170,Z1170⟩,⟨Z1833,Z5501,Z1833,Z1833⟩,⟨Z2736,Z6216,Z2736,Z2736⟩⟩,⟨⟨(R u65 Z446 65),Z3855,(R Z7553 u116 116),(R u65 Z446 65)⟩,⟨Z1322,Z5096,Z1322,Z1322⟩,⟨(R u106 Z2171 106),Z5624,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z2850,Z6454,Z2850,Z2850⟩⟩,⟨⟨(R u80 Z708 80),Z4235,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u124 Z1452 124),Z5230,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u45 Z2306 45),Z5782,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3043,(R Z6610 u104 104),Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3460,Z7054,(R u65 Z32 65)⟩,⟨Z1042,Z4462,Z1042,Z1042⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5384 u20 20),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2522,Z6086,Z2522,Z2522⟩⟩,⟨⟨Z266,Z3679,(R (R Z7371 u104 104) u116 116),Z266⟩,⟨Z1201,Z4674,Z1201,Z1201⟩,⟨(R u109 Z1905 109),Z5528,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2770,(R Z6264 u104 104),Z2770,Z2770⟩⟩,⟨⟨(R u12 Z518 12),Z3886,(R (R Z7661 u104 104) u116 116),(R u12 Z518 12)⟩,⟨Z1352,Z5127,Z1352,Z1352⟩,⟨Z2189,Z5662,Z2189,Z2189⟩,⟨(R (R (R Z2891 u104 104) u116 116) u128 128),Z6488,(R (R (R Z2891 u104 104) u116 116) u128 128),(R (R (R Z2891 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R Z4270 u20 20),(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u93 Z1487 93),Z5259,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2328 109),Z5858,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6658 u116 116),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3505,Z7165,(R u65 Z65 65)⟩,⟨Z1117,Z4506,Z1117,Z1117⟩,⟨(R u106 Z1752 106),Z5426,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2558 113),Z6132,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z314,Z3756,Z7501,Z314⟩,⟨Z1236,Z4707,Z1236,Z1236⟩,⟨(R Z1972 u104 104),Z5557,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2786,(R Z6370 u104 104),Z2786,Z2786⟩⟩,⟨⟨(R Z563 u76 76),Z4150,Z7734,(R Z563 u76 76)⟩,⟨Z1380,Z5152,Z1380,Z1380⟩,⟨Z2225,Z5701,Z2225,Z2225⟩,⟨(R u124 Z2976 124),Z6534,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R Z906 u20 20),(R Z4310 u20 20),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R u29 Z1503 29),Z5302,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2364 109),Z5968,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R Z3258 u128 128),Z6766,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3572,Z7310,(R u1 Z103 1)⟩,⟨Z1144,Z4538,Z1144,Z1144⟩,⟨Z1815,Z5462,Z1815,Z1815⟩,⟨(R u113 Z2616 113),Z6178,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u103 Z344 103),Z3800,Z7527,(R u103 Z344 103)⟩,⟨(R u29 Z1261 29),Z5069,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R u103 Z2029 103),Z5597,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2828,(R Z6418 u104 104),Z2828,Z2828⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z4187,Z7844,(R (R u12 Z590 12) u16 16)⟩,⟨Z1409,Z5188,Z1409,Z1409⟩,⟨(R u106 Z2269 106),Z5739,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3018,(R Z6570 u104 104),Z3018,Z3018⟩⟩,⟨⟨Z934,Z4362,Z934,Z934⟩,⟨(R u93 Z1535 93),(R Z5330 u20 20),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z6006 u116 116),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3317,(R Z6848 u104 104),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3388,Z6950,(R u65 Z19 65)⟩,⟨Z1021,Z4419,Z1021,Z1021⟩,⟨(R u93 Z1592 93),(R Z5364 u20 20),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2509 113),Z6060,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z183,Z3637,(R Z7345 u104 104),Z183⟩,⟨Z1179,Z4584,Z1179,Z1179⟩,⟨Z1837,Z5508,Z1837,Z1837⟩,⟨Z2750,Z6228,Z2750,Z2750⟩⟩,⟨⟨(R u12 Z460 12),Z3868,(R Z7570 u104 104),(R u12 Z460 12)⟩,⟨Z1329,Z5101,Z1329,Z1329⟩,⟨(R u106 Z2177 106),Z5642,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u64 Z2854 64),(R Z6462 u104 104),(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨Z724,Z4246,Z724,Z724⟩,⟨(R u29 Z1469 29),Z5238,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2315 109),Z5803,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 Z3082 124),(R Z6620 u104 104),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3465,Z7084,(R u1 Z37 1)⟩,⟨(R u93 Z1077 93),Z4467,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5389 u20 20),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2526 49),Z6094,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u72 Z276 72),Z3694,Z7378,(R u72 Z276 72)⟩,⟨Z1216,Z4680,Z1216,Z1216⟩,⟨Z1936,Z5536,Z1936,Z1936⟩,⟨Z2774,Z6274,Z2774,Z2774⟩⟩,⟨⟨Z531,Z4123,(R Z7673 u116 116),Z531⟩,⟨Z1356,Z5134,Z1356,Z1356⟩,⟨Z2206,Z5671,Z2206,Z2206⟩,⟨(R u113 Z2921 113),Z6500,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u80 (R u72 Z818 72) 80),(R Z4277 u20 20),(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨(R u93 Z1491 93),Z5266,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2333 45),Z5865,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u64 Z3169 64),(R Z6666 u116 116),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3531,Z7203,(R u65 Z69 65)⟩,⟨Z1121,Z4511,Z1121,Z1121⟩,⟨Z1761,Z5434,Z1761,Z1761⟩,⟨(R u49 Z2577 49),(R Z6140 u104 104),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3762,Z7505,(R (R Z323 u8 8) u39 39)⟩,⟨Z1240,Z4716,Z1240,Z1240⟩,⟨(R Z1976 u104 104),Z5576,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2805,(R Z6378 u116 116),Z2805,Z2805⟩⟩,⟨⟨(R u12 Z569 12),Z4156,(R Z7748 u116 116),(R u12 Z569 12)⟩,⟨Z1386,Z5159,Z1386,Z1386⟩,⟨Z2235,Z5708,Z2235,Z2235⟩,⟨(R u124 (R u106 Z2984 106) 124),Z6542,(R u124 (R u106 Z2984 106) 124),(R u124 (R u106 Z2984 106) 124)⟩⟩,⟨⟨Z921,Z4326,Z921,Z921⟩,⟨(R u29 Z1507 29),Z5308,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2385 45),Z5982,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3263,Z6809,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3579,(R Z7314 u116 116),(R u65 Z117 65)⟩,⟨Z1148,Z4547,Z1148,Z1148⟩,⟨Z1821,Z5468,Z1821,Z1821⟩,⟨(R (R Z2650 u20 20) u60 60),Z6188,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨(R u72 Z382 72),Z3818,(R Z7533 u116 116),(R u72 Z382 72)⟩,⟨(R u93 Z1286 93),(R Z5078 u20 20),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2047,Z5603,Z2047,Z2047⟩,⟨(R u103 Z2832 103),(R Z6426 u116 116),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4199,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1413,(R Z5198 u20 20),Z1413,Z1413⟩,⟨(R u124 Z2274 124),Z5745,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u124 Z3026 124),(R Z6580 u116 116),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R Z958 u20 20),Z4367,(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R u29 Z1554 29),(R Z5336 u20 20),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u64 Z2447 64),Z6014,(R u64 Z2447 64),(R u64 Z2447 64)⟩,⟨Z3325,(R (R Z6857 u104 104) u116 116),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3434,Z6987,(R u65 Z24 65)⟩,⟨Z1029,Z4446,Z1029,Z1029⟩,⟨Z1606,(R Z5371 u20 20),Z1606,Z1606⟩,⟨(R u113 Z2513 113),Z6068,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3644,Z7350,(R u1 Z195 1)⟩,⟨Z1190,Z4602,Z1190,Z1190⟩,⟨Z1853,Z5517,Z1853,Z1853⟩,⟨Z2756,Z6246,Z2756,Z2756⟩⟩,⟨⟨(R u106 Z495 106),Z3876,Z7638,(R u106 Z495 106)⟩,⟨Z1336,Z5113,Z1336,Z1336⟩,⟨(R u106 Z2181 106),Z5648,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u64 Z2858 64),(R Z6470 u116 116),(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R Z748 u16 16),Z4251,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1476 29),Z5246,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2319 109),Z5809,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R (R u124 (R Z3100 u116 116) 124) u128 128),Z6634,(R (R u124 (R Z3100 u116 116) 124) u128 128),(R (R u124 (R Z3100 u116 116) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3491,Z7088,(R u1 Z41 1)⟩,⟨Z1095,Z4479,Z1095,Z1095⟩,⟨Z1712,(R Z5407 u20 20),Z1712,Z1712⟩,⟨(R u49 Z2530 49),Z6114,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u72 Z286 72),Z3722,Z7390,(R u72 Z286 72)⟩,⟨Z1228,Z4691,Z1228,Z1228⟩,⟨Z1945,Z5541,Z1945,Z1945⟩,⟨Z2778,Z6284,Z2778,Z2778⟩⟩,⟨⟨Z555,Z4136,(R Z7691 u116 116),Z555⟩,⟨Z1360,Z5139,Z1360,Z1360⟩,⟨Z2212,Z5678,Z2212,Z2212⟩,⟨Z2942,(R Z6510 u116 116),Z2942,Z2942⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4292 u20 20),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1495 93),Z5275,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 (R u106 Z2356 106) 109),Z5935,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨(R Z3205 u128 128),Z6678,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3542,Z7227,(R u1 Z89 1)⟩,⟨Z1134,Z4518,Z1134,Z1134⟩,⟨(R Z1788 u39 39),Z5442,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2588 49),(R Z6148 u116 116),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u103 (R u72 Z333 72) 103),Z3767,Z7513,(R u103 (R u72 Z333 72) 103)⟩,⟨(R u72 Z1244 72),Z4730,(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R u103 Z2021 103),Z5582,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2817,Z6390,Z2817,Z2817⟩⟩,⟨⟨(R u12 Z579 12),Z4172,(R Z7776 u116 116),(R u12 Z579 12)⟩,⟨Z1394,Z5164,Z1394,Z1394⟩,⟨Z2239,Z5715,Z2239,Z2239⟩,⟨(R u124 (R u106 Z2988 106) 124),Z6550,(R u124 (R u106 Z2988 106) 124),(R u124 (R u106 Z2988 106) 124)⟩⟩,⟨⟨Z925,Z4334,Z925,Z925⟩,⟨(R u93 Z1527 93),(R Z5317 u20 20),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2398 45),Z5990,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u64 Z3272 64),(R Z6823 u116 116),(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3595,Z7318,(R u65 Z127 65)⟩,⟨Z1155,Z4552,Z1155,Z1155⟩,⟨Z1825,Z5476,Z1825,Z1825⟩,⟨(R (R Z2654 u20 20) u60 60),Z6198,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨(R u80 (R u72 Z390 72) 80),Z3830,Z7537,(R u80 (R u72 Z390 72) 80)⟩,⟨Z1304,(R Z5086 u20 20),Z1304,Z1304⟩,⟨Z2083,Z5608,Z2083,Z2083⟩,⟨Z2841,Z6434,Z2841,Z2841⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4211,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u12 Z1425 12),(R Z5207 u20 20),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u124 (R u106 Z2282 106) 124),Z5752,(R u124 (R u106 Z2282 106) 124),(R u124 (R u106 Z2282 106) 124)⟩,⟨(R u124 Z3031 124),Z6588,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z967,Z4378,Z967,Z967⟩,⟨(R u29 Z1564 29),(R Z5342 u20 20),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R (R Z2482 u104 104) u128 128),Z6022,(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,⟨Z3333,Z6887,Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3454,(R (R Z7010 u104 104) u116 116),(R u65 Z28 65)⟩,⟨(R Z1038 u116 116),Z4452,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u80 Z1640 80),(R Z5377 u20 20),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u113 Z2517 113),(R Z6078 u116 116),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z244,Z3651,Z7357,Z244⟩,⟨Z1196,Z4614,Z1196,Z1196⟩,⟨(R Z1868 u116 116),Z5522,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2763,Z6256,Z2763,Z2763⟩⟩,⟨⟨(R Z506 u76 76),Z3881,(R Z7652 u104 104),(R Z506 u76 76)⟩,⟨Z1347,Z5122,Z1347,Z1347⟩,⟨(R u106 Z2185 106),Z5657,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R (R (R Z2887 u104 104) u116 116) u128 128),Z6480,(R (R (R Z2887 u104 104) u116 116) u128 128),(R (R (R Z2887 u104 104) u116 116) u128 128)⟩⟩,⟨⟨Z776,(R Z4258 u20 20),Z776,Z776⟩,⟨(R u29 Z1483 29),Z5254,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2323 109),Z5816,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R (R u124 (R Z3104 u116 116) 124) u128 128),Z6644,(R (R u124 (R Z3104 u116 116) 124) u128 128),(R (R u124 (R Z3104 u116 116) 124) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3498,Z7092,(R u1 Z45 1)⟩,⟨Z1108,Z4496,Z1108,Z1108⟩,⟨(R Z1736 u42 42),(R Z5413 u20 20),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2554 113),Z6122,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z290,Z3735,(R Z7493 u104 104),Z290⟩,⟨Z1232,Z4702,Z1232,Z1232⟩,⟨Z1956,Z5550,Z1956,Z1956⟩,⟨Z2782,Z6358,Z2782,Z2782⟩⟩,⟨⟨(R Z559 u76 76),Z4146,(R Z7707 u104 104),(R Z559 u76 76)⟩,⟨Z1369,Z5146,Z1369,Z1369⟩,⟨Z2219,Z5696,Z2219,Z2219⟩,⟨(R (R Z2970 u42 42) u60 60),Z6518,(R (R Z2970 u42 42) u60 60),(R (R Z2970 u42 42) u60 60)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4298 u20 20),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1499 93),Z5284,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 (R u106 Z2360 106) 109),Z5960,(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨Z3209,Z6692,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3563,Z7285,(R u1 Z99 1)⟩,⟨Z1139,Z4531,Z1139,Z1139⟩,⟨(R u103 Z1797 103),Z5453,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2612 113),Z6156,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z340,Z3794,Z7522,Z340⟩,⟨Z1249,Z5058,Z1249,Z1249⟩,⟨(R (R u103 Z2025 103) u104 104),Z5592,(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨(R u103 Z2821 103),Z6410,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4182,(R (R Z7803 u104 104) u116 116),(R (R u12 Z586 12) u16 16)⟩,⟨Z1402,Z5182,Z1402,Z1402⟩,⟨(R u12 Z2249 12),Z5721,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u106 Z2992 106),Z6558,(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨Z930,Z4351,Z930,Z930⟩,⟨(R u93 Z1531 93),(R Z5323 u20 20),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z5998 u104 104),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨(R u64 Z3279 64),Z6834,(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩⟩,⟨⟨⟨Z139,Z3615,Z7327,Z139⟩,⟨Z1164,Z4568,Z1164,Z1164⟩,⟨Z1829,Z5495,Z1829,Z1829⟩,⟨(R u113 Z2719 113),Z6208,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R u72 Z402 72) u104 104),Z3848,(R Z7542 u104 104),(R (R u72 Z402 72) u104 104)⟩,⟨Z1311,Z5090,Z1311,Z1311⟩,⟨(R u109 Z2121 109),Z5619,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2846,Z6442,Z2846,Z2846⟩⟩,⟨⟨(R Z693 u16 16),Z4216,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1444,Z5218,Z1444,Z1444⟩,⟨(R u45 Z2299 45),Z5777,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 Z3035 124),(R Z6602 u104 104),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z984,Z4399,Z984,Z984⟩,⟨(R u29 Z1568 29),(R Z5351 u20 20),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2496 49),Z6036,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3352,Z6918,Z3352,Z3352⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40491 ok40491)
