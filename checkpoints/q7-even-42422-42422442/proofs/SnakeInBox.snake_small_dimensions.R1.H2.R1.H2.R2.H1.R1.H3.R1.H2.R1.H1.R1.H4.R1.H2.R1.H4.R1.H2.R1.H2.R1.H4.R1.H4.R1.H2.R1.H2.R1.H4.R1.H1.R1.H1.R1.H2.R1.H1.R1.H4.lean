import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s31528 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342661) (lf 57349) (lf 57349)) (node (lf 100617059360903) (lf 810727105817378832) (lf 100617059360903) (lf 100617059360903)) (node (lf 117111478853765) (lf 9372026965513663807564) (lf 117111478853765) (lf 117111478853765)) (lf 66527500509225)) (node (node (lf 10134610055) (lf 3359103) (lf 10134610055) (lf 10134610055)) (node (lf 129753983303844) (lf 116559910174766) (lf 129753983303844) (lf 129753983303844)) (node (lf 112713499443340) (lf 9076861010750892507148) (lf 112713499443340) (lf 112713499443340)) (lf 16175194287)) (node (node (lf 9731956871) (lf 15033172035) (lf 9731956871) (lf 9731956871)) (node (lf 64324987297813) (lf 7379454321087469649950) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804116164759) (lf 972878680488017976) (lf 135804116164759) (lf 135804116164759)) (lf 135805189939383)) (node (node (lf 118209782210711) (lf 954873085252239432) (lf 118209782210711) (lf 118209782210711)) (node (lf 101717107974313) (lf 7822338313941447966760) (lf 101717107974313) (lf 101717107974313)) (lf 17248821465) (lf 3293449))) (node (node (node (lf 1335429) (lf 3490135) (lf 1335429) (lf 1335429)) (node (lf 7046766631) (lf 954842293893496848) (lf 7046766631) (lf 7046766631)) (node (lf 40136939708425) (lf 5239505895649074839560) (lf 40136939708425) (lf 40136939708425)) (lf 1049465172316979368)) (node (node (lf 110512261111941) (lf 878297594512916496) (lf 110512261111941) (lf 110512261111941)) (node (lf 855780147877691534) (lf 109963377180726) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 62127843418129) (lf 1153022669743390742) (lf 62127843418129) (lf 62127843418129)) (lf 13577312605488510992464)) (node (node (lf 44531361898505) (lf 810734798842003486) (lf 44531361898505) (lf 44531361898505)) (node (lf 1098979476296319140) (lf 8855220868584682405918) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 12691900407449987498068) (lf 1071964470836330564) (lf 12691900407449987498068) (lf 12691900407449987498068)) (lf 13872496543863466033208)) (node (node (lf 14966579351) (lf 1008922871206674499) (lf 14966579351) (lf 14966579351)) (node (lf 12752142506) (lf 963864886311043116) (lf 12752142506) (lf 12752142506)) (lf 1892515) (lf 3211543))) (node (node (node (lf 4630585349) (lf 3490145) (lf 4630585349) (lf 4630585349)) (node (lf 101716168335497) (lf 10604183582) (lf 101716168335497) (lf 101716168335497)) (node (lf 57730333745161) (lf 8560117987306438590472) (lf 57730333745161) (lf 57730333745161)) (lf 132507057873069)) (node (node (lf 909820592747806859) (lf 11275624488) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 4362444841) (lf 112163608428616) (lf 4362444841) (lf 4362444841)) (node (lf 64327403610181) (lf 882795692287361060) (lf 64327403610181) (lf 64327403610181)) (lf 16577880243)) (node (node (lf 12013707411) (lf 900827139132686376) (lf 12013707411) (lf 12013707411)) (node (lf 105015777091735) (lf 8855401012569777553438) (lf 105015777091735) (lf 105015777091735)) (node (lf 1827027) (lf 1062968266563715152) (lf 1827027) (lf 1827027)) (lf 141304358953183)) (node (node (lf 352291) (lf 109960827043856) (lf 352291) (lf 352291)) (node (lf 12953575599) (lf 8855401021365870575662) (lf 12953575599) (lf 12953575599)) (lf 6778560549) (lf 3309863))) (node (node (node (lf 13221798021) (lf 3342703) (lf 13221798021) (lf 13221798021)) (node (lf 11745468587) (lf 98967589650476) (lf 11745468587) (lf 11745468587)) (node (lf 13758980235) (lf 1152999579327774732) (lf 13758980235) (lf 13758980235)) (lf 69826572574827)) (node (node (lf 112711552868493) (lf 12886237248) (lf 112711552868493) (lf 112711552868493)) (node (lf 3691421747) (lf 14228062292) (lf 3691421747) (lf 3691421747)) (node (lf 1098995421161226388) (lf 8560118003799113007142) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 66528440377399)) (node (node (lf 117110136283269) (lf 900827139535339566) (lf 117110136283269) (lf 117110136283269)) (node (lf 9076653869361651826838) (lf 7895990182247599030312) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 17114603743) (lf 9076861052532334362712) (lf 17114603743) (lf 17114603743)) (lf 1157564758318907584)) (node (node (lf 99517413499013) (lf 7895963147455695224848) (lf 99517413499013) (lf 99517413499013)) (node (lf 140750441922744) (lf 7896161332227578953792) (lf 140750441922744) (lf 140750441922744)) (lf 7986864231) (lf 3309881)))) (node (node (node (node (lf 548869) (lf 3260743) (lf 548869) (lf 548869)) (node (lf 6715398561535624495238) (lf 8855301925681393827856) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8412634141899923931268) (lf 1080981566367072342) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 108807751456828358694338600)) (node (node (lf 1122313) (lf 3506559) (lf 1122313) (lf 1122313)) (node (lf 129753983254668) (lf 11677925422) (lf 129753983254668) (lf 129753983254668)) (node (lf 16040845455) (lf 1153022669206519822) (lf 16040845455) (lf 16040845455)) (lf 17114718439)) (node (node (lf 96217938911371) (lf 16107724912) (lf 96217938911371) (lf 96217938911371)) (node (lf 93091568025198314593222676) (lf 9371702681051725103134) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 9076798002144061571222) (lf 8560262128882793775160) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 1112522164304265398)) (node (node (lf 963870386419851410) (lf 109964249989192) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 101717040857256) (lf 1080956277599633448) (lf 101717040857256) (lf 101717040857256)) (lf 942181) (lf 3244301))) (node (node (node (lf 1335431) (lf 3293529) (lf 1335431) (lf 1335431)) (node (lf 3825541157) (lf 92369580261406) (lf 3825541157) (lf 3825541157)) (node (lf 57730333745223) (lf 639585919246123016) (lf 57730333745223) (lf 57730333745223)) (lf 7449976939)) (node (node (lf 7379454313395251101828) (lf 900827137522073616) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1071961176664227982) (lf 123157516910646) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 12396716465226405969936) (lf 1153056754604359702) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 141303419347177)) (node (node (lf 5435957261) (lf 900827138461597726) (lf 5435957261) (lf 5435957261)) (node (lf 1499191) (lf 7084369466302363254814) (lf 1499191) (lf 1499191)) (node (lf 119311441764553) (lf 8781623064364780814404) (lf 119311441764553) (lf 119311441764553)) (lf 17248985325)) (node (node (lf 1302673) (lf 116556286296131) (lf 1302673) (lf 1302673)) (node (lf 1564735) (lf 9372026947921477763116) (lf 1564735) (lf 1564735)) (lf 1990851) (lf 3408159))) (node (node (node (lf 2483200005) (lf 3309923) (lf 2483200005) (lf 2483200005)) (node (lf 128105521160357) (lf 98967321215016) (lf 128105521160357) (lf 128105521160357)) (node (lf 128107668906121) (lf 7969876220142187741192) (lf 128107668906121) (lf 128107668906121)) (lf 16175177957)) (node (node (lf 9887797105876965343236) (lf 11543273516) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 7583834157) (lf 131954818023496) (lf 7583834157) (lf 7583834157)) (node (lf 102762974726248130400632900) (lf 972867685371740196) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 66528305913909)) (node (node (lf 945853788350218387) (lf 878301994438541356) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 135802102669463) (lf 9371954882630858309662) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510321749) (lf 140751984590928) (lf 6510321749) (lf 6510321749)) (lf 1153061708849987774)) (node (node (lf 1466531) (lf 123154966773776) (lf 1466531) (lf 1466531)) (node (lf 12819292319) (lf 7527172400960118521908) (lf 12819292319) (lf 12819292319)) (lf 15638241477) (lf 3391789))) (node (node (node (lf 1543577607) (lf 3342709) (lf 1543577607) (lf 1543577607)) (node (lf 15772016811) (lf 112161729380396) (lf 15772016811) (lf 15772016811)) (node (lf 59928820162629) (lf 1153022669072302092) (lf 59928820162629) (lf 59928820162629)) (lf 110621361578709332567834670)) (node (node (lf 7527046280383705464964) (lf 13423108168) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12148170899) (lf 14362280022) (lf 12148170899) (lf 12148170899)) (node (lf 48934106488855) (lf 7969876236634862157862) (lf 48934106488855) (lf 48934106488855)) (lf 66528440148023)) (node (node (lf 47830836371475) (lf 918833285130903604) (lf 47830836371475) (lf 47830836371475)) (node (lf 66524279136309) (lf 7379508369780556333096) (lf 66524279136309) (lf 66524279136309)) (node (lf 2089183) (lf 9076897092324469669996) (lf 2089183) (lf 2089183)) (lf 3227907)) (node (node (lf 8412526040113556504708) (lf 7379472327789397770256) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 680003) (lf 1008911877701107776) (lf 680003) (lf 680003)) (lf 7986798631) (lf 3350935)))) (node (node (node (node (lf 155659) (lf 3539277) (lf 155659) (lf 155659)) (node (lf 8486322024707295297670) (lf 8855337954478412857360) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12027664485213765386246) (lf 107756837699611) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 132506789404841)) (node (node (lf 79791760605864921497911300) (lf 10939924496) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 7449468943) (lf 109963242962996) (lf 7449468943) (lf 7449468943)) (node (lf 130856783528078) (lf 140747018469390) (lf 130856783528078) (lf 130856783528078)) (lf 9372026984762366017710)) (node (node (lf 10671480967) (lf 1597560) (lf 10671480967) (lf 10671480967)) (node (lf 99517816152213) (lf 7895981169550786134046) (lf 99517816152213) (lf 99517816152213)) (node (lf 1777753) (lf 1153056756886061112) (lf 1777753) (lf 1777753)) (lf 66528440393785)) (node (node (lf 1220749) (lf 954875284275494988) (lf 1220749) (lf 1220749)) (node (lf 499739) (lf 9371729710346070769708) (lf 499739) (lf 499739)) (lf 1892581) (lf 3244303))) (node (node (node (lf 1597579) (lf 3440987) (lf 1597579) (lf 1597579)) (node (lf 57728185999397) (lf 100066161770526) (lf 57728185999397) (lf 57728185999397)) (node (lf 57729796874309) (lf 1153011673687425032) (lf 57729796874309) (lf 57729796874309)) (lf 16040943819)) (node (node (lf 1138699) (lf 1080953530431176720) (lf 1138699) (lf 1138699)) (node (lf 3154485265) (lf 109964048269376) (lf 3154485265) (lf 3154485265)) (node (lf 16309199059) (lf 8560036937906308562980) (lf 16309199059) (lf 16309199059)) (lf 140753663541480)) (node (node (lf 9731956877) (lf 963877533244899358) (lf 9731956877) (lf 9731956877)) (node (lf 65424767508519) (lf 7527136360068471586846) (lf 65424767508519) (lf 65424767508519)) (node (lf 119311374647496) (lf 127550328799302) (lf 119311374647496) (lf 119311374647496)) (lf 2097388)) (node (node (lf 15101075615) (lf 1144046259834699888) (lf 15101075615) (lf 15101075615)) (node (lf 8523358271) (lf 8264961095818015064110) (lf 8523358271) (lf 8523358271)) (lf 7315726437) (lf 3178789))) (node (node (node (lf 10000343173) (lf 3309929) (lf 10000343173) (lf 10000343173)) (node (lf 1044936279962468516) (lf 112161460944936) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1044953874296242312) (lf 972852292208951304) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 16175177901)) (node (node (lf 112709673787531) (lf 11677491246) (lf 112709673787531) (lf 112709673787531)) (node (lf 7583637521) (lf 117661435084876) (lf 7583637521) (lf 7583637521)) (node (lf 117112149942421) (lf 1098968476817162276) (lf 117112149942421) (lf 117112149942421)) (lf 16443662517)) (node (node (lf 1243039680132456466) (lf 954857684640227372) (lf 1243039680132456466) (lf 1243039680132456466)) (node (lf 105015642742935) (lf 7084324435803647606824) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510338135) (lf 1071986461069115472) (lf 6510338135) (lf 6510338135)) (lf 17249067233)) (node (node (lf 55528894275589) (lf 6420178585559972954128) (lf 55528894275589) (lf 55528894275589)) (node (lf 17114325151) (lf 8265006136212335362102) (lf 17114325151) (lf 17114325151)) (lf 15906676901) (lf 3195187))) (node (node (node (lf 2617368583) (lf 3342711) (lf 2617368583) (lf 2617368583)) (node (lf 7315234853) (lf 131952938975276) (lf 7315234853) (lf 7315234853)) (node (lf 100344827939109294114947140) (lf 972854491232124940) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 140203907735787)) (node (node (lf 25840603750411) (lf 13690830915) (lf 25840603750411) (lf 25840603750411)) (node (lf 16308920467) (lf 139653010145376) (lf 16308920467) (lf 16308920467)) (node (lf 103367511432038939215151174) (lf 1062940778772955174) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 113039213253971786519593046)) (node (node (lf 10256777044239291965458) (lf 918841539252813888) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 35737953542185) (lf 819747499211669544) (lf 35737953542185) (lf 35737953542185)) (lf 53332690018385) (lf 3449251)) (node (node (lf 88859811120682653817520134) (lf 6715398548333900709904) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1613893) (lf 9371864833728054919240) (lf 1613893) (lf 1613893)) (lf 15638257831) (lf 3506497)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375445) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 22542605918217) (lf 7896125277042280857616) (lf 22542605918217) (lf 22542605918217)) (node (lf 1646665) (lf 140750642249755) (lf 1646665) (lf 1646665)) (lf 128108474212521)) (node (node (lf 92918464454791) (lf 878288798419763216) (lf 92918464454791) (lf 92918464454791)) (node (lf 131403384971407) (lf 131953475846196) (lf 131403384971407) (lf 131403384971407)) (node (lf 62127843418185) (lf 972858889278717972) (lf 62127843418185) (lf 62127843418185)) (lf 7584211049)) (node (node (lf 1187857) (lf 774706001822973982) (lf 1187857) (lf 1187857)) (node (lf 134702591025317) (lf 7379481342685233922078) (lf 134702591025317) (lf 134702591025317)) (node (lf 66526963769431) (lf 140750642266180) (lf 66526963769431) (lf 66526963769431)) (lf 66528306077785)) (node (node (lf 10551960982613777399830) (lf 112158239719491) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 94905178124558540946620442) (lf 7527172396562072010796) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 1876131) (lf 3195157))) (node (node (node (lf 1089541) (lf 3375457) (lf 1089541) (lf 1089541)) (node (lf 7046766601) (lf 116558836432926) (lf 7046766601) (lf 7046766601)) (node (lf 57729259970569) (lf 8560036922513145774088) (lf 57729259970569) (lf 57729259970569)) (lf 62129722712141)) (node (node (lf 11476770955) (lf 10940039198) (lf 11476770955) (lf 11476770955)) (node (lf 7583686697) (lf 123158187999296) (lf 7583686697) (lf 7583686697)) (node (lf 16309182611) (lf 8560118002699601379364) (lf 16309182611) (lf 16309182611)) (lf 16577896691)) (node (node (lf 1204243) (lf 1144021518340046878) (lf 1204243) (lf 1204243)) (node (lf 93696104730989123407855638) (lf 8855355976573503766558) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 761939) (lf 1044953867785797702) (lf 761939) (lf 761939)) (lf 14093884496544902398014)) (node (node (lf 123158188507280) (lf 95667175669776) (lf 123158188507280) (lf 123158188507280)) (node (lf 4228243487) (lf 9371810776238875213870) (lf 4228243487) (lf 4228243487)) (lf 7852630117) (lf 3162407))) (node (node (node (lf 11074117765) (lf 3162479) (lf 11074117765) (lf 11074117765)) (node (lf 1044936279962452104) (lf 131952670539816) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 7181279307) (lf 8560262102494514708488) (lf 7181279307) (lf 7181279307)) (lf 130307497500845)) (node (node (lf 95117487743109) (lf 12214255651) (lf 95117487743109) (lf 95117487743109)) (node (lf 11216124825265393434640) (lf 139651667968076) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 134704470204565) (lf 1153040262869221412) (lf 134704470204565) (lf 134704470204565)) (lf 16443416757)) (node (node (lf 117110136283283) (lf 94568939716652) (lf 117110136283283) (lf 117110136283283)) (node (lf 7010591510958326464662) (lf 9371720700947792756776) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6376054815) (lf 8707908156658962727000) (lf 6376054815) (lf 6376054815)) (lf 141304358772929)) (node (node (lf 95119098552453) (lf 6346436645261274316816) (lf 95119098552453) (lf 95119098552453)) (node (lf 1441187619047702584) (lf 9371954895824997842998) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 1892455) (lf 3408183))) (node (node (node (lf 4765048839) (lf 3539321) (lf 4765048839) (lf 4765048839)) (node (lf 130303739125925) (lf 100067235512366) (lf 130303739125925) (lf 130303739125925)) (node (lf 130305886871749) (lf 1071933684510752780) (lf 130305886871749) (lf 130305886871749)) (lf 16175194343)) (node (node (lf 9961448981879765196806) (lf 14362632278) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 64325255864371) (lf 6346436652957855711262) (lf 64325255864371) (lf 64325255864371)) (node (lf 119311441748119) (lf 9076861025044543668262) (lf 119311441748119) (lf 119311441748119)) (lf 135805995245751)) (node (node (lf 118208171532435) (lf 1144021520621748288) (lf 118208171532435) (lf 118208171532435)) (node (lf 11511056563710617616424) (lf 9371810772940340330536) (lf 11511056563710617616424) (lf 11511056563710617616424)) (lf 1585320401457348688) (lf 3178761)) (node (node (lf 127005338443943) (lf 8855220860888101011472) (lf 127005338443943) (lf 127005338443943)) (node (lf 97926681115941660810297348) (lf 8265105227498765598796) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1108016365787996326) (lf 3195205))))) (node (node (node (node (node (lf 90117) (lf 3162439) (lf 90117) (lf 90117)) (node (lf 127005875364007) (lf 7379517363785671557136) (lf 127005875364007) (lf 127005875364007)) (node (lf 125907571875973) (lf 9372026969911710318676) (lf 125907571875973) (lf 125907571875973)) (lf 108807751488355205487820872)) (node (node (lf 11208351879) (lf 3383707) (lf 11208351879) (lf 11208351879)) (node (lf 1062944631225090188) (lf 117659421818926) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 129756131049612) (lf 738668409583337486) (lf 129756131049612) (lf 129756131049612)) (lf 17114718443)) (node (node (lf 96217938927759) (lf 15033983072) (lf 96217938927759) (lf 96217938927759)) (node (lf 93089501971846011145191444) (lf 7527028273677414498334) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 135804653068439) (lf 1044936275599687736) (lf 135804653068439) (lf 135804653068439)) (lf 1144050111280365782)) (node (node (lf 118209782145159) (lf 963880284506996808) (lf 118209782145159) (lf 118209782145159)) (node (lf 106115288719529) (lf 8855355982071061905448) (lf 106115288719529) (lf 106115288719529)) (lf 140752589668568) (lf 3326217))) (node (node (node (lf 1597573) (lf 3539287) (lf 1597573) (lf 1597573)) (node (lf 31338833174537) (lf 9371900831738748370960) (lf 31338833174537) (lf 31338833174537)) (node (lf 48933703852103) (lf 630578719991365640) (lf 48933703852103) (lf 48933703852103)) (lf 1080992019110232232)) (node (node (lf 110512261177481) (lf 810727102260609040) (lf 110512261177481) (lf 110512261177481)) (node (lf 1071961176664260774) (lf 112162400469046) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 62128917192777) (lf 972859988790345750) (lf 62128917192777) (lf 62128917192777)) (lf 132507192107241)) (node (node (lf 5435957263) (lf 819744752982736926) (lf 5435957263) (lf 5435957263)) (node (lf 1098979476296319124) (lf 9371729702649489375262) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 12691900403601495457864) (lf 140750642348100) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 13872496543862660726840)) (node (node (lf 12819095695) (lf 1080980466318344259) (lf 12819095695) (lf 12819095695)) (node (lf 4362575925) (lf 9371909854331165917228) (lf 4362575925) (lf 4362575925)) (lf 1990891) (lf 3277079))) (node (node (node (lf 1409392645) (lf 3514795) (lf 1409392645) (lf 1409392645)) (node (lf 128105521160359) (lf 139648580960286) (lf 128105521160359) (lf 128105521160359)) (node (lf 128107668906181) (lf 1153022668803866632) (lf 128107668906181) (lf 128107668906181)) (lf 15906726093)) (node (node (lf 1155085) (lf 11274838056) (lf 1155085) (lf 1155085)) (node (lf 3020234769) (lf 116561655005256) (lf 3020234769) (lf 3020234769)) (node (lf 48933972254741) (lf 7969876235535350530084) (lf 48933972254741) (lf 48933972254741)) (lf 16309182643)) (node (node (lf 14161191059) (lf 1144006675268616232) (lf 14161191059) (lf 14161191059)) (node (lf 135802505339063) (lf 963857189729648670) (lf 135802505339063) (lf 135802505339063)) (node (lf 1827019) (lf 1071975465952673872) (lf 1827019) (lf 1827019)) (lf 141304358887615)) (node (node (lf 1351843) (lf 112159850332176) (lf 1351843) (lf 1351843)) (node (lf 12953575583) (lf 8855446057362144362542) (lf 12953575583) (lf 12953575583)) (lf 107598678076773038304034852) (lf 3326247))) (node (node (node (lf 7231862348606289805445) (lf 3457393) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11611234443) (lf 100067101294636) (lf 11611234443) (lf 11611234443)) (node (lf 1925323) (lf 738667310071709708) (lf 1925323) (lf 1925323)) (lf 69826572574823)) (node (node (lf 11610988677) (lf 12885450816) (lf 11610988677) (lf 11610988677)) (node (lf 3557187603) (lf 139652204838996) (lf 3557187603) (lf 3557187603)) (node (lf 1098997070629994644) (lf 9076626837863919976486) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 69827109511271)) (node (node (lf 954862087049461892) (lf 918841538044854318) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 9076653868811560468630) (lf 8264925063722461151272) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827031) (lf 1153056759033544792) (lf 1827031) (lf 1827031)) (lf 3162371)) (node (node (lf 125906229502117) (lf 6420241635954756255760) (lf 125906229502117) (lf 125906229502117)) (node (lf 565315) (lf 954868682172563520) (lf 565315) (lf 565315)) (lf 7449927751) (lf 3391803)))) (node (node (node (node (lf 90119) (lf 3293511) (lf 90119) (lf 90119)) (node (lf 8486322024707362447522) (lf 864770301345923088) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 8412670170696942895236) (lf 9372026971011221946454) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 108807751488355205487591464)) (node (node (lf 22541129293831) (lf 3539327) (lf 22541129293831) (lf 22541129293831)) (node (lf 1433647) (lf 139649654702126) (lf 1433647) (lf 1433647)) (node (lf 15973728458) (lf 972855590743752718) (lf 15973728458) (lf 15973728458)) (lf 140203773452463)) (node (node (lf 10671480971) (lf 983075) (lf 10671480971) (lf 10671480971)) (node (lf 101716973740197) (lf 6420241643651337650206) (lf 101716973740197) (lf 101716973740197)) (node (lf 1108004270019068054) (lf 1153040264211398712) (lf 1108004270019068054) (lf 1108004270019068054)) (lf 1144050110474928310)) (node (node (lf 963870385950048390) (lf 1144024269602144328) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 105565532897448) (lf 9372026945722454507560) (lf 105565532897448) (lf 105565532897448)) (lf 827459) (lf 3293453))) (node (node (node (lf 1597575) (lf 3342681) (lf 1597575) (lf 1597575)) (node (lf 2751766537) (lf 94568603549726) (lf 2751766537) (lf 2751766537)) (node (lf 48933166964745) (lf 1152999579059339272) (lf 48933166964745) (lf 48933166964745)) (lf 16040960235)) (node (node (lf 900812293645844612) (lf 918813493921603600) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 8781505959233624260750) (lf 131953610063926) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12396716473473078722576) (lf 6789149506826970382372) (lf 12396716473473078722576) (lf 12396716473473078722576)) (lf 1153054011731837160)) (node (node (lf 5435957257) (lf 918821190502998046) (lf 5435957257) (lf 5435957257)) (node (lf 31339772796951) (lf 7896026205547059920926) (lf 31339772796951) (lf 31339772796951)) (node (lf 123709622509769) (lf 1153040265016705092) (lf 123709622509769) (lf 123709622509769)) (lf 17181868268)) (node (node (lf 1581215) (lf 1144031966183538774) (lf 1581215) (lf 1581215)) (node (lf 4362592311) (lf 7896017207143898185774) (lf 4362592311) (lf 4362592311)) (lf 1990819) (lf 3440927))) (node (node (node (lf 4630683653) (lf 3457381) (lf 4630683653) (lf 4630683653)) (node (lf 128104447385737) (lf 100066832859176) (lf 128104447385737) (lf 128104447385737)) (node (lf 127557845983428) (lf 8560172030501967134728) (lf 127557845983428) (lf 127557845983428)) (lf 132507057823949)) (node (node (lf 81000834017446539126980612) (lf 13087637548) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7583670289) (lf 13422755912) (lf 7583670289) (lf 7583670289)) (node (lf 102762089264516544363790356) (lf 1044925280483409956) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 13724918087124272316468)) (node (node (lf 1220629) (lf 864785697394393132) (lf 1220629) (lf 1220629)) (node (lf 100617327796375) (lf 1080950780041494558) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510321741) (lf 1062977062656868432) (lf 6510321741) (lf 6510321741)) (lf 1153061708313116862)) (node (node (lf 1351717) (lf 131951059927056) (lf 1351717) (lf 1351717)) (node (lf 17114325175) (lf 918833288083767348) (lf 17114325175) (lf 17114325175)) (lf 15638241445) (lf 3178801))) (node (node (node (lf 2617319431) (lf 3211639) (lf 2617319431) (lf 2617319431)) (node (lf 8633859947400709554314) (lf 116559775957036) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535388872717) (lf 882782498147827724) (lf 44535388872717) (lf 44535388872717)) (lf 13503521126143666995246)) (node (node (lf 1171471) (lf 13422362691) (lf 1171471) (lf 1171471)) (node (lf 16308936883) (lf 139652339056726) (lf 16308936883) (lf 16308936883)) (node (lf 65426915254295) (lf 91264834388006) (lf 65426915254295) (lf 65426915254295)) (lf 69826975260759)) (node (node (lf 47832447049751) (lf 1080962874132160564) (lf 47832447049751) (lf 47832447049751)) (node (lf 35737953558569) (lf 810740299956912168) (lf 35737953558569) (lf 35737953558569)) (node (lf 1826975) (lf 1153056760375722092) (lf 1826975) (lf 1826975)) (lf 3293443)) (node (node (lf 1368103) (lf 7527046280379342618640) (lf 1368103) (lf 1368103)) (node (lf 1614019) (lf 9371954901322555981888) (lf 1614019) (lf 1614019)) (lf 6912794663) (lf 3375425)))) (node (node (node (node (lf 286731) (lf 3178833) (lf 286731) (lf 286731)) (node (lf 1384489) (lf 900799098364952592) (lf 1384489) (lf 1384489)) (node (lf 12027736542807803314182) (lf 107757508788251) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 128108608430249)) (node (node (lf 9740205152082650513412) (lf 9664225296) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 61026049777679) (lf 112162266251316) (lf 61026049777679) (lf 61026049777679)) (node (lf 15973728398) (lf 1153040261392826382) (lf 15973728398) (lf 15973728398)) (lf 1974385)) (node (node (lf 11745222791) (lf 17046986878) (lf 11745222791) (lf 11745222791)) (node (lf 134702322573477) (lf 8264916051025648255006) (lf 134702322573477) (lf 134702322573477)) (node (lf 53332287348821) (lf 107757508804676) (lf 53332287348821) (lf 53332287348821)) (lf 66528440295513)) (node (node (lf 1212556) (lf 1008918473160097859) (lf 1212556) (lf 1212556)) (node (lf 1007677) (lf 7527082324569524437036) (lf 1007677) (lf 1007677)) (lf 1925349) (lf 3326223))) (node (node (node (lf 1335443) (lf 3490139) (lf 1335443) (lf 1335443)) (node (lf 57727112224777) (lf 105563719991326) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535120437257) (lf 6789149491433807593480) (lf 44535120437257) (lf 44535120437257)) (lf 16040943787)) (node (node (lf 1006739467) (lf 1080971122617221136) (lf 1006739467) (lf 1006739467)) (node (lf 7583686701) (lf 112163071557696) (lf 7583686701) (lf 7583686701)) (node (lf 14295916691) (lf 1153012775078117412) (lf 14295916691) (lf 14295916691)) (lf 140753663525096)) (node (node (lf 9731956873) (lf 1080950779504255006) (lf 9731956873) (lf 9731956873)) (node (lf 65424767508503) (lf 864777997927317534) (lf 65424767508503) (lf 65424767508503)) (node (lf 123159866687688) (lf 129749620490310) (lf 123159866687688) (lf 123159866687688)) (lf 1999084)) (node (node (lf 1581201) (lf 86871082516496) (lf 1581201) (lf 1581201)) (node (lf 4228309039) (lf 9371765740242601426990) (lf 4228309039) (lf 4228309039)) (lf 7852597349) (lf 3195173))) (node (node (node (lf 11074084997) (lf 3342697) (lf 11074084997) (lf 11074084997)) (node (lf 1044928033423917192) (lf 116559507521576) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 127557845983368) (lf 1044909887320621064) (lf 127557845983368) (lf 127557845983368)) (lf 132507057627309)) (node (node (lf 11610988683) (lf 13087653934) (lf 11610988683) (lf 11610988683)) (node (lf 7583834129) (lf 123158993305676) (lf 7583834129) (lf 7583834129)) (node (lf 134704738771141) (lf 1107975676206120996) (lf 134704738771141) (lf 134704738771141)) (lf 134706483601589)) (node (node (lf 10182981059645083369476) (lf 1008913530458210348) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 135802505322663) (lf 7527046293573482151976) (lf 135802505322663) (lf 135802505322663)) (node (lf 8523620447) (lf 1108015258624950352) (lf 8523620447) (lf 8523620447)) (lf 17249067201)) (node (node (lf 88255274378863047984037892) (lf 7379409277394614468624) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 9371810785588483047582) (lf 918834387595395126) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 16443547845) (lf 3391797))) (node (node (node (lf 4764852231) (lf 3424633) (lf 4764852231) (lf 4764852231)) (node (lf 7315234829) (lf 11543707692) (lf 7315234829) (lf 7315234829)) (node (lf 100344827885064449117683724) (lf 972854491232206860) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 16175194347)) (node (node (lf 81604190059559036492267526) (lf 13691805772) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 8929043885775664726162) (lf 16107110512) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 103366625961301253300994070) (lf 140748629082150) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 113038991888536552793096246)) (node (node (lf 10256777044238822162438) (lf 1008911880586788928) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 66524816023605) (lf 7896071247040891846696) (lf 66524816023605) (lf 66524816023605)) (lf 12986944728738600517712) (lf 3482023)) (node (node (lf 88859811120685952352403462) (lf 7084333429808762830864) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 46734412161093) (lf 8855401035659521736776) (lf 46734412161093) (lf 46734412161093)) (lf 16577847527) (lf 3522881)))) (node (node (node (node (lf 1106053) (lf 3391829) (lf 1106053) (lf 1106053)) (node (lf 57727112241189) (lf 8855355968876922372112) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535120453701) (lf 140750642700356) (lf 44535120453701) (lf 44535120453701)) (lf 132506789159081)) (node (node (lf 110510650499207) (lf 756694357259911184) (lf 110510650499207) (lf 110510650499207)) (node (lf 105015105872015) (lf 12080578612) (lf 105015105872015) (lf 105015105872015)) (node (lf 44535388905489) (lf 140747421122580) (lf 44535388905489) (lf 44535388905489)) (lf 7584211025)) (node (node (lf 9346855575561) (lf 878296495940796446) (lf 9346855575561) (lf 9346855575561)) (node (lf 134702591025301) (lf 7822203200455068467230) (lf 134702591025301) (lf 134702591025301)) (node (lf 53332287332425) (lf 972885277557784644) (lf 53332287332425) (lf 53332287332425)) (lf 66528306077753)) (node (node (lf 10551960982613777399822) (lf 112163273244748) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1564851) (lf 7822338316140471222316) (lf 1564851) (lf 1564851)) (lf 1925351) (lf 3277077))) (node (node (node (lf 872488965) (lf 3408225) (lf 872488965) (lf 872488965)) (node (lf 89464347826474012186542088) (lf 117658348077086) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 57730333810761) (lf 1153012773199069192) (lf 57730333810761) (lf 57730333810761)) (lf 62129722466349)) (node (node (lf 13624254603) (lf 10603749406) (lf 13624254603) (lf 13624254603)) (node (lf 4362461201) (lf 131954281152576) (lf 4362461201) (lf 4362461201)) (node (lf 8929188018558074372242) (lf 9076626836764408348708) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 16443662547)) (node (node (lf 1543675923) (lf 774711505823563816) (lf 1543675923) (lf 1543675923)) (node (lf 101717107957927) (lf 918821193455861790) (lf 101717107957927) (lf 101717107957927)) (node (lf 761931) (lf 140751984590918) (lf 761931) (lf 761931)) (lf 14093884496544365527102)) (node (node (lf 1335331) (lf 98965710602256) (lf 1335331) (lf 1335331)) (node (lf 8523341871) (lf 7527172397661583638574) (lf 8523341871) (lf 8523341871)) (lf 7315693637) (lf 3211559))) (node (node (node (lf 13221601413) (lf 3244399) (lf 13221601413) (lf 13221601413)) (node (lf 1400875) (lf 11275272232) (lf 1400875) (lf 1400875)) (node (lf 5167996939) (lf 1153040260990173192) (lf 5167996939) (lf 5167996939)) (lf 15906480301)) (node (node (lf 112709673787525) (lf 12215148598) (lf 112709673787525) (lf 112709673787525)) (node (lf 11216124835161132335120) (lf 117661971955796) (lf 11216124835161132335120) (lf 11216124835161132335120)) (node (lf 1098997070630109380) (lf 9076861023945032040484) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 1103514964915290292)) (node (node (lf 12147925125) (lf 107213927415852) (lf 12147925125) (lf 12147925125)) (node (lf 9076653869361651925158) (lf 6715398561528040243240) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8523603999) (lf 8781695132953935151192) (lf 8523603999) (lf 8523603999)) (lf 17248952545)) (node (node (lf 125905692598437) (lf 7084306408210998558736) (lf 125905692598437) (lf 125905692598437)) (node (lf 12953575609) (lf 7822338327135587500096) (lf 12953575609) (lf 12953575609)) (lf 7449944167) (lf 3424567))) (node (node (node (lf 9597689991) (lf 3187075) (lf 9597689991) (lf 9597689991)) (node (lf 130303739125901) (lf 105564793733166) (lf 130303739125901) (lf 130303739125901)) (node (lf 112713566560397) (lf 140746884251660) (lf 112713566560397) (lf 112713566560397)) (lf 132507192058031)) (node (node (lf 96216999387275) (lf 14362001475) (lf 96216999387275) (lf 96216999387275)) (node (lf 31339638464533) (lf 6420223629252828135454) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804653084887) (lf 7969876246530466807864) (lf 135804653084887) (lf 135804653084887)) (lf 140204310323415)) (node (node (lf 118209782145171) (lf 918844288233209928) (lf 118209782145171) (lf 118209782145171)) (node (lf 11511308765289750364200) (lf 7527172394363048755240) (lf 11511308765289750364200) (lf 11511308765289750364200)) (lf 1585320401457315920) (lf 3211529)) (node (node (lf 100616656707719) (lf 9371729694952907980816) (lf 100616656707719) (lf 100616656707719)) (node (lf 97926681115943859833552900) (lf 8855401037858544992332) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 1908841) (lf 3227973))))) (node (node (node (node (node (lf 155653) (lf 3211591) (lf 155653) (lf 155653)) (node (lf 127005338427527) (lf 819734305072136208) (lf 127005338427527) (lf 127005338427527)) (node (lf 117111747289221) (lf 8855446079352376918102) (lf 117111747289221) (lf 117111747289221)) (lf 108807751488355205487820840)) (node (node (lf 11208417415) (lf 3408255) (lf 11208417415) (lf 11208417415)) (node (lf 129753983303820) (lf 123156980039726) (lf 129753983303820) (lf 129753983303820)) (node (lf 129756131000460) (lf 1153012773601722382) (lf 129756131000460) (lf 129756131000460)) (lf 140203773485231)) (node (node (lf 10671497359) (lf 16107462768) (lf 10671497359) (lf 10671497359)) (node (lf 93091568025198314593337364) (lf 8855193846986918133790) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1108007568621101266) (lf 1062950674377605176) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 1144050111280365750)) (node (node (lf 819742003734659206) (lf 1080973874818842696) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 106115288703145) (lf 8855401018067335692328) (lf 106115288703145) (lf 106115288703145)) (lf 843877) (lf 3178765))) (node (node (node (lf 1138823) (lf 3178841) (lf 1138823) (lf 1138823)) (node (lf 57728185999399) (lf 1080943083460100112) (lf 57728185999399) (lf 57728185999399)) (node (lf 57729796874311) (lf 7969624018563054534664) (lf 57729796874311) (lf 57729796874311)) (lf 1080992018976014504)) (node (node (lf 756683911430455428) (lf 878301992559493136) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1071952929991475342) (lf 116560447045686) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 53331750363153) (lf 1153040261929697302) (lf 53331750363153) (lf 53331750363153)) (lf 141303419363565)) (node (node (lf 1140957193) (lf 819741998096760862) (lf 1140957193) (lf 1140957193)) (node (lf 1098977826827436180) (lf 7527082316872943042590) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 12691900407449987498056) (lf 8560262135479863541828) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 13872496542763149099064)) (node (node (lf 14966579343) (lf 1080980471888609364) (lf 14966579343) (lf 14966579343)) (node (lf 4362575917) (lf 8855446056262632734764) (lf 4362575917) (lf 4362575917)) (lf 1925315) (lf 3326231))) (node (node (node (lf 2483134469) (lf 3539297) (lf 2483134469) (lf 2483134469)) (node (lf 128104447402121) (lf 94569274638376) (lf 128104447402121) (lf 128104447402121)) (node (lf 119310502109321) (lf 882780298453483528) (lf 119310502109321) (lf 119310502109321)) (lf 15906726061)) (node (node (lf 42334217707533) (lf 13087604776) (lf 42334217707533) (lf 42334217707533)) (node (lf 7583670313) (lf 117661166649416) (lf 7583670313) (lf 7583670313)) (node (lf 64327403610133) (lf 90165322760228) (lf 64327403610133) (lf 64327403610133)) (lf 1108019665060905138)) (node (node (lf 12013723795) (lf 878297596391964716) (lf 12013723795) (lf 12013723795)) (node (lf 101717107859607) (lf 9371909846634584522782) (lf 101717107859607) (lf 101717107859607)) (node (lf 1728715) (lf 1098997064119550032) (lf 1728715) (lf 1728715)) (lf 1153061708850118878)) (node (node (lf 1368227) (lf 116557896908816) (lf 1368227) (lf 1368227)) (node (lf 17114341567) (lf 9371954891426951331886) (lf 17114341567) (lf 17114341567)) (lf 15906709733) (lf 3457321))) (node (node (node (lf 1105927) (lf 3482023) (lf 1105927) (lf 1105927)) (node (lf 15772000427) (lf 105564659515436) (lf 15772000427) (lf 15772000427)) (node (lf 1663115) (lf 747674509326467084) (lf 1663115) (lf 1663115)) (lf 69826572574767)) (node (node (lf 13758472325) (lf 13087801408) (lf 13758472325) (lf 13758472325)) (node (lf 92487031301390908245950482) (lf 123159664394326) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1761367) (lf 1153022670817132582) (lf 1761367) (lf 1761367)) (lf 69827109511255)) (node (node (lf 1237015) (lf 1080959579020197934) (lf 1237015) (lf 1237015)) (node (lf 1515577) (lf 8855220874082240544808) (lf 1515577) (lf 1515577)) (node (lf 17114587351) (lf 9076861061328427384936) (lf 17114587351) (lf 17114587351)) (lf 3195139)) (node (node (lf 8412490009117514285188) (lf 6715389541134645952528) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 581699) (lf 963875881427320896) (lf 581699) (lf 581699)) (lf 7449927719) (lf 3506491)))) (node (node (node (node (lf 155655) (lf 3342663) (lf 155655) (lf 155655)) (node (lf 8486285992611741450374) (lf 7527172381168909221904) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8412670172895966150788) (lf 9372026976508780085344) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 108807751488355205353373736)) (node (node (lf 9740061023700435124228) (lf 1335363) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 3154436111) (lf 100067638165556) (lf 3154436111) (lf 3154436111)) (node (lf 14899822734) (lf 972855590743834638) (lf 14899822734) (lf 14899822734)) (lf 16040911023)) (node (node (lf 11745222795) (lf 1335416) (lf 11745222795) (lf 11745222795)) (node (lf 101716973740181) (lf 7084324430306089467934) (lf 101716973740181) (lf 101716973740181)) (node (lf 1108007568621101206) (lf 9076861034940148318264) (lf 1108007568621101206) (lf 1108007568621101206)) (lf 66528440393833)) (node (node (lf 963870386419851398) (lf 954875282128011340) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 105565532881064) (lf 7084333445201925619756) (lf 105565532881064) (lf 105565532881064)) (lf 876647) (lf 3162383))) (node (node (node (lf 1204363) (lf 3359067) (lf 1204363) (lf 1204363)) (node (lf 7046766629) (lf 95668115193886) (lf 7046766629) (lf 7046766629)) (node (lf 57729259986953) (lf 738665111048454152) (lf 57729259986953) (lf 57729259986953)) (lf 15906726091)) (node (node (lf 900812294115631238) (lf 918841536031588368) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 3154485289) (lf 12214796342) (lf 3154485289) (lf 3154485289)) (node (lf 5839167571) (lf 747687703466000420) (lf 5839167571) (lf 5839167571)) (lf 132507124990184)) (node (node (lf 10035389073414974177288) (lf 918841536971112478) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 65425170178103) (lf 8855256897381701435422) (lf 65425170178103) (lf 65425170178103)) (node (lf 123709622493385) (lf 9076861041537218084932) (lf 123709622493385) (lf 123709622493385)) (lf 17181868268)) (node (node (lf 1843359) (lf 1080987068958376032) (lf 1843359) (lf 1843359)) (node (lf 4362592303) (lf 8855247898978539700270) (lf 4362592303) (lf 4362592303)) (lf 8929278100447367282850) (lf 3490079))) (node (node (node (lf 4630814725) (lf 3178857) (lf 4630814725) (lf 4630814725)) (node (lf 128105521160329) (lf 105564391079976) (lf 128105521160329) (lf 128105521160329)) (node (lf 118760746287240) (lf 74772159971336) (lf 118760746287240) (lf 118760746287240)) (lf 132507057823917)) (node (node (lf 9731940491) (lf 11677319203) (lf 9731940491) (lf 9731940491)) (node (lf 4362412049) (lf 139651399532616) (lf 4362412049) (lf 4362412049)) (node (lf 102762974726248130400632852) (lf 1062939679261327396) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 112434528969722038816768052)) (node (node (lf 1243022085866012676) (lf 900827139401121836) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 135801968418983) (lf 9372026940224896368670) (lf 135801968418983) (lf 135801968418983)) (node (lf 6241820749) (lf 1071984262045827152) (lf 6241820749) (lf 6241820749)) (lf 1148553160883421374)) (node (node (lf 29140078338053) (lf 9664659472) (lf 29140078338053) (lf 29140078338053)) (node (lf 12819226783) (lf 954862085102796852) (lf 12819226783) (lf 12819226783)) (lf 16443613413) (lf 3244337))) (node (node (node (lf 4764803079) (lf 3252619) (lf 4764803079) (lf 4764803079)) (node (lf 1417261) (lf 117659287601196) (lf 1417261) (lf 1417261)) (node (lf 59928820162573) (lf 7969876222341210996748) (lf 59928820162573) (lf 59928820162573)) (lf 13503584177088541573166)) (node (node (lf 17043571204107) (lf 13423370312) (lf 17043571204107) (lf 17043571204107)) (node (lf 12282388627) (lf 131956428636256) (lf 12282388627) (lf 12282388627)) (node (lf 65426781003799) (lf 972868784883286054) (lf 65426781003799) (lf 65426781003799)) (lf 69826975260727)) (node (node (lf 10256632915856606773254) (lf 900827140072210486) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 66524816023607) (lf 7379517376979811090472) (lf 66524816023607) (lf 66524816023607)) (lf 17114587295) (lf 3326211)) (node (node (lf 30239724216359) (lf 8855211853688846254096) (lf 30239724216359) (lf 30239724216359)) (node (lf 1663171) (lf 8855355999663247949896) (lf 1663171) (lf 1663171)) (lf 16040927463) (lf 3408193)))) (node (node (node (node (lf 286739) (lf 3211601) (lf 286739) (lf 286739)) (node (lf 2751782949) (lf 9371846788543219826704) (lf 2751782949) (lf 2751782949)) (node (lf 98531217821732469624815622) (lf 972885277557686299) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 132506789388489)) (node (node (lf 9740205152083120300038) (lf 13087408144) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 96218744414351) (lf 117659824472116) (lf 96218744414351) (lf 96218744414351)) (node (lf 130856783528078) (lf 9076861011850404134926) (lf 130856783528078) (lf 130856783528078)) (lf 62129856946281)) (node (node (lf 11745353871) (lf 17046683715) (lf 11745353871) (lf 11745353871)) (node (lf 134702322573461) (lf 9371720695450234617886) (lf 134702322573461) (lf 134702322573461)) (node (lf 66526426882133) (lf 972885277557702724) (lf 66526426882133) (lf 66526426882133)) (lf 66528440295481)) (node (node (lf 1302559) (lf 1080976068271767619) (lf 1302559) (lf 1302559)) (node (lf 516123) (lf 7896026213243641315372) (lf 516123) (lf 516123)) (lf 1990885) (lf 3457297))) (node (node (node (lf 1597587) (lf 3539291) (lf 1597587) (lf 1597587)) (node (lf 3825541129) (lf 109961766567966) (lf 3825541129) (lf 3825541129)) (node (lf 57730333745221) (lf 747672310303211528) (lf 57730333745221) (lf 57730333745221)) (lf 1071986469458493610)) (node (node (lf 2885804043) (lf 107212048367632) (lf 2885804043) (lf 2885804043)) (node (lf 4362461225) (lf 116561118134336) (lf 4362461225) (lf 4362461225)) (node (lf 16309215443) (lf 828752496758816804) (lf 16309215443) (lf 16309215443)) (lf 1990771)) (node (node (lf 9731940489) (lf 1080971123556745246) (lf 9731940489) (lf 9731940489)) (node (lf 65424633159703) (lf 7822338308443889827870) (lf 65424633159703) (lf 65424633159703)) (node (lf 123159866671304) (lf 130849266335814) (lf 123159866671304) (lf 123159866671304)) (lf 2089087)) (node (node (lf 1843345) (lf 92368640737296) (lf 1843345) (lf 1843345)) (node (lf 4228309023) (lf 7896071250339426730030) (lf 4228309023) (lf 4228309023)) (lf 7047258181) (lf 3309861))) (node (node (node (lf 13221568645) (lf 3195245) (lf 13221568645) (lf 13221568645)) (node (lf 8560118005452542083208) (lf 117659019165736) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1044953874296242312) (lf 1062924286098538504) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 15906676941)) (node (node (lf 13758472331) (lf 12080930868) (lf 13758472331) (lf 13758472331)) (node (lf 11215908652483279650832) (lf 131955086458956) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 119311307415701) (lf 140748494864420) (lf 119311307415701) (lf 119311307415701)) (lf 16443547861)) (node (node (lf 12147925139) (lf 1080958479508570156) (lf 12147925139) (lf 12147925139)) (node (lf 135802505322647) (lf 7895981175048344272936) (lf 135802505322647) (lf 135802505322647)) (node (lf 6510338079) (lf 140753461166160) (lf 6510338079) (lf 6510338079)) (lf 141304358904033)) (node (node (lf 88255274414891845003001860) (lf 8855148803294062952464) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1581121) (lf 8855401025763917086774) (lf 1581121) (lf 1581121)) (lf 16443547813) (lf 3473717))) (node (node (node (lf 2617434119) (lf 3449251) (lf 2617434119) (lf 2617434119)) (node (lf 90673421238057828838834188) (lf 139649520484396) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 100344827939109294114947084) (lf 1044912086343876620) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 132507192090799)) (node (node (lf 9961448974183116652550) (lf 14228414548) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1482805) (lf 139654083887216) (lf 1482805) (lf 1482805)) (node (lf 103367511432038939215151126) (lf 8560262118987189125158) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 140204310421719)) (node (node (lf 10256777044239291965446) (lf 1008913531800387648) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 66524279119913) (lf 8265006128515753967656) (lf 66524279119913) (lf 66524279119913)) (lf 12986944728738600517712) (lf 3547567)) (node (node (lf 100617059377319) (lf 7379481334988652527632) (lf 100617059377319) (lf 100617059377319)) (node (lf 55530505150469) (lf 8855392030659290234956) (lf 55530505150469) (lf 55530505150469)) (lf 16040911015) (lf 3547567)))) (node (node (node (node (lf 1138821) (lf 3359063) (lf 1138821) (lf 1138821)) (node (lf 3825541159) (lf 918813496874467344) (lf 3825541159) (lf 3825541159)) (node (lf 48933166964805) (lf 1108015258624950299) (lf 48933166964805) (lf 48933166964805)) (lf 1080992019110461640)) (node (node (lf 110512261111943) (lf 774708755769425936) (lf 110512261111943) (lf 110512261111943)) (node (lf 131404458746023) (lf 139650057355316) (lf 131404458746023) (lf 131404458746023)) (node (lf 62128917192781) (lf 9076861015148939018260) (lf 62128917192781) (lf 62128917192781)) (lf 7584194665)) (node (node (lf 1140973581) (lf 783713201077731358) (lf 1140973581) (lf 1140973581)) (node (lf 134702322458773) (lf 7895990176750040891422) (lf 134702322458773) (lf 134702322458773)) (node (lf 66526963769429) (lf 1044942872669454404) (lf 66526963769429) (lf 66526963769429)) (lf 66528305946681)) (node (node (lf 10671546511) (lf 1144026468625399884) (lf 10671546511) (lf 10671546511)) (node (lf 1564843) (lf 7896161321232462676012) (lf 1564843) (lf 1564843)) (lf 1990887) (lf 3326229))) (node (node (node (lf 1409359877) (lf 3440993) (lf 1409359877) (lf 1409359877)) (node (lf 92919941079177) (lf 123155906297886) (lf 92919941079177) (lf 92919941079177)) (node (lf 48933703852041) (lf 828737103596027912) (lf 48933703852041) (lf 48933703852041)) (lf 110016382146554406048989228)) (node (node (lf 11476787339) (lf 13087522846) (lf 11476787339) (lf 11476787339)) (node (lf 7583834159) (lf 12885884992) (lf 7583834159) (lf 7583834159)) (node (lf 1744981) (lf 1153022670682914852) (lf 1744981) (lf 1744981)) (lf 16443662515)) (node (node (lf 3422740499) (lf 878296496611885096) (lf 3422740499) (lf 3422740499)) (node (lf 135802102669491) (lf 9371900839435329765406) (lf 135802102669491) (lf 135802102669491)) (node (lf 1007699) (lf 1108015258624950342) (lf 1007699) (lf 1007699)) (lf 115457101795695841518534718)) (node (node (lf 303139) (lf 100065222246416) (lf 303139) (lf 303139)) (node (lf 8523341855) (lf 8855355985369596788782) (lf 8523341855) (lf 8523341855)) (lf 7852564549) (lf 3227943))) (node (node (node (lf 11074183301) (lf 3285391) (lf 11074183301) (lf 11074183301)) (node (lf 3154485291) (lf 139649252048936) (lf 3154485291) (lf 3154485291)) (node (lf 1679563) (lf 9076861008551869251592) (lf 1679563) (lf 1679563)) (lf 8855504637150434525356)) (node (node (lf 11611021453) (lf 12214362166) (lf 11611021453) (lf 11611021453)) (node (lf 11216124835161132302352) (lf 123159530176596) (lf 11216124835161132302352) (lf 11216124835161132302352)) (node (lf 972894631594852500) (lf 828753596270444582) (lf 972894631594852500) (lf 972894631594852500)) (lf 2023543)) (node (node (lf 14295408773) (lf 1144021519279570988) (lf 14295408773) (lf 14295408773)) (node (lf 9076653869361651925142) (lf 7084333443002902364200) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101321431) (lf 1153049062452035672) (lf 15101321431) (lf 15101321431)) (lf 17248952513)) (node (node (lf 99517145063557) (lf 7379454313390888255504) (lf 99517145063557) (lf 99517145063557)) (node (lf 17248559295) (lf 8265060184905422045248) (lf 17248559295) (lf 17248559295)) (lf 7047274567) (lf 3506487))) (node (node (node (lf 10134560903) (lf 3219847) (lf 10134560903) (lf 10134560903)) (node (lf 130303739076749) (lf 109962840309806) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886822541) (lf 8707836057283482812428) (lf 130305886822541) (lf 130305886822541)) (lf 17114734831)) (node (node (lf 9731956875) (lf 14362894422) (lf 9731956875) (lf 9731956875)) (node (lf 64325255864357) (lf 6715371534432717832222) (lf 64325255864357) (lf 64325255864357)) (node (lf 122610110881943) (lf 101160439038008) (lf 122610110881943) (lf 122610110881943)) (lf 140204310323383)) (node (node (lf 100615985488007) (lf 954873083104755784) (lf 100615985488007) (lf 100615985488007)) (node (lf 11511308769138242404392) (lf 900812292504485928) (lf 11511308769138242404392) (lf 11511308769138242404392)) (lf 1585320401323098192) (lf 3227913)) (node (node (lf 127005875314855) (lf 6715425569931664982032) (lf 127005875314855) (lf 127005875314855)) (node (lf 117111747322053) (lf 9371909871923351961676) (lf 117111747322053) (lf 117111747322053)) (lf 66528037642313) (lf 3260741))))) (node (node (node (node (node (lf 286725) (lf 3227975) (lf 286725) (lf 286725)) (node (lf 127005875298439) (lf 7527136352371890192400) (lf 127005875298439) (lf 127005875298439)) (node (lf 8412670172896167502018) (lf 9371954913417183887446) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 108807456308923179341512744)) (node (node (lf 747680011046158471) (lf 3441023) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 1062944631225090188) (lf 131953073193006) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16040681615) (lf 828740402130911246) (lf 16040681615) (lf 16040681615)) (lf 16040943791)) (node (node (lf 11745239183) (lf 16107044931) (lf 11745239183) (lf 11745239183)) (node (lf 93091568007182266614972436) (lf 756691606870229022) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 999917878962176150) (lf 140749837041720) (lf 999917878962176150) (lf 999917878962176150)) (lf 1144050111280234678)) (node (node (lf 963857191810515078) (lf 109962102505544) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 105565532897460) (lf 8855446054063609479208) (lf 105565532897460) (lf 105565532897460)) (lf 876645) (lf 3195149))) (node (node (node (lf 1204359) (lf 3211609) (lf 1204359) (lf 1204359)) (node (lf 57727112241161) (lf 1143993478646005776) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535120453641) (lf 1152998479547695112) (lf 44535120453641) (lf 44535120453641)) (lf 1925227)) (node (node (lf 900799099506311300) (lf 864780748316999696) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1071961176664260750) (lf 117659958689846) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 62128917192721) (lf 9076861016248450646038) (lf 62128917192721) (lf 62128917192721)) (lf 141303419363561)) (node (node (lf 44531361882121) (lf 878307491057238046) (lf 44531361882121) (lf 44531361882121)) (node (lf 1098979476296204436) (lf 810734802398773278) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 123709622509781) (lf 8707836088069808390212) (lf 123709622509781) (lf 123709622509781)) (lf 1040507)) (node (node (lf 999903581552427150) (lf 116559172272212) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 4094074925) (lf 9371954890327439704108) (lf 4094074925) (lf 4094074925)) (lf 1925283) (lf 3359007))) (node (node (node (lf 4630618117) (lf 3195235) (lf 4630618117) (lf 4630618117)) (node (lf 101716168319113) (lf 95668786282536) (lf 101716168319113) (lf 101716168319113)) (node (lf 128106595131529) (lf 882780299124572168) (lf 128106595131529) (lf 128106595131529)) (lf 130307900154029)) (node (node (lf 9887652990688889487364) (lf 11544059948) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 4362444817) (lf 123158724870216) (lf 4362444817) (lf 4362444817)) (node (lf 64327135043605) (lf 972867685371658276) (lf 64327135043605) (lf 64327135043605)) (lf 2007157)) (node (node (lf 14161207443) (lf 810742501865848876) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669479) (lf 8855446048566051340318) (lf 135802102669479) (lf 135802102669479)) (node (lf 14899888330) (lf 1108004263508508752) (lf 14899888330) (lf 14899888330)) (lf 1153061708850118846)) (node (node (lf 1400995) (lf 117657408552976) (lf 1400995) (lf 1400995)) (node (lf 12819292335) (lf 1080959576134516782) (lf 12819292335) (lf 12819292335)) (lf 16443580645) (lf 3195179))) (node (node (node (lf 1006706695) (lf 3195253) (lf 1006706695) (lf 1006706695)) (node (lf 11745452171) (lf 109962706092076) (lf 11745452171) (lf 11745452171)) (node (lf 1679437) (lf 828739302619283468) (lf 1679437) (lf 1679437)) (lf 69826438324271)) (node (node (lf 13758734477) (lf 13422362659) (lf 13758734477) (lf 13758734477)) (node (lf 12282405043) (lf 131955757547606) (lf 12282405043) (lf 12282405043)) (node (lf 65426915254343) (lf 882796791798988838) (lf 65426915254343) (lf 65426915254343)) (lf 69827109511223)) (node (node (lf 30238650327059) (lf 95668451344430) (lf 30238650327059) (lf 30238650327059)) (node (lf 35737953558581) (lf 9371729708147047514152) (lf 35737953558581) (lf 35737953558581)) (node (lf 14967038111) (lf 9076870070726705397868) (lf 14967038111) (lf 14967038111)) (lf 3219847)) (node (node (lf 8412526037914533249156) (lf 7084324422609508073488) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 614467) (lf 8855446067257749012544) (lf 614467) (lf 614467)) (lf 7986798663) (lf 3522875)))) (node (node (node (node (lf 548871) (lf 3391821) (lf 548871) (lf 548871)) (node (lf 8486322021408760414342) (lf 7822320286348798918672) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12027736550504451858498) (lf 90168208523300) (lf 12027736550504451858498) (lf 12027736550504451858498)) (lf 132506789404873)) (node (node (lf 9740205138888510980100) (lf 9663963152) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 7449468967) (lf 105565196386356) (lf 7449468967) (lf 7449468967)) (node (lf 15973564558) (lf 1044913185855504398) (lf 15973564558) (lf 15973564558)) (lf 17114718383)) (node (node (lf 96217938911367) (lf 983107) (lf 96217938911367) (lf 96217938911367)) (node (lf 134702591025331) (lf 7527046288075924013086) (lf 134702591025331) (lf 134702591025331)) (node (lf 1108007568553951382) (lf 1153052358839484472) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 66528440393817)) (node (node (lf 253979) (lf 954875276826345539) (lf 253979) (lf 253979)) (node (lf 499763) (lf 7895990184446622285868) (lf 499763) (lf 499763)) (lf 106994141370981130044981282) (lf 3211535))) (node (node (node (lf 1335435) (lf 3391835) (lf 1335435) (lf 1335435)) (node (lf 31338833158153) (lf 98966650126366) (lf 31338833158153) (lf 31338833158153)) (node (lf 48933703852101) (lf 7969732104954111623176) (lf 48933703852101) (lf 48933703852101)) (lf 15906726059)) (node (node (lf 900812294115631236) (lf 954842291477438480) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 4362461229) (lf 139650191573046) (lf 4362461229) (lf 4362461229)) (node (lf 14430150867) (lf 7969741127546529169444) (lf 14430150867) (lf 14430150867)) (lf 140753663541484)) (node (node (lf 79724190736521) (lf 954849988058832926) (lf 79724190736521) (lf 79724190736521)) (node (lf 31339772698647) (lf 819742001653530654) (lf 31339772698647) (lf 31339772698647)) (node (lf 123159866687700) (lf 118753162035270) (lf 123159866687700) (lf 123159866687700)) (lf 2097396)) (node (node (lf 12953313425) (lf 131954482544752) (lf 12953313425) (lf 12953313425)) (node (lf 4362592287) (lf 7896026214343152943150) (lf 4362592287) (lf 4362592287)) (lf 1876069) (lf 3522847))) (node (node (node (lf 9463472261) (lf 3211625) (lf 9463472261) (lf 9463472261)) (node (lf 828755251310133384) (lf 109962437656616) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 127556839309448) (lf 972852292208869384) (lf 127556839309448) (lf 127556839309448)) (lf 16175177933)) (node (node (lf 95117487743115) (lf 11678277678) (lf 95117487743115) (lf 95117487743115)) (node (lf 7583834153) (lf 116561923440716) (lf 7583834153) (lf 7583834153)) (node (lf 119311307530437) (lf 1071946878650286116) (lf 119311307530437) (lf 119311307530437)) (lf 16443662549)) (node (node (lf 1243039678052057092) (lf 918841537910636588) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 135801968418967) (lf 1144001175227400222) (lf 135801968418967) (lf 135801968418967)) (node (lf 1826911) (lf 140753058463824) (lf 1826911) (lf 1826911)) (lf 17249067249)) (node (node (lf 55528894341157) (lf 139647641436176) (lf 55528894341157) (lf 55528894341157)) (node (lf 17114325167) (lf 8855446060660679245876) (lf 17114325167) (lf 17114325167)) (lf 15906676933) (lf 3309873))) (node (node (node (lf 1543626759) (lf 3309943) (lf 1543626759) (lf 1543626759)) (node (lf 3020201997) (lf 123156845821996) (lf 3020201997) (lf 3020201997)) (node (lf 59928551661581) (lf 76971183226892) (lf 59928551661581) (lf 59928551661581)) (lf 13503584177088541540398)) (node (node (lf 25840603766799) (lf 13691543628) (lf 25840603766799) (lf 25840603766799)) (node (lf 16308953267) (lf 15033368672) (lf 16308953267) (lf 16308953267)) (node (lf 65426780905495) (lf 972868784883367974) (lf 65426780905495) (lf 65426780905495)) (lf 69826975031351)) (node (node (lf 10256777031044682629126) (lf 918841538581725238) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 66524279136297) (lf 8855256902879259574312) (lf 66524279136297) (lf 66524279136297)) (lf 1843297) (lf 3350935)) (node (node (lf 88859811084653856798556166) (lf 9371720687753653223440) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1728707) (lf 918844283200045128) (lf 1728707) (lf 1728707)) (lf 16577798375) (lf 3440961)))) (node (node (node (node (lf 548883) (lf 3244369) (lf 548883) (lf 548883)) (node (lf 31338833174565) (lf 7822338300747308433424) (lf 31338833174565) (lf 31338833174565)) (node (lf 12027736550504384708614) (lf 972885279906660420) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 132506789388457)) (node (node (lf 9740205152083120300036) (lf 711647910458277904) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 131403384971431) (lf 123157382692916) (lf 131403384971431) (lf 131403384971431)) (node (lf 53331750395977) (lf 738671708118220820) (lf 53331750395977) (lf 53331750395977)) (lf 7584211053)) (node (node (lf 6420178585566483398790) (lf 17047249022) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 101716973625493) (lf 7084333437505344225310) (lf 101716973625493) (lf 101716973625493)) (node (lf 53332287348809) (lf 1044942872669372484) (lf 53332287348809) (lf 53332287348809)) (lf 66528440164409)) (node (node (lf 10551960965571011592206) (lf 1080976073842098252) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1007679) (lf 8264961094718503436332) (lf 1007679) (lf 1007679)) (lf 1876163) (lf 3522833))) (node (node (node (lf 7158066364012550996100) (lf 3318163) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7046897705) (lf 112160789856286) (lf 7046897705) (lf 7046897705)) (node (lf 48933166948361) (lf 7969741112153366380552) (lf 48933166948361) (lf 48933166948361)) (lf 1941613)) (node (node (lf 9597722763) (lf 1144021517400522768) (lf 9597722763) (lf 9597722763)) (node (lf 3154452497) (lf 117660629778496) (lf 3154452497) (lf 3154452497)) (node (lf 14430134419) (lf 7969822192339821985828) (lf 14430134419) (lf 14430134419)) (lf 7986913395)) (node (node (lf 79724123619464) (lf 107212987891742) (lf 79724123619464) (lf 79724123619464)) (node (lf 93696104730989123407855654) (lf 7896125284738862252062) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 778333) (lf 17180524614) (lf 778333) (lf 778333)) (lf 14093884496544902529118)) (node (node (lf 1843393) (lf 94567664025616) (lf 1843393) (lf 1843393)) (node (lf 8523341879) (lf 8265006131814288850990) (lf 8523341879) (lf 8523341879)) (lf 7047258149) (lf 3326245))) (node (node (node (lf 10000375941) (lf 3309933) (lf 10000375941) (lf 10000375941)) (node (lf 1044936279962468488) (lf 123156577386536) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1663051) (lf 140746615816200) (lf 1663051) (lf 1663051)) (lf 15906676909)) (node (node (lf 9731940485) (lf 12080144436) (lf 9731940485) (lf 9731940485)) (node (lf 11216124835161132335144) (lf 13691191372) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 134704738771093) (lf 8560262117887677497380) (lf 134704738771093) (lf 134704738771093)) (lf 16443547829)) (node (node (lf 14295408787) (lf 1080971124496269356) (lf 14295408787) (lf 14295408787)) (node (lf 135801968320663) (lf 8264916056523206393896) (lf 135801968320663) (lf 135801968320663)) (node (lf 8523604055) (lf 140753998102608) (lf 8523604055) (lf 8523604055)) (lf 141304358904001)) (node (node (lf 99517413531813) (lf 9371657637358869921808) (lf 99517413531813) (lf 99517413531813)) (node (lf 4362592313) (lf 8855446061760190873654) (lf 4362592313) (lf 4362592313)) (lf 15369543845) (lf 3359031))) (node (node (node (lf 4764917767) (lf 3506553) (lf 4764917767) (lf 4764917767)) (node (lf 95119232770189) (lf 98967723868206) (lf 95119232770189) (lf 95119232770189)) (node (lf 100344827939109294114897932) (lf 1062926485121794060) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 140203907735783)) (node (node (lf 9961448981879765196810) (lf 14227767363) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 31339638579237) (lf 17046683768) (lf 31339638579237) (lf 31339638579237)) (node (lf 135804250415315) (lf 1153040263003439142) (lf 135804250415315) (lf 135804250415315)) (lf 140204310421687)) (node (node (lf 100615985488019) (lf 1080969474624847936) (lf 100615985488019) (lf 100615985488019)) (node (lf 66524816023593) (lf 8855301938875533361192) (lf 66524816023593) (lf 66524816023593)) (lf 1585320401457348696) (lf 3383707)) (node (node (lf 96218610196615) (lf 7527055287578597376016) (lf 96218610196615) (lf 96218610196615)) (node (lf 97926681079912863791333380) (lf 954875279242330188) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 16577781927) (lf 3178821)))) (node (node (node (node (lf 1204357) (lf 3424599) (lf 1204357) (lf 1204357)) (node (lf 2751782921) (lf 9371864802941729341456) (lf 2751782921) (lf 2751782921)) (node (lf 57729259987013) (lf 1108015258960576620) (lf 57729259987013) (lf 57729259987013)) (lf 1080992019110461608)) (node (node (lf 110510650499205) (lf 878296495001272336) (lf 110510650499205) (lf 110510650499205)) (node (lf 131403384938639) (lf 105565330604086) (lf 131403384938639) (lf 131403384938639)) (node (lf 53331750395921) (lf 738672807629848598) (lf 53331750395921) (lf 53331750395921)) (lf 7584161873)) (node (node (lf 1140973577) (lf 878297595452440606) (lf 1140973577) (lf 1140973577)) (node (lf 828761849185206420) (lf 8264925058224903012382) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 66526963769417) (lf 1062957271447371844) (lf 66526963769417) (lf 66526963769417)) (lf 66527500640313)) (node (node (lf 12819095703) (lf 963886881576763476) (lf 12819095703) (lf 12819095703)) (node (lf 1466539) (lf 8855401020266358947884) (lf 1466539) (lf 1466539)) (lf 1892547) (lf 3162391))) (node (node (node (lf 2483101701) (lf 3473761) (lf 2483101701) (lf 2483101701)) (node (lf 128104447402149) (lf 131951999451166) (lf 128104447402149) (lf 128104447402149)) (node (lf 57729796874249) (lf 7969822176946659196936) (lf 57729796874249) (lf 57729796874249)) (lf 16175177963)) (node (node (lf 13624270987) (lf 11274616867) (lf 13624270987) (lf 13624270987)) (node (lf 7583686673) (lf 139650862661696) (lf 7583686673) (lf 7583686673)) (node (lf 51133264076821) (lf 882795691616272420) (lf 51133264076821) (lf 51133264076821)) (lf 16577880275)) (node (node (lf 10134659219) (lf 783718705078321192) (lf 10134659219) (lf 10134659219)) (node (lf 105015777091751) (lf 8265105202209998159902) (lf 105015777091751) (lf 105015777091751)) (node (lf 104576584825608356753915930) (lf 1044953867785797712) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 141304358953199)) (node (node (lf 319523) (lf 105562780467216) (lf 319523) (lf 319523)) (node (lf 12953575607) (lf 8265105211006091182126) (lf 12953575607) (lf 12953575607)) (lf 7852564517) (lf 3260711))) (node (node (node (lf 13221666949) (lf 3309935) (lf 13221666949) (lf 13221666949)) (node (lf 90068884478223274941366282) (lf 95669054717996) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15772262603) (lf 639588118269378572) (lf 15772262603) (lf 15772262603)) (lf 1957999)) (node (node (lf 13758505101) (lf 13087719478) (lf 13758505101) (lf 13758505101)) (node (lf 1466419) (lf 131955623329876) (lf 1466419) (lf 1466419)) (node (lf 1098997070630109332) (lf 7969822193439333613606) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 69827109511283)) (node (node (lf 14295670933) (lf 864786796906020910) (lf 14295670933) (lf 14295670933)) (node (lf 9076626847213796245654) (lf 7379481348182792060968) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1843423) (lf 8781713147352444665944) (lf 1843423) (lf 1843423)) (lf 17248821441)) (node (node (lf 125906229469349) (lf 7527028265980833103888) (lf 125906229469349) (lf 125906229469349)) (node (lf 17248559289) (lf 918839885153534016) (lf 17248559289) (lf 17248559289)) (lf 7047274535) (lf 3178809))) (node (node (node (lf 11208302727) (lf 3416479) (lf 11208302727) (lf 11208302727)) (node (lf 95119165653132) (lf 112161863598126) (lf 95119165653132) (lf 95119165653132)) (node (lf 129756131049668) (lf 1153040261258608652) (lf 129756131049668) (lf 129756131049668)) (lf 140203907735727)) (node (node (lf 96216999387271) (lf 15033720928) (lf 96216999387271) (lf 96216999387271)) (node (lf 64325255864341) (lf 7084306415907579953182) (lf 64325255864341) (lf 64325255864341)) (node (lf 135804250415255) (lf 972878680487936056) (lf 135804250415255) (lf 135804250415255)) (lf 140204310192311)) (node (node (lf 118208171532423) (lf 954873077803057219) (lf 118208171532423) (lf 118208171532423)) (node (lf 106115288719541) (lf 9371846801737359360040) (lf 106115288719541) (lf 106115288719541)) (lf 15101321433) (lf 3260681)) (node (node (lf 127004935774343) (lf 7379508356586416799760) (lf 127004935774343) (lf 127004935774343)) (node (lf 112713432342661) (lf 1080976068808933452) (lf 112713432342661) (lf 112713432342661)) (lf 66528037642281) (lf 3293509))))))
set_option maxRecDepth 524288 in
private def p31528 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17c40e283eb0b92016c2058409097a0344291803709ca04fc0a38dc709bd3c1e1f285e709ce1052782c5f1038a0d5c10782111d8a284a781ccc500da332404a87830fd22034780c3e51dff13a42084efd8b0214ca1bdc32f0e360bfc1bd8e8c9df7006c01585d309a6102a77ccec301253bde401887b0ef2024a77ac4ff1de73b9c2994ef19b8e3342777c7e910193bb600d80271dd7135c18d816288ef1c1c38485f308ed3ba641b87c09dcf160466a4ee5837e107c1f186070d261a546678cd51d5a1eec3e1887d0fd2211c3fc880d07ee1054753863909ca334c2c785f30e7e1ad43814ead837e07c475681ef0652334c1458ee38be61cfc7298ee18b461a4276fc5b10c113b7627e84f90a8d3b6e76a86089db3182476bce431dab386c4264007810a32b466285eb0102320c0018001000e00241468e9903de06543e187e9101a105427284e703123b4e1a48cd29da30a3c0f74ecf87c616f426083f89d8b07d4109844d08a63af661684190886331475e8ec5199d3b36401887b0ef23b2a762ccc500da3b14765c0931d9300f47558ec78322325a762c5e300da3b0e3c18ec18fd220347214ebf85fe054a75ecc2d199201b414f8c83023e02543c187e9101a3ae427284e719a61c1c75dc73f19a93ae61f284108a1b1c1434285ac8a17142c2a0850c9d6f12bc2844eb58d72174c2d64eb389860fe2758c3e300ee107c2778ea71d5205ca757c5d309a6388a6bec3eb1af93ab619a8e8c9d5700fc01d8c629d533a1c4044ea78bce13bc20a4ea59cee01b442880931d4720dc3c0436180fa02aa1afc35f07360d82750c04f025e398274fc5c70c413a7603780b3003138460de8e109d1b06fc7464e9b8316062400f8105014d3a660df828d03de03cc74bc7bd1d2b21b43c84e93803e006c0c24e918036061a747ce3b01253a362ef807503e13a2e0df813b065e07c4744c1730f7e3a1e42e87a29d0b0934741c449015d3a060c787270aa60ef439c8d73033139fe2b185049b5715a433e8744831b0f3c6d54189831a009c0c44e7d86e22a6c1bb8a8e9cf711742464e798926122c05f81169cef177430444d186ae0d24128434389a2151a19ec343067a0e8273ac0c518ed39ce1658a2a9ce30f1c1ac4e6f827e061a736c5911cd7164c3484e699006390a733c5dd0bbe33aa732c15f0645398e05b81169cc302dc07447078e0e16743854e5f838a39762fb82109cb70f046d74e5991161f9e1cc87f50fcd395e44387db90ea1f6a72ac6e90dca2aba729c5f30e7e1c12728c4b10d89393e0e38263006d393639f86909c97390c724ce29012938ae0368e2a86630cc40f84e47805216b2722c5eb1c870f942094e4185ce0e8271fc1c50bea16b271ec1f11c771fcc3bc4e39848217d403f820c9c6f01ec7064e35899e388a3d9c0910f6621f43bd47cd90da1f32719c6071c6307bc717c7f3109938b643d87ca9c570f9420980911c53200c43d87789c4f09841504e258d1e045c2464e2387d6111402a840a9c430f940df87b9100607c437484149c3f110c30e48738bda187a3b8c77110e538761f183f69c3721ec40141d3837a074a70cc07d014d385e11a89b49c2b271c4de816b1365384e1f185b508620fda35dc6bb0a8d384617d85b700920752707c5b5086a18221bdc37b0f7221ec3ef4e0d84c202f408b4e0b8db21cba704c56d07a21d2a703c3fd090138162b286ff0e911d6636a86cf0b5914ee42088430fe111de2b0875888e711cc29d84768eb31d64701c3c50e95380627a8d9f0f5537fe39787310d7217342d64dfd8386014c2ea8319048e079a057c0af003602b26fdc07d01591d9e00c87670ec937e62bc873b1bef220441c4df5879e1d326f9c5c9080d37c60e283450486083a6f7c6990bb6182a6f6c5b703a537ae1e587469bd3135c2974de78dfe1d826f2c5f1041d378e05e8295022d378617783a09bbf0b9c1ad4ddb833a376c08b4ddd80be058a6edc02d030d37663fc83f89baf04fc0c54dd587d6070c03080369ba712bc2a34dd190fa1e6242cc87b10b1373e2eb80610811373641b87fe9b9706740c2802d022d372643e87b29b8f1ae43844db582820e823dbc05d063a058a3b7c76f0f6d368e6d183f8979b0bfc5e647a79b6a1e9a6e2c65f054d1dde3d38777107215e26e1c2110bea17dc3a64dc18bee083a6dfc1c5042136f60a281849b7704fc0c24db98d1e36de08a82a69b6b220c41c4db382ba055c01b4db1822a36be13082a69b5b11742404dab8ad21a3c3a54da98ff6369e43687889b4b1e6c0a94da382a61ff442e879a9b4321f43fc481d910620723e4c87f0f91208642188209b3f1dc440f47dd9042210c3ee4d9d9486366e0d58abe9b331ffc41b87b49b2f148c3fc887d104d36563fc887d109d364e3b887db0671218e13082a28c4b17bc30e46238c46164431247738be61c121b1c77310c50aae1b1839f055536460e381c90741363e13082849b1b196c3994d8b83ae09fa6c4c7ed0fa721fc3e94d8787da0fbc2a344cd8a2a12b42664d85895a13d26c1c2e71b0309841d04d7f8b8e18726bec5d3081535ee3d887f390f61ee23bac7750fe535e609f80369aef1fac6bac8830f4d35ce44487ad90861eb2440c883110135c644088830fd535be63b869718f115f60c78555075e06622bdc57d0a6e15ea6b6c4630915) (ReplayFast.packedGroup 6 0x3d162a38563034a398c2b481f50e0d3cd67918f450b923cd27a2cf230bde387c79accc119aa3bfe2c0806d07ca024c3bd878310fa1fa43fc880d07f2104425e84e50a5d0b5666582d51e6a3bfc7554ec19d821f0a77fcf35042616bc0e285f1041e187c31083291dfe334c11a8cb51be2327c7a28cc10b763d1e79e8ccc9e8b110c664833119893bfe2f881c51e6a084c77f4f438b7a334279dc4790a8d0d4e35e83a0869b0d341a983a09e6b3cd4662458b8b16334279ac06d0b0a392a2c5c6b90b1616143c187810fd220dc40687c1082a3c6427284e91e7632b22f4c4e50a610b5666585e905a90cc62f383309e5b21f4423858e9e3717141098f389e2f07141074eff9dfe083a788c5c90c413bfe1a382351969217e335883710bd17a66628235196a084c2f48eab843e32b2198c06d07ca13a419884149c93201472245e980da0f940e285f11be2083c64f8329068e334c75384ef0663200c404887b10ba1de43d1808f000a05ca04bc5e90661025604a8001012d371e65a824310cf0d1c10742d59b8e332c16a8cad198a17ac788806d07ca17144338cb51e8e00e4020803d1d563c8c6608c9719923c5c1f5847d081a12f477f8f1b1c913ca60d7838a9e3713942748dd7193d3bfe036832906923c9464f87c309d21fa47944867998a17ac03683e51c7a327c7a3803d192e04fc04a87830f021fa441b880d0f82105479286cb89ca0ca40c542d5999617c46e385c505aa3d0c65a42d5999617c40e28cc500da371c2e2808905aa332404a87830fd22034286820f04223b1479e861c8a1b3c1c66983e51dfd0b5666585f1038a371c7888cc500da0f942e28f2301221dec3c1878110fa1fa441b87f910ce20343e78f2d0652084479e8e1f19820fdc2338f3505160ca42868cd105aa3c6c66a42d58b461ad432e826d05aa0d9c365450d8d72143438483ef07da3cbe27d85469e5b33140368f2301221e0441b87e11e223c54556450d8d721ca438487050a1a13ec78ec3cf0e953c562f885c506fa3ce40fa8f2c9e270fac78a4f11998a01b478e8cb51e8a32b40df85eb1e263c940f783291e8e3c8c78b85ef19aa1aa47888f2e9e8f17ac7154f1380da3c4c3dc4f458b8a17c47a1c2431e733cf430f4f1d80da3c746648f2301221e0c3f4880d1e7201b478e8cc91e4602443c088370f9e1f843c187e9101a1dec43e87f907ca17140e285f106f20ca41b6821105160b5416e826d0d26387c66083f708ce19742d1862b199e178c20a8cd50dd23c6c669437986f2334c3888f4199a2379e3948cd486f317c479e8f2300da0f941bc8de69e7f13fc6eb4de787ca171470f8cc107f20d9466a8f1b0e521b0466886c906422a321bccf230b8a17c470f8cc107f212f466a872919a21b241bc83d50b02379c2974f3d8d52335279dc70906ae327a797c28f199d3ca641585229c4309a41d04dc7999a332c6628dc7199601b479180910f0220dc3e08e2106523c9465685f10f061fa440683e51e52327c7538cd31e5e178c6678cd50e7e1a9c79e81f50c3e165479d4f3d87ca1a442d18f3b882213943814f2f9e5e332a798c52f0a6612f42218f309e2b017c78a4f2980da3c8c0488781106e1f0471083291e4a32b43c187e910c23c9c79a4f038b1e1a9c7814f25837e17ac0f84e219e4a01b479180910f061fa4430880d07ca02247108c9f1d4e334c7948f399c8a32b2710c781106e1f3c3c187e910c220343bd887d0ff2211c3bc887b1c4232d47858cad1d7b17c46f84e2187ca0d9479c8cd30bce38843888415195a334427286e90b8e3af41b9818b027e051418f8a8c9d7b17c40e2821105160b7416a86930c76187475e83f719813ce61f285ef1e4e13fc65687070e1206fc2f586b50b1e18a479bcebb199d3c967918f251e6b334c2f38e2a9e6712f426a8f3187f23302792cf25195a01b479180910f0220dc3f087830fd221844068f2906520d1c65a837d07aa3cbc2f18ccf19aa160439f86a70ec13cbe7918e2a8aeb21fc41d85749e5b2b2c544861b1e570af45794f298be207141f282110516335479485e3199e1cfc38384e508213ca61f2841509ca1c1c39a873f199e18a434b86689e4f17c40e2835709fe0844383828b0e6a335439f8ccf0c521a5c2f186689e4b01b47918f0b01213c8e01c8041007a325c66084d507d6172478ac443081538f60df832f1c7a0252786c19d1905371e662806d1992371c78e8cb51e1a32b40e285f10486083c1a38f149e1b3c346624f218d4e335278fc28d03dd3c7603683e50e2e1c7404a8cd519a633443c187810bde1ae43f48837101a1f0478c8cad1e363bfe1ab8eff193d3c6e1f287091ca6139466785e308293c661f281bf0bd607c420a832909ca1c22724ce4908293c5e6628cc900da3c566698e491e0d3c4e43d877901293c4639f85eb037e0f9472987070b461394348841505163c3e4058ee903dd371e6628ccd1b8e32b4786c06d012a3c2e3c18f058fd220347224f038c52333a6e3ccc500da332404a87830fd220347838cd30f0220dc3e785f1038a02246e38c831e02327c1ab821105160a7c6678f050d2e04c416c827318c5371e662806d199202543c187e9101a3c1c669882b0ef621f43fc85f1038a0f9404480eb1e06327c1ab820f04223b1478281371b8e33040208f0987f2130c7634dc786ae)) (q (ReplayFast.packedGroup 6 0x17ac03c81bf07ca02cc1468e9d0eda1dac3b287e9106e21f440687c10f1e10540f9816b01e53bce1f5840a9be3188c1f281c50be237c410786211d3e327c19483470b5e1714668807719a6333435b85e709de3a9c402880910fa217442387a302e600547818cd493ff3c9404b83291ea6334a260c5eb00f20f943dd87c310fa1fa43fc880d082a13942988f3309aa011c66042db996a331416d85af098227fc2248447199233042dd8ccd1de632b479c821d14b53d0607a8e95100d3ce638b8cd519a61aa47b94ef38be23ce24ffccb50c4217c47b644c18982111c66085bb0b7a1fde7a08ccc89833bcc64f8245195a3d7c4ff42db996a33141f28f550982327c3fb82db0892111c6648cc11ee232b47b58c629dd33ba40f94f738bde187a7b5c21d14b62314460871d0e2e33546688cd30b8e1ae42f78f6b0c3e16b43ff86930d52189c41b8ccd10ae09cc237863c9ee311246648cc5038a17c4107820d06ae334c38b84e7139a027c574891102f600dc07d826701823dbe2a285430a090b6e16d8f6d995a087452742db85b6318a3fbcc63196a0f941098245195a01e44ff86130892111c0518cc91982273438e871719a2335466986b91ed61ffc3fb883710f61f044018f189ed7011c1fb846f1ed31ca466649ff98c6270410989ff1ecb04cc64149ff8bd601e40df83e5051a02cc0f78e990f761f0c0ca887d0fd21d94406841509ca39bc0c38c970272010c00c44c1996a33141f2816500ee3bcc2608cad0bd60cbc4ff8449199213a4501c415101620dc3e0821d1e4927fe65a8f65015227745098a0300a20dd44ff8f6785ce0c7a7b2ccad196a04cc641821d051a2db45af8d979ce20f1c1cf82a08983331477980771eaa318c65a83e5038a17c47ac820f041a330419482db089233242748f43192e014426080a48f13386c20a44c1998a3d642248cc909d217c40e28165196a33246318cc1008e0f1c099878915d2244428586f91eca171c66884c11b2e3b3a7b2c61f0b5a09a433a82a68f133304631871d19a233542e3861f0d4e1aa41538ccd090a0984237827314d10b6e7ac8cc1008e17c40e2820d05160f9431186210d261714666846f07ee1ffc3fd883710da1f3c3c4827305b2032c16d80b306ee320c0998a129de701dc65a83e50426091465681bf0bd60cbc0f887c30fd2203420a84e509d233242248ef29c931fe443e80791c913d566628f5504263d86027813501493d567aa8f611ea13d8e0f782dd1c5b38b43dc4f61995a17ac03c81bf196a3d7c22480a31992273438b871d19a6335466886b91ec23c940f78329051e394c6674f618bd601e47604f5f826a27027aec04f1eb704d40534f219e42333a7acc5f1048a3c462238f109eab09147a8c13513693d0e02584c302760fe40b987f705ab21ec3cf408b9996022c16a4f1b865e07c2286c3eb00b6143278ac4d509ae3d0c66047e18636135c36d408b998a022c109806d046a087c168811f196a32b464181c50be2083c1a387e119a53c2618683a08b173c1c76280968117331408f8c83011632d47a88cad038a17c4121820d041e0a6c14a841186760e82045c1190116331408f8c83024a318c7848cc90b1216142c58cd30bde3d5465681c50822083410782950699162e0368f0709ce1c5c4058803106e21ec43787790de6024c1948333007a327c64b819d1b7510462f88cc900da16bc208861b1e6a330402085bd0b16024a784c06d0b0a3c8c77c4eab88ba124204bc1bf012d0de6314863c81170de40458eaa9e0b1b043824eff8b92187a42fc13b02e5022e2f881c506f2084c107808b046a0b4408f8cb519060d1c6698cc50fc317c40e28213041a0a7c66785e105163c6c3f08ccd101618a442f437986f23312763c3e5066a3a9c7928ec59dd2202a6e3c3291e0a3c921bcc37919a601b40928c630fc2200c43d87791d8e01b404947e18bce390a1bcc3791989143623e840886f314341bc8f588a1b04947638c6286f317bc0e28dc7038a01b40928c63023e320c77f85c50bde046404483791992024c3bd878310fa1fa43fc880d1e121434660820f04223b1479a437980da024c0e2806d07ca17bc3c187e9101a0de4108829f199e178c20943798f0220dc3f087830fd220343bd887d0ff20ca41bc8f149dff331477f8f59995a3d460928c631ea23b1e01e8ec69eaf158c2a34f559d923d427a9c4ff03153c1678287c29ea301ac77b4f4f8bd60f9419483491e4a327c3e184e90fd2203420a4ef79dee39127a6c4c719a13d2e1f585c90886016c204840b08f6133c2a384fb1e9315fc2994eff9dfe3312784c04107c604947848c629dff071466685ef07ca01b477f820d041e0ca41ab8c9f1e92024c0028f23199213a40b987a310ba202420a85e3023e333c14f8c829e930a2c3c187e910c2047c641829f199e18a434b85e30cd53d162f18e429dff01b41f28119023e04946418c631dfe332420886170c363cd4660804101261dec43e87f91e113cd605b81c507d6016c204840b006e11ec2598f448823332403685ef01121044660844d0082187404985c70ef6334443e87f91d9d104666480b707ca07142f783eb0b92016c30e80371d8a04e41088e6306520d5c0ca8c9f02da13a43d28eef08213bfe79a8cd50c2e186c7a48cc11e463bfa7a4c3eb00b61024205847b099e) (ReplayFast.packedGroup 6 0x13542698c9719a2031e09d8ebe811704640928f3518c5001e0458ccb198a031c003807f195a01ec641828d00ca01f464f85eb037e09341f28167199213a420a8805101621f441b87f90f321f040f98329066a0e2466982f50bde3c446608153192e0c6c6688ecf008e064463141538276130c025815282cf01fc656807b19060a34032807d193e17ac0df824d08923a1408c813518c6059c64b8eed19a21f1426081f306520e2c1ef8cd48f8b16bc2de81b19e2a388c66041678276010c78140079996022c0d88081190633140b38cad0bd630b406380650f8a33240408c8300ca087c08f80071d1e0c323e2ccc51e463c2c3e2470f999e18a4666430d837e087c78f41b182ce327c6628cad0bd60f9403281b1199213a420a880310f61de418643478abe160a186cc2d043e3b2a0d8cc9f198a059c6568c2d00ca06c4669821f1d8d06c60328cc5185a059c6568f230bd60f940d88415100621ec3bc821f012506c60328cc5018e30b40b38cad193e0c3410f81b086631ae438141b189ca17bc79183e5149e024c221877b0f061e04660887d0fd220dc3fc880d0f823c6479286b9065205ac668838b145216f40d88f30861b3c8c1098ef6860f17242e38f4d1981059e6168085193e1c3c66480831906031c12185f1198a0194014811f09d20c1c0b38003192e0cc41c4838b04160c341e0828b07420a5c6678f411e890cc619483470662334a387c0c71e46020c6418085193e090c2f88cc500ca00a408f830787ca023c3c187e9101a3a9c7a28cd3199e0d1c1c4838b04160f0414b83a1061a0bac64b870909ca059e01e8306818f3314063807f195a17ac65a807d193e0f940328167199213a4387416780fe01ec03e8449195a32d464f832f19062a841468d9714f9031e66280c700ca32d46168cad1d92059a063cc2d0106320c08f8c2d1d92331461680c71992021464f84e900ca0c1e413808e818f32d403280c7010a32b4791816784463bda063cf23196a019464f8167195a020c6418c9f00ca0c1c08f8f2307ca023c3bd878310fa1fa43fc8787101a3d146678dc70322318c05980c7019209b42338df1088633042378ccd0b8a18ac351865c9be327040da85349b8f3c5479943078106320c7918065060e1f1608f808e860f17c41f280650ef61e0c3bc887d0fd221ec3fc8765101a1e7c7538cd30f8a110c660882709ca0c1c25e83f9179b161472148278f061fa44068eb88f8b325c09d8083190617c403288e705b6006474f86b903f607dc3848a7d09ca03c40b74717807a3bda183cc97060e33442de84c707f10c1e2e386b90db63d9c38441678446024c71d813d865e3c92056c051014d022e0b38119011630b46658cc5060e093405280ad1d7a209a056c08b185a332c0b38307049a0464056844719823a1409e4307998a046465a8307193e1f1405680a50892111c0288cc91982325c38b8827904e32b23e2ccb5060e327c1f281190426091465681bf00f217ac41380a70892111c30c86130c361f145e68415101620dc3e08f2503de0ca41468f0d1b752f362728cad00f204fc6e3818a8f8b32b410985eb00f206fc1f281190f8a105440588370f823c940f7832905160a346e58c828f8b332465a8cad0b16334c2728bcd0f8a2444579890d0d7216b415f87090e062a241aa82690d0a0a8a5e6c58b19a601e438e8cd10d72371c38448278bd601e40df8119003a007c0278c63023a320c0ce8117030a391414583291dd2202a183c3e5023201dc5e680ad014a209c224844700a233246608c9709d20c1a5e6c07707ca04641098245195a17ac1978f250f761f0c43e87e90f32203420a84e509d233242248531014e12f401c8051192e04ec0a747c59992330464b84c3196a334419384e317991c5e1f281c50be2083c194835719a6179c27387170f89209e194832f104d0c1e1838f430b5e16ec79c8ccc9bcb06fc09a813318c6320c059828d00e207cc501ce9701e920a626b8534904f32b40e28de48fab014405247c58986012c2918827105221f441b87f910de0fe42c486f28b1701e42c5470f865e280a183c13b098605cc29187a50fd220aa16dcc97196a334419382ff1521059e665808b185a0b6c1268cc51be211242238cc91982059c09e80a5003e014464b84c3138a08ec4e384af09b908ee27284e71da6062a09eccc91996022c616824d198a0f9464f807709d204f42f58415100a21f43cc80a50072014464b813b0986053a0b3cccb011630b466282db1be2111c66084491992093409a8c63008e059c75e8cad0bd601e40df83e50266320c059828d1ea60e2c0d78185031204e42728019082a3bbc3b641679996022c6168cc505b637c42238cc1026a318c023844919920f9464f807709d204f42f584151016201c41b886d0f821e442f581bf00ee04cc6418f0301660a34079816703e504f66628cc9193e13a403b8ccb011630b4126836507ca32b40e285f1041e0ca41a38cd30a163a9c52a8ae9101208ec387885d0f8a33443d1886502e61f5409e813b060e325c18d8a949ea717ac0df8329069207cc66987c31dde3c1a6f8c24d015a09346f88cad0c463d4c64f80ab009e318c0998c83051a29f4794834105420aa413086a314ce3d561398ccc9e533ca47494f53849a37c4656813518c602ac01c8051192e04ec0998c831e07))) (q (q (ReplayFast.packedGroup 6 0x17b4667828f03de1ef443687910b9210643bf805b18c6049438e8195033a320c05980f28e3b001c20c8c2d0842330466585c9018e17c465685ed199e0d5464b85ef19a6087c0648c9f0efe007c2ec806d037e0a3c0f787c30fd220343d240c980da04ec29040c79996001c6168421198217241f58419018e03240928c6300b61c72064cc2d018e332c0038419084233042e48621048632b42f5861d0d26084c1f58f2300da1dfc00f805b18c61e046418137051a0c34059837d0f763a641ea887d032a06e43c381870a4e37cc23380c88f03007c65685eb07ca06747498187065213943668f248eff0fac38ec4090816133c22e87119dba3d242a340c79996001c20c8421198217243108243195a084c1aa8c9700da327c09d852119a6031c0928f4b18c5148619a84ef1d123c92063c06d000e10846608ccb08321724310861d048632b42f581bf04263c8c0468781106e1f040f7828f1e41005666280c7196a00546568cc9199608742f5807907ca14842f78cd309ce025c366c7c30fd2203420b4521996a00546568cc9000e10ac616841d1982332c2e4841900aa08742f58079037e18742908c83051a07bc3dc887b0f961e7434980070832332c16c8f3d199a09cc7ad8c628a43001c20c8cc9083a3304215814f18590df60df8f62800b087425e85eb00f20cbc274813d1d161eec3e187b90f7e325c43e87e910f6217426c878710561f7c3d18cd102e605d438e800500220654290837d0ade0f540dc8119026a032463140c7818e33122f4c05101550fee33587c30fd221821aac5c90bd1031e00a8cad0bd601e40df8cb507ca001c20c8ccb043a059c61680c706aa165c2cc85c90b8a330466686cd19060a343ce81ef0f761ef443e886d0ff21e443888307192e04fc0288037016203d2183c5c9198216bc183804b07f51c46237877e8d9b332c1aa85c5199a172466085990b2e00540b38c2d018e32b465a821d000e1064366813f00a202b43e28037023204bc3dd80b118c621f4023827308de1e1c06546cd99960d542e38cd10b9216bc0638015195a32d410e8079000e106464b830705fe209c66980970d6e1c443e186cd0fd221a2413c4ff0a62138425987cf833a061a1aac01502ce30b46568cb5043a17ac03c81bf000e10641aa8c83051a07bc3de886d0f221e7407a80b30efd0d5600a8167185a001c20c8355026602b23e2c07913fd0d5600a8167185a031c6568cb5043a01e400384191996053c1aa8cd3012e1f0c3f4880d0266029c00f819d0bd601e43d2c3e5030e1e7e272841686ab17bc27f861d0a6214cc1aa86b90d7e13821aac7090e060d543aa85610e9604cc33f8dda829f015409980a6818f00540b38c2d195a32d410e85eb00f2001c20c8ccb193e0cbc09e87bb10fa1e640a780c7192e02b408c8de4818f171c66885c919820c1c02580c6829f00546568079196a087464f813d0f861fa440685eb07ca053c3c1ccd309de105a0a7c015195a01e465a821d193e04f43dc887b0f96059c61680070832332c2f7861d029e320c14687830f3b04743bf47838d26001c20c8ccb1e7a0b6466682730eff3d74631414f800e106400a8167185a04cc0a78cc109830154053414f993e32d400a8167185a001c20c8cad00f2087409e8133015a325c09d85eb1d1613943dd887d0f32012c29884bd029d08462b48d8682cf001c20c8ccb011210841278cc10b9218842f7821119a500560038419199607142f88167199200540368073185a320c122820d020e02ba0b3c007199610ac20e8c2d1eb2330200accb5000e1064665801519061dfc0b38cd3098217242e385c51982334466684210e2230b4122836100a2013c64b832718c60bfc23784851795059e66585f1038a001c20c84ff06ae083c3848213048a1654616861d1e46047c0b3477f993e005466585f1196a001c20c8153185a09147ac86211d3e33042e28cd1199a02ac028804f192e0c9c63182ff08de121454941539906332c65a8007083210847918235023e330404683eb0b921dec43e87870f32054c2058df300b6119c631808b8166032200acccb000e106400a808b19a613042e48cc1084230b412281331bf5130666585f1000e10643108245185a10842608cc08bd3135478944c1800e1064108c211050733542c08534842332d426a84d3192e0c9c66882ff0e222a6a045cccb0be20714003841909fe0d5c384820f0b2a084c122861d185a10847918cc10116059e04687830fd221847938f46802b332c2f881c5196a0f940038419193e059c66985e709de0ccc1088c2d048a18841068e9f0b5e171414f8cd1199a333c35b87110c521bcc435887110fa1fa442387a50b1e00540b94211866613bc2f380070832332c2108f23046a33041f585c90422102c789805b192e318c09d812502e602343d1885d0efd084619984d302a633443ce86b70e221fa443886f282cf332c2f881c5196a001c20c8167048a3d64310820d1d3e33042e2829519a233341088051009e325c1938c6305060bfc2378273090a2e4a108c007083202aa0b3cc9f199617c40e28cb5000e106461684211e4608d466083eb0b92387c3108693011602343bd87810ef221f441b887b0f321f3c3cf815308163c4c02d8c6302ce0ca4108828b1e7a3d5416c4167993e325c09d8007083217a40b94153897a) (ReplayFast.packedGroup 6 0x1411b8aa110ba1e8c0b984e502da083445f83e508f6223c641881f0fd21db400c8e9d01da3d44631481f800a20344298f45103e39da447c0050bba0a7c66786991dae181a058c0b119890dee00285dd08f620ac1bd87c319a21fa47578853198216d4025879b9dca0a6e6f38ccc8163084c64b813b196a00142ee83e508f617ec12880b119060a6c22280a3198216d4025876519a6223c2fb8aa110ba1e6c3d188e709ca10540b9880b106e214473b83690299239e02580050b6a17741f287a50c12213c43e87f907f2131c778488f992e04ec00285dd07ca0ca40fe81f5154221743d1817302da139444780ed01de390c46687671009223e65a89b90522273440fc81f199d0a6e64b813b000a17741f2847b11ce3d7463180431d3a3b9c3b687e9101a14cc2728414816300142fd8251038a084c64b813b196a17741f2847b02660a6c2228cc10b6a012c058876519a617dc72e829f199e1a64303884f109a21f443d87f910060fe420a84c709ca3bc23b2c3331d6102c600285b5042617741f2832903ea2a8442e87a302da065408b80b11c862014405887d106e1d9442880190c0e233415f888e954300142ee83e51012104a14dc0050bf609440e28c97027632d423d80a705b6007402a8cc10b6a365c550833319a617dc35c8e5d15961c14384829f05360db42b28ccf0e962ac434c87571591365e4e08213065207d453e8117057e0654303816d05aa2132665c5450a1d30b62b58bcb88ba122a31ec1c50c792e4e79b870693ff132443ac83b103721fc40d48718d2a181a435c3e30b6a3aca434cf3b0819051e35d8547028e12ea433c05f000a182476f85af0b66333466884d91d6a190c2064639800a0f8c2da83f70b1e181c31c8f6890b70f8c1fc4855800a1e9440f832906ae333c65685db106306fc0f8482b837e177c78d47cb86521f2c79248278d6a39da149c1bf1e8a0a4c78747cb8f861fa43e5481f800a1c6c6688cd50d721ffe39f87028fbf1cd438347cb901a104a3e2c085038a0d5c72e47a5800a1c6c778479d901a00142ee8e428f070014707878319811e662d987191ced1e3608680368f0700146f78609199e16cc3438eb519a11e060df8ed08eff13c429f881f10ea20c2186c5df06191c76002871b19a2335426b85810a5d15d62ba881a8e1f16cc3868e768d9b177476b46b5909a21ec40184128c7b17dc433447b998a30b40368005085a17741f2847b0825189e13d83a08b73365473b44cf8d1e37d2249c699199d11ee002842d04723b3219ac69d0c0d059e3bc808c82a70c9c17f8a8c8193093c31040158aa637e2003c51b15c1001600a8065198a0f9466580c9185a01f403f807b193e32b464181bf0bd600142f685ef199e334c14984ef066a124a002c0c9185a00146658007198a09347888cc1083a33247428119083218842e28ccd0c46005403d8c8300fe32b403e8c9f00ca3c8414685eb037e0f940b3885b10c221b43f488070f7a1e4c20b81f302a305ac07c4005998a00540648c2d00fe32b42f5807d193e01941f28ccb196a087409e87c30fd220340028cc902a217bc3c14005802a01fc656807d193e006c0158cc5000e1064665841d19821724204840b08ce00120a8c01500ca33140648c2d00fa327c03f8cad196a087409e87bb10fa1e646658153198217247578e2306aa334425e8c9702760bfc0a84153802a0324616807f195a01f464f8cb5198a17ac03283e5043a04f43e187e9101a1e0c00a8065198a0324616807d193e01fc656821d027a1f0c3f48861101a01ec641828d0bd6332c0a985c5199a059c6678ebb0b2a0f943cf870282cf18a434b866a82a700540648c2d00ca331403e8c9f00fe32b410e813d0f861fa443087bb10fa211c03d8c83051a17ac0df802900560f940038419199618740a986b50d7233442de858f19aa1a9c354870e82a71a4c2d686270cd63c82064c01500ca006c0158cc5000e1064665842b0842332466085c906aa10242058c97099e054c2ec85f10bda17bc6568ccf19a606fc10f828f019207bc64f87bd010221b46418791023e03d40598c6308f61c420a9ccc5000e1084660842b19920054015801b1996172420c840b099e10241aa8c9700ca188430e82130d26054c1218cad0bd6059c66980c9193e0204641828d023e0c343dc887b0f960b64388847b08f23d546314167802a01940038cc5085633242108cc1199610642e486210c3a054c1218cad0bd6084c015801b0816133c2048efb19a20f9466a81bf0d26119c35386a9199e333414786290b7207bc3dd87c310fa1fa442a884710c218f42c7866904e61ad439a8c630e0611ec7974153800e33142158cc9002a01940b380850106054c64f44938d9a07ca247c45d0a8d031e24785430925005666280070832332c00a80c7199210ac20e8c2d1982093402a80aa860f03d4079c87b0f19031e1f280070832332c063824d1d0a17a40558c97007201540278cc118c603cc2ec85f10bda17bc6568ccf19a60a3c183871d193d0de613985bb08de0de238ec1191e520ca46f24307837e0f9403b813b066a07cc3dd887d0eca3a747b240f3800e106466586230d2618842d785c5199a09cc23783070ffe20dc42b863d0c523c82063cc2d1996001c2108cc106aa325c06385f1195a17bc669821f0192327c2ec806d037e)) (q (ReplayFast.packedGroup 6 0x17741f283f9098a1f0c3de87bf0fd221b442e880d10c21e443d18151051e333c39f879f0e0d054664b813b08f600142ee816f02323d941f28151082d05be00285dd07ca05bc66784170cde148627287de82df11ec39f8e530e0e16542728e2302de149c0ca850387be06e2262c47b00aa0fac0df800503de0a3c1468ccf19063ab472986a500f616540538409025e11de22e848287f33a3455587bf10ba1e8c0b984e50e0e1d54299432d800a022c656832d000a11ec6648cc50526107c6608eaf19a216cc02a83eb0832010c0458cad037e325c2ee821308ee327c09d852119a6131419483f919060a340f787c30fd2214c30286990d3a333c66a8ccd0e7e173c38384090a03158c73d43f988f6015403d83f9014d131623d8213000a17745568e8d07061f0c55e87e910a618141698de5139911de23d8213000a3abc66885b300aa0fac0df807d014e0fe4641828d03de1f0c3f488530c0a1a7466685cf1c6a102423c871087f304cc23d429388f6010c664808b195a325c0028cc50bba0f9414983f9193e131423b8cd10b661c346698cd5044212fc5278501199e111419485f30e7e330438584c70a52294a280c0050b6611ec5278e8d088a1eec660887d0096131c6ec4477800a088423b44d18be61ffa262c0050bba0f941098ec719a611dc66885b3097e3354667873f0f3a1fa43e18e8d1d5a0ca434987070c0e13943c4884c88ef11ec7578cc1009611da25fc1bf09a111de00285b50bba1b343cd43f988f6332464b83e5000a01f42628493198216d4025847719a21c342638cd307f20d2427f87fd0712062c42e82f50272369223bcc9708f6332426284931982012c00281bf0bba0f9423b8415100a202c43e8837108e1fe43e088510a02088423d84931982295427f8cd30dc212fa280c00504423c9223bc47b199213142498cc1009600142da807d07ca139428083290dd20e241c5818b19a60bd409c86b908ee14bc25e8da28a03001411081bf000a177414a81f0898b33240df80050bba084c2628cd10b661c34669834909fe1c1c75d8ccf09a30a3c34c8e32898b11ec1098cc9000a17741f28eaf198216d42628415101620dc42886070d3a0a6a262c213037e00142ee84e5052a3c940f783290dd20a3c5c98cd2897f18e466a4293811632b466282931991124e02a844506c10a4e1498005065b088452d4295800a1774760429388f600142ee83e504262b2c2228cc10b6a209a045c043192e0014662847b00fe090431e8cd30116332421484e70e263c1c401880910f6217441287a30a461314668829306520d1442f8c9e852711ec120807f038a001410785f5199e33541c5875d0e521344579408b88f6010c120807f198a00140458419083e02ac02a8cc0811711ec021824100fe18f46698c97000a3314045870d19aa33447578cc10206327c09d8eb1065205b61ef838a8207001423d824100fe18f4669870d19a207141a28209041e0e241c585f5061e0f041d08295018d022e23d824100fe18f466981c5000a17741f280b1193e04ec2778ea7100a202c404887d106e2174423885110de1e8c0b983290412083c2fa8ccf02da333c669810301162ba2058c47b048201fc31e8cd3038a00142ee83e5068a082410785f5199e02c427284fd082a37d4402880b10fa20dc423885110de040c0b6ccd10b661adc30186f10cc2242c2c7410388f600142ee83e51d5e242c5568af719821bb42da858f0cc2180a058c28b08f606240c58195003e029408c810319063d144038e9501f1022e2b28df4808733140588cc9196a325c00285dd008632b4112808b193e13a4745408b999211ec00285dd192e10a465a871f008632b4112808b198201541f5858b19a603b443d8825109a18243cc8edf0b5e3344666816d09ca140c2808523097a21a20b6c6b907d600142ee83e50f9611ec03e80050bba06240c5819d0066320c1498ccf0be618ac2d640ed800a17747344043800a32d438f8429192e17741f2847b038a01fc0218cd30bee03b464f84e9082a202c4018809106e21ec42e8851104a1e8c291885f09860ca4660820f1cba0fac109878281db325c65a804319a617dc23d807f038a001438f84290bba0f941bd87c50426022c66083eb0d6a1e0a045c04b1c1e36544354043800a1c7c214847b09ce3c1c402880b100621f441b887b0f0e214443788250a46149425e84bf098a130c6688cc10ba60fac02a840d08ce11ec02a847b00fe00142ee80ed014a3d8408c813318c6320c021808a81db001460782130c12182c2c486990de61bc41968014816302c464b8cb508f60014662841f19823abc66882ff064e001465a847b198a107c6608eaf19a21c6c54d40b1996a001466285dd0162327c0768cc10b6a05b465682250eca334c27f8ed71cee181c76088550be6124a366c6cd00091d961128715012e0b6e717860882db325c23d80b1193e03b4660807d196a33140b6837b05b6334a268c69519990dee0e283571b810b6e64b8cb501da33040b68005196a1c5411b8a5a82db00142da85dd07ca084c0b68cd30e2a209a0b6c213000a17ec27f84d10bee239a076c47b1d5e111416d40b1996a325c662847b02da32b403f80b101d905b6002822506f503b664b813b196a11ec002823706f632b45278445198216d4025876519a607142fb820f0652) (ReplayFast.packedGroup 6 0x18061ea8e7c83e706f46f6419b831e066a0eac1bd03a906660c78198832f063c0cb41bf837e07ca20ac3e5082907be0df81ee8b871c9c39e458f8e4e1ce22c5c7270e6d105e1f284168b0f1c9c39d453f8fea1eba292c7f50f2d102642184088a47210c42045218fd21e4a1bdc83706f5143641b880a89cf20dc3c5441390ca104a267c8650f29101e43f840687f321fc1fc44c590fe203a205c883081512fe44187d6897721b440b42e590fa0b9212fc87d04bd11ee43e878687ef21ec1fb44139096170a207c8490b1d103641a853e881720b429f4409906614fa203c82f0a7d0e663f2839887f31f8c1cc42e58fa20b9212fc7c704bd00663b4801887ef1d8c00c437b8ed600621a4c0731e890d1603c8f24866b01e4722423184623842196c0831bc509ae0e3826a841b0714106420b838a082a0f4c1c303d1079e0e181e683cb070c0f24209838a0822179c3eb08190b6e0e482f285370fbc25d429387d61022141c3eb080d0896042837a836315a4267416d810a3af20a7c3cb1c09022e1f58dce80870e7c1ce835a800b33140218079195a08940458213000a08dc66a8cb5068a05b2045ccc5008601e465681c500e6320c23d822500fa053c0d8808b014a03f4083820d0412167c0bd8036811700140458419198a0f942ee814f09ca103c405883710a2010c03c8cad08f6089403e81b106f6334c3878cd1100a21f43fc800100aa013c6608c630b6a0fdc237829a8363022c20c8cc507ca00142ee814f09ca103c405883710a2010c03c8cad044a11ec1208cb503620cb476f85b30fed053e662804300e6320c23d822500fa053c099819d052602920a7c08b198a010c03c8cad00e6320c23d822500fa028c0ce8ddb03ea0622045ccc5008601e46568073190611ec112807d011606c465a8241068a37ec05581051d25022e141856309ca33140218073190611ec112807d000a0b6c664808b065a107c0a78cc0865b17741f28edb081d0b6e272847b044a33140218073190601e465680050bba0f942888429081e202c41b88511cee383c6f785af1982333c1f58055053e102c3e28295895e1412141ccc5008601cc641847b044a01f41418dfb01560414149c01f030d0a0e1128cc5008601e4656847b00fa01cc6418e9b03ea04cc23d8225198a010c0398c8300fa376a0f8c5df037e0b6c0f84225993e010c03b8cc4841f088425f41b1800a1c7c1078cc882df173c2864103878e360a076c24100fe07140d88e3881630bd40b1408b88f600142d985b519a23abc6604043998a11ec00280b100863324214871f0e261c6465a8cd319a2335407686b9195a13141108f4e8087010c66280050116106420f8cc109aa0a0a076c07f048218f2045c043011602c46628103195a05bc65a8225193e3354076887b109a00142ee8221097e181c6678693052a3ab211dc7e90f85089623d8051000a01f409f8eeb19a21c3466983491e7d05be04580050bba0f9438d8715044a33446698cd50d721ca4666816f193e20ac3e187e9101a214c20a860709ca1a542688cce82df022c23d80050bba01f409f84ff02de134443d8ccf109a21c2081c47b008602c40288cc5000a01fc0818c9f047632d4120863d0bd2334c222870d1982334426b831b0712058c19481391d6108ee021808b0162001466285dd0e36334466a823b101620dc4288729199a08dc19a423b800a17741f2841509ca1c72081c0b1000a040c65a820f8e2a334c2fb84ff06ae1e920a8c225105502c60028cc501623324214847b008617741f2815107f2083c002842908f617741f2807d027e08ec149420f800a10a42ee83e5196a089435a800508521774107429d879a06e20b7c1bf07ca1ee440181f10d9610520a8ccc50162332423d804300a232b403f8151196a090431e80a519a6139c574816f0a15054605880050bf6331466484291596112c4888cad038a010c2ee83e502a2327c274841515d2202c28588370bee214411b886682a302c46628cc9195a010c09f8151101620dc42880050852177411b820f8f323b7c3fb416f868a06a46dd415188f601fc00284290bba0f9420a8f0709ca334c1ab818a816311ec0218cc501621064002841f1982135471185cf0a6a333400285fb0d3a2bcc2c086b2816302c465680050bba0f9423d816f106e202c20940b1811611ec00285dd07ca01fc0a88cb5048218f40588cd3193e3a9c405883710a2180c23d824114b601fc486800505721a645448ccf036317d414e82970822083a0a8c08b000a17741f28237104d022e23d80050b5e16d40d84043800a331464b8043011632b40a88429065a1c4c38c8cd319a2335435c84c5000a10a42ee83e506520d2464f84e910be3aa420a44c5800a394c66781bf0bba0f941108699051e12fc0f785870f861fa44068861082a1484334432d800a33140a88429011632b402185dd07ca11ec19683f9993e13a4149c29308290cb61968cd30692001421485dd07ca11ec0b788371016105427287071e6e08840df8def051e38c2196c47b000a10a42ee8f070527202c41b816f90a21f0456581bf0442296c30581ef01460afc4e64151811632b40218cc5000a33241498419083e330419686010bfa001423d8eaf19a233543868cd3192e3bd464f813b02a20ca474687bf10ba1e8c0b984e51df9054664b813b000a)))) (q (q (q (ReplayFast.packedGroup 6 0x12ec39e808a81db34f407681510146026c20c84c319b6014c22588490b9633e40f385bd1a1a087438fc70d088d16f60768d2d0832130c66d8d611bfa0c5c6b48c9d0b7a012c415444782663252076c151083204642238d651aa61a7c2ee876f192a01cc721850d10a204d438f8c81046e08840598d0d19f21ffc0768d668edf04cc0a8471f8986336c6b086390c1635a438f8dfd1a191b2e6e4884f0c0d130e2618ca70de6072c0a88d61026a3204144826f0d96028c52246cb990209bc0e582890d951c662578f568987054409a81cb1ac23204144826f0d96320413781cb0512059426181511ac2111c0518d3d0a163594274822d16a91b2e6a98a67084634f2261cd2d009a17040a881191ac204cc09a8c951aa63204217826f08d602cc3e84415826a32020f8c8010ede07520a8cd6102a234f438c87b919b607c401c805500a2013c6968c9d19021074261826f108507c60a8807d104a35840a88d3d0f7207c46b28cdb00fa10542e087ae882b07c46b28cdb0e3201f436587bf082a34b409f804d193a1f0c400876f03aa0bec42080a48d9707c46b28cdb05ea1b2a3e1c4c310b51b2e38c807d014a029c122844719f234b402681d50f4a1ec220ac71900fa1f0c3dd8805014a091467c80790bd60d1436584148f8701f46d087c30f5f1ebc69647c3809a216c25e84c302c632723dfc07d0f5f111c05341f199b61c642ee84290b6e07c43d78d0d0e3e1824427884d1b42372470d8231193a04fc0588d2d00020bd417e816309b235a2000c1d50002390a0f8c03900aa01440278d2d193a3204261826f03e11ebe2db84290bba1c643e3824119f2354c34f87af0c0d1ee669e81511ac2014c3df8d650f72343412387c68f73014c3e387b9047a33e23dcc71f08521c643dc8d528f7f014c0a8824b0f8d1c6610986f319b6014c3e346f3845a08541148d6519f205b468641f1845a10d442141519a7a05446b0850b1aa6329c64a81230f8505460f88c81009e01ec05281f11902329c6b0821302a2336c37984190e3233e412082451a1a359438f85b71a7a01dc27485dd082a3b5473b4719883234f40f5815119b6084c2f5882d0f4a09344268d650b6e2152379c1f1190201ec301c04f014d13062f686f282a3084c05b807b048e08f41258d0d19f2359403a85df02a20cbc38f87bf0fe63a1c4268e0f1a5a375409c817309d234f20f8cca71ac2211c64a860300f607c42608d2c83e302bc109807b01861c64425826f19b6091c11e824b03e23432425c0a714ce014c14441f199f207c46b248438b82074c6cc885a8e3310bc6a946039a7a35846538847192a210c425841900ee13a428589e10e3235942ee86031daa105238cc0c3088e34b46a9848508d62862301c07b046e08841168d0d19f2336c3788dfd1ace35a434c87190c05210e421884b8252354a421c2130832329c4218cf910963434123824d19b63594022826f0b6e177c0f98dc9109e215630388538d3e354a425c365065e0d7c4de4843818608f442148498be2172c78b820d03ce040c0f24847823a329c6b08d3d0a161f0a421ccdb051209bc4db4841849a343241bc2af136d20d6260815100fa329a419c5631d5520be1aa8d2c905b14440b2850b09d233e4686835f065e2a9a415c4c31c92216a413c053014907c603a832f03e1209620c80a6903f01342db8607109e36846e48e1d03a6119c1368ea08163013442d81d5097a02c240bc7d9067120562f58079051e08ea2dcc5b50b721c4a409c29f101f17d46df46f1853e1bc2406c03702ee045a3b4c7690e251dae235876b0e251f7e13d862f0fbd202e1df83e09013011c2358782900715dc203883a8f0712a440a88131b42386c3c147ff80e60d241488f408ffb17dc10647fb83220c9a3fcc2ef1ca11fde35280c68a831a0452c40f984d216b207bc5410a8a1242005c0f9001603da3fac4d905e51fa62ee85b51db11f962b581a68fc718cc3efc0b904d51f5e579851915cd1f460658da91c3911ee146812300e202cc023846b01ea1e3c0798da108f6204c70e80cb09521614162870a8f97117423f47c780fa0292301c5b30c051f0e27489c68f8314644e347b98d3e182c3d7c84d0f4b386c19a41f18b6a1c7c0f847a388ba381a0acc15902911e862d9871b0c111c4e02387128f3f1ae4268479d8b7a216a3cdc8311d8a10523ccc56b0792069a3cbc28d03dd06fe2f5828d037d006600c80f48f2b1a04063470b851a1c2a39bc32f0e6d1e4e17481488f2337443d046f38d4e1872054c24500fe02a2198c5ef066118363798cb9044232aa00cce950031182e30685850c151e2e26c8d7c8f1315b40d3478788c20302155c3c705551e0e5e68e1c8edb15ac73d476b8ff612ec34f84a88ed3365439c47659b42216a3b1c51915891cf623384a88e7701c414685df03dd1ce62da86068e6f0cd476283448e3b0a3405985eb0e151c4e2358e128e1b01cc386423b84760cd2388c5410a8a1232387c0cd006d1c3619a85eb051a08ea385c0f51d2e07ba11dc80d047607ba379c237043a32c2378c5f504191bb63768cc70836330a376c42f084632fa0dfca03037d1b862af8e7a828f361c0a346cd81023a6a35bc42d1d491ad61118e3c841f177c10746698102372a31ec1c51b8518e62148798861b019c18643798d2e0de209ec0790279) (ReplayFast.packedGroup 6 0xc5c69e8c95193a109c01e83491c52023a000c0ed00e6012c0008213089235941108cf900fe3d82039c0010426012c09a80ae800334f4025804f01da000468680730bba17ac6b28cf9089209343dc4073809603b40008d0d00e6359409a8e8480e716e4039807f00f633e464a873b0fe6213405440738096013c0008d0d00e602ac0538241025e33e46a98c95084a1c32039c5b901da10642228d531a5a01dc03980ad1099012e03a8213000234341208cf9049a35942ef824719b63204022826f03e6372442785b9009502a66a980778d3e109430340759aa63204076807500ee02a40558419088a112469e8d2d1aca1a7c2ee8768815301d4640805500a634b466d828904de02a203bc12900ca01fc03d8d3d19f21c7464a4075990204a407680011a1a01d402a84450156019403f807b1a7a33e464a8215044202cc66d8d65037e172c31183290c420e2c2f683df0d5d01d6640812900ea329c69683e3008e11ac03b8151192a02cc037813b00fe34f467c841b08f504ee03a8ca7190217a40558c9d00a604ec66d81bd04de0fdc3c280ca82a304cc057407781da10642248d3d1aca01dc34f878280eb32040768075092634b40a884190892354c6b281290ed5054664080ed00ea124c696836100a6336c14486f304de354c054c46b090a2d4a03ac0011a1a084c123824d0482336c6b28cf90b6e177c2618dc9109e012e6a9869f0c0e109469e400181da00042248d53082a012c6408129088e092c03a8cdb0512329c1378e1913d234f402a841b1a5901d60b28d5300963204094841500020d94125824519b60a2467c835f04de0cbc4f2404b882a03b4000844906ca013c0548cf9088e092c70c8ca706be0cbc0258d2d1d5e0d546b481531939012e000804f088e092c66d85c1082a03b422480a919f217640a880750f76372402585bd83223272223c5bd082b10543028135088d18162ec800106ca03b47ac849319f20d7c653832f1495111e64085d91aa634b4242846b14a11056000824519f2111c08c85d902a201c438580b3082917660008229043a336c3b78cf88b7b03b474180019aca00046a9423180e208c2000c0ed00021c6c6b48eaf1a5a08dc0a8869f08621ce44268d3d00e602b63d28cf880e710c434f87691902013c39c884d1c3601fc7218073192a04bc056415182a21cf46b241518bb203b42248d5302a2084c11486210b96336a0a8c15105fe33e20a8c0ed089217641b2807f1eb209143b78d2d0bd23a7c66d8c9d064e0bec5b4841b1a7900060008cf902a20bfe2f58d3c82a3054417f44c3808a09bc0e9415181da054466d85bf0b82130a0a8c1511aca000467c821d06ca03b4125860b194e0d7c1978b7085ff05446b2800119f208741b285bd194e0d7c19780750f76372417f8cdb04962dc217fc1511aca000467c821d01da1b346968eaf06aa35a464e82ff0c091b360008cf9043a013402581d3193a09bc304c191190116f60a88d65000233e410e80ed1a7a01e42de8c950f2e1eec6e486091a5a182c66d804b009a32740ea8051027e0bd417e816309ae35a2025c04b05f60752305c44900a6092c1b0460982a235940008cf9043a03b47578355092635a464e824b05fe336c302c04903a916f60a88d6501da34f4224800119f20874099807900fa029c01c8053009e336c640826f03a61ec43f98e1b068a0ca436684e5082d01d603a832f106105460a88d3c8b7303b42da85b3098734b47578d6882a31ebc0a8423181660474385415181da08c46968eaf1ad216cc222800119f201e42ef821d0c1221343f98151106908c60008cf900f2177c10e85b5083e3b62000c0ed00fe1c7c6b28237000210642228d3d1aa634b42ee869f0b7216d464084c3009e1fa40398c95015b207c052823d19b500062de823d19b6000417d8c9d01da0bf46b48eaf1a5a01fc056871f1aca08dc4298d530862182c4278da10e261052000c71f1aca16f411e8cdb0b6e08c40008c9c846316f411e8cdb0e3e359411b85b7046237244278d530d3e181439ec5dd1a7916f62de807f0bd2327439e82ff05f635a466d80530f7f17540f3473d80fe1c7c6b28237015601540298d2d0e7a336a38fc5bd00fe03b422482450ede17c42f48cdb1d3e32741148d6906022daa2dec0ed0e3e16f46b28449048a17c474f45bd81da1c7c7578d2d05ea01fc11b85b50e7a336c029823d0b791cf62da804d03aa3724429884f0c1610c46a9471f85ea0d946b4871f19b60c9c2df80019a7a01fc66d82290e7a09146b280010f5f10946a940018bba39dc427884d1b92386c000473d81da01442f480a5089234f42618d648e3f35a403f8053047a1dbc6b282370b6616f669e80a50156130e2ee80ed0832111473b8d531a5a21342dc8e1b190204bc64a80731c85054639d844681db130c66d81511ac234f439e8d65085216f40768213047a1c7c67c45bd826a0542076c5bd1b1e358469e873d1aca10a407684c319b6014c0a887b919f21ebc22347b980fe02aa3d7c221051a2d7a39ecd3d1ac21cf42118d528e7b054422384c319b6092c2e580ed1a7a054408c81350e791dbe125805300fe212239ecc8101661ffc6b385ed0c4116f60768d3d0986336c0298151023235840998135192a354c6408073084616f46b2824b0b9607922dec5dd0d3e390c40488071a5a)) (q (ReplayFast.packedGroup 6 0x48403380b119f20174056816d027e17ac0008c5d00d60234033819d0f9e36ec27283290f3506fe0008c5d0006019c0588cf900d602340df82dd193a017419583171ad2079c2d985d71a5a010404986b70ef6368442d86c914910b760018067016233e40008c5d00d6023438b41bf8006019c0588cf900023174035808d1a1a05b416e8121011a019c0008c5d065604fc6b4871b0b661adc020803b1a5a320405b8dd48243019c0408d3d000231740908d65085a05b400180b119f206fc0008c5d085a0234035831705bb1c5c64e41bf800231740338d3d02423594216801b000602c467c806b011a079c2d785d70baa34b42278d6900822da404986b70ef61b243b2416d8006019c0588cf9194e023439b8d0c8243000c03380b119f234f42f58081194e000462e806b0bda172c0908d0d0c4210646a9812b0d6904862e580670102329c00180b119f234f40008c5d00d6023443986931aa604ac16e408d80ce000c10980b1011a33e2058c0830de10236000821f18b9019e0008c5d016233e404680670432048402e8cda80cf019c0008c5d05ee3252079c5a30db5019e0338d2d000231742198d5280cf02340588cf90002317464a806700be04840798d6106aa35940df8cdb007e0bfc0b68001023e317217fc7790fe60c320dfc0b119f2023402f812101e6358426a8c950bae3bcc69e84190e19048604680b119f2000462e82190446089c66d8d0d015a3592079c08d192a000462e82ff1aca354c09080f3037d0bfe0008c5d192a110417bc11f037f06fc17b42fd9ad20c7426c82d983d2039c17941bf816233e40008c5d192a1de43f981bf061a35920dfc7791c3602340588cf91aa603cc19a8d3c82db05b4048413b80b20792046c08d193902d63ee84f4811b32540588cf90002317408f821f007a019c04687790fe60bfc3cb40b18002317464a80670006047c0df83071aca02c468680b504860f5c6b4813b193a0b6466d85cb10e50b6611585bf06020cba09dc3071aca02c4686800118ba0b6466d822b02750b6602e80ac82770c1c6b280b11a1a090c05a81bf0002317464a811f00ce04ec3da8ea301221064311413b800606fc1838d65016234341eb8d690b7e0d22058c3071aca06fc0008c5d192a047c00185f500ce08d41fb8cdb007e04ec3bd8dc90162329c17e82d91a5a0bec2e08c9d0693130c30440b1810a0c1c6b2800118ba08d41fb8cdb007e3254033811f02761dec6e480111ad2171c6d081bf000617d40e282d905f6327409f861d083202c4640828904de04dc4db40b18692015c69685c101610fde1838d65037e000c2e5823f10e50bf60008c5d046a172408f8067007e0b6417d813b05fa32743bc8d6906aa136402f8e1b1ac23bcc20c8f011a790f5e2e3824310e50d8635e82da8693015c1f584d9006e035417942d98002317411a803f023e019c046877b1b9200446b487791c3607542c28d7f00023174033841905b10c1e183800118ba08e40df885314b10cbe0ea87b51d460232195c05d0baa0c740f343079a7a000462e842d0bba3254033811f1d86084c17bc001012a3172172c5b7098501862eb806105e506fe64a8003037e35943538d6a85bb000462e8427016a0244715877b0ef21df42c28da11c3612ec75c84ab09ca13a42b78d610a6614bc22184bd10b634b20dfc00118ba047c11c800118ba019c69e842d0bba392a076c26b074102a6319826a8097168c2c986da800706fc0768c811ace000c6b285db0096000462e8d53015234f216cce431a7906fe0018d65000205b462e40ed800635940008c5d01da05b621f8d5281db03b469e416784ee0e820a8c4d91ac218e46b440ed80023174076803d0b7903b60018d65000231740368d670bb6012c77c400380023174001812b1aa5000e69e80751ace34f40258003102a33e2001c1511a5a359c69e85e300023174001804b010603b466d803f1c5503b603080ec82a7017c3c541519ace34f42f1800118ba012c0208e2a81e7000462e843d086620bc6b040ed847e2122009c5e50f01000e6b38c950006386c0098d3c8007000c68680b50002317408f80670096059a05ac00118ba00e401f803d19b63274056c2490b96002e18b81e68007000462e811f0096359c0058003008200f46968c9d06aa35840568779012a10f46a940ad8002317408f829100ce0c1a009c0750691004617e80ec8017359c60f8c1d00960a440008c5d023e02b4033813b0ef61de442c877d0f9a03cc00580f50026004405a81510d36354a0a8cdc905b20b740a883a507ae156c2c7888511121f241fc87ad04ea0bdc0cc81d50656162417241518cda163433740ad8002317408f8d670522019c025803b016602b409dc001011a3172076c5bf03a902a601d81271c55023e22f863480ef0b9c1ae4069812238ec0f7404b9ace000462e804b0152359404780691902016403b408f8832084c0008c5d043e08ac67c8cdb0be2172c31040698152359401c800118ba087c11a822b024a33e46868cdb02da01846538d2d00d2023c3be84bb1aa6000462e81250d3611ac25440ad860e1de2054c00104723172025c00118ba012c03bc22b19b501d60008c5d00e7109c6a9404b800231740398d0d0096087c67c4073800208d462e404b9ace354c109800118ba04ac11c8d650b9621240f380650106) (ReplayFast.packedGroup 6 0x39c0c949e184ce019a485c1df0b59239e0c8831e90af19cc33c85ac8f9f075c12c467584c20a022dfc6750cf616b200ac727002904862df81208ed7174c3b544e9877613a23cbc55110ad1d8e04087ce84bf147c3b1407180e21e5a0e0c1c104bd21de2ad887681270edc049481f8be6207a45fc07d1cdd1cee110873a90db15ac436482d862a20b23fac5d30fe900f6125803c8a130ef46ba88810ab621dc0cc86dd02ca1422447c3cf0d16220e0fc886290ff152c24e857890fb022c0b7827e83cf20242e881e710f705740c948798522190243bc3bd0b1d21c60fa8e708127155c049486f8ac20f2c3a4476b8ed60a0a199c55b1aea22040cc83330b1d21b61e68115034d21ae2a98576861b0ba418648698eae380a3ccc1810f31219e700819890cb15543938579002a20e432f8d751cb603ac0cd485f88ba196c241485d8aee216e6fb858e90af144c6c24067878e019a42ac56d07a21d22429c53b0af1214633e8e08909f0e7c425c1d705010c3615182a7016e0c32121c243064121260418e5e8687017c1a184aa908f196c39848438ade06e2420c777033520d61e7867f0e8d1e261e88788905f17343f4482d82820d823fac05f0fe90c0622e8718847701f46eb41f180f208ea090c121060207c2415c04d0b82074a412c02b1c8d20860fb82a0847717ac11d41f39af607ca40fc62b0e7e1a94348480980b22022409c781064520262e8827d03c9201e6bd81d28f67170402687b303a520162ad819a900335dc1ec470b8d322612365c0710e150b9617285b70d950bee2ad82fa8fff1ffc40089e705662822400c2af057a27b23ffc9e313f20b244f9471380ba1c4a107c079041d0b9611682e48fd318ac71f40cb8166047406547dd90ae373470e47d18aaa1d923e6c5f104190fee1fd81ee8f870ebc1ec47b9884238aa3d7c51b0a3a284a3d3c1150f2918c631885468f4305e40bf80368f3b142c28784af0a691e6e257852909b91c4e18e87128f17099c153478587d60fb423f47838c9218fc2d647818da21b5c2d6477d8aa602446fb85768ef716742c886da81230edc048477988ba1dac23f45258a4a21123b7c19302a612123b5c5d302a63bcc3b4c0e503251d960cd873d8f4e15da39cc8811aea0ef4320819b0cbe03ac24a47378ac6332c24a471f895e158c294871d9cfe141c36e81651d011c6e68e8c53084234c238bc101018d1c4e2ea81e885531a3c152c2a9073a0a92386c64f08fd1bce0fa835e8de31aec14d46cd8eaa1ade33f8f1c8d6b010c151432f86e60cba27ac6e509e91a7e2fb820a8d3712dc0a4466f81060822336c6650c830ef42ad85868c731594701460b88ca0302079c5cd01e61972304c14102c518162ce8ee08bd31c9c37382e11cb2163a2eec6c100e9176e0758dc48bb3152428e85728baf17542e887328123154c04845bd8d02041c24845b98296132a27ac4ad0a2a13d213ac0c305460aa412d8ea104ea072c12945b388ca03f4060458d8e520a22207c2011ce10dee1bd840e8b13193432085ac87af155c1eb45438762163a26cc52310ed036606c84d88a1b0984083868f079e0a9a274c6650b0d13660678036898f075c12744c385ce0c8a25dc543090512ae2e78ef2895307ec1ac449383d60cda23dc7db0f55111e2fa820a888b22042c3443f85da1056259814888131dd443c43f78eb60c1a1ebc6e50b1d0d5613f85d103cd0d262578506866b395c19b432f8d921c82186c083006d0c1e328873085ff0eec1de8b1885fb14642bd42fb877a163c6b9819a85ef1b9c3778c0885bb0c94121c39f050107561ce8280837f1024444409587820a9a049c6ef0b1d0246373858e811b2084444407382ca1b741ae406783ea0a8201ec5cb00a6079201dc2290985000e0408d788003025401d80670006000462e8489090e01cc01c803f008200f466d8d2d193a172c1a18ef280e701cc69e800118ba354c2138093011a0242039c00300ce34f40008c5d1aa6109c2438489012600ec039808d0ef61de46e48e1b066a390c67c8585038a020c11f824319b63434261803f03aa320417d80b7193a015c6c38547028600da04ac093007601cc04680670002317420c81bf07d6110c69e8d61012a1dec3bc8dc91c360cd47218eb919f2161427481c5010608fc1218ca719b63434261803f03aa320417d80b700b635e464e40918256024204acd53083202340008c5d0256025216cce410db506fe0008c5d1a5a010401d80730c321064049808d00ce000c24484871aa634f409580911c561dec2c285eb1b42372442d8cf9097a08fc1218cdb1a1a075400882f51ad2054635d86da812700040498c5c8077000462e803b012701b469e403b807634f203ac14105b500ee6b285dd00023174216809300720104696803d193a00ec6408e4300ea336c2eb800118ba359421685dd0a1a21440df831705b2023426a8150837f01d466d85d71aca023468687a105f9024e0008c5d1aca10b42ee8ec3012505b605483a0815b020c4094093811a00040498c5c80eb000462e8d651a7a10b42ee806d007e02b2039cd3d0006019c0588cf90bd601d40008c5d00e6336c01f806b015b023477c407580ea34f2039c00118ba02b40398d3c815b34f40008c5d015a327401e800300ce02c467c806b011a3bda090c4c70f3902b60df8d650006))) (q (q (ReplayFast.packedGroup 6 0x3ac6744813b063d01ce2ad83bd1aea22040394e89863e17541914bdd8ad22f7272cc6dd0a1d37b60d081469b2715ac063848b034603b2254c3c9095127b617389ec9217057c732832705d6242a1ccc7ad0731330619085d1198134f6128825900fe36fa658c38f1b25303e07782fa97d7193c3994be9810206125f3c56d17bb19f45e54bd185ce37b25b1c29d150a0ac45374b498ad63aaa4d6c29d14dd25ce1d983bb17b1239e2fb8704911f0ee41dd8b488ff70f143fd40ed817e118c07647fb8eae35da14ec1190ff62d8c14e872f0e66195c32886451a7a1d841e7888f181e32c214ecb6303ae1fec08c8d3d0cea1ca4473829d0c4d239e5b181d71a7a19d4394865b0c8a1944130827f02061b5c36887fb023225cc0dc83cd1b22239c16989ac92e725d44b98be917ba2f9c5e885ad0942223c0fc8beb04a21b9c2f78d56981f303c6c34e3d8bda38f269ecde71a79375637484ad10cf15644334b758d063a225afcb5f16ea0b445f34b639cb234f45b18dd516bd3abe25b850e9d5b113c29a4c5d834205f40bb8c5c9d530f3c3b04e8580f601fc1504e5996c61fec08c8e85037236046c88e59062a0c4c0c988e71d4f15ac6c348e791ce19141308e5f1ad204247028781040a0a82742cb630ff63a12473cea311ce3a961cf831305013a8e144831d032539663998ea3073e3a9472c83269d4b0c446064ea3874209e41904e9d90aa38242b685f31b8534f63fd8ab8976f34f455c4b638ff62d8c5ba82b7176d3a6e18e8c0d84fa064a3fdcc0d070a075c74d83c104c20f846c582810e521fea74dcc0d070a075c0ea8e9995da3a1e15f8a8483ab1d7432881d507c130366068e8707be0f043134e879d0e295a74bc5f30a1d3a1e7468e868c4f1cbc398831b061e189c0c94de58f8e37940524e8d8eba0c1a606ce8d0206303452b4e958672327e0b2886c981b3a341e083e10eba1d4c6068d8105d607246b482611cbe327c2fa8f1700563a5414086570fd13a5617581e306261fa43994e5f83c237ba606c261054204546064c9f84c20f0472d8c9f0b3e1e32606ce5f1bf60b446064e8d9d1a295a747c5f50d213a3674683e10eba3a1a746c3dd0e6219447434e8b8ad21d2c3a486830df93a2634487809b431b740b28da09d0f0adc1688bc29d0b0f346fa4e8381a60302740c2350472087c6704e7d8cbe190273bc6e71a2139c62c48cb9997216b2734c45d1c7136661de855b1b32190272fc2d1168d397634781b10bee327a72cc19104fd395e20f8c4c9bf70ef46fd4e5385ce0d62725c04f0149392666d87e49c8f1a9c0634e45857e2bb2721c11f187938f62f7874c9c77383473182849c73158c2454e35873e09fa6e3c5631b8d38ce2fb8083041938c66fe8a3c9c5f01ec0528e2b803a045a14dc29b0a8d38a62ac83bd012605ac6cc4e23877237f2659c3bb07ad30ee22b8474845f339461d822f1965387e0f0815b063d38160718e049c3b013c13f4e1b8dba170a709c0811c1937ee13082a110c603ac32f8dfb1009384603e87c71c1f007c0c54e0784060a8a702c19101a632d418f4e0184a2203e03f880e9bfb199464b8dfb9ae61902254c17d095137e62ab84e89beb04640dc4df384c236da6f8c3cd1b0136de1e68db69bdf038c13f4ded83020d726f3c2bb1509379603d87e49baf158c1e586ff1bad378e04287369bb71c44283463d8ada0f4431e4dd98dfe1d326ebc67d0e9934f669e8aee9bab0984328873306320a02473c8e7074136de3408db69ba3075c1444dcf8d1a1e340634bf989422fe26e6c7330f02372e1348cb89b8f329c283463588c61a0c31a4dc59b0e1e026e1cd871bfd37060ee831e99a70f3c34582a30bee2dc231ec63d19a62dc26d8c729064d35de33e8d769b53193c3984da58ad219f42454a199432222a6d1c0eb018d11ce24d83f308e50c361cd839f0619368643b8d999ae60662039c87700e606626cbc56b0d0204547554d95839232d26c2c67f1c11176e32085db100932fe3478cbe9b070e6c18f4d7d84ca0e826bcc65f01d620ca64bc55b192d0cce1998a1899f333e45e14d778ad21d2a66dc11119b535ae1dc819a8f1b044c3c64d6985d23602084c10f0211359e0ad8768941303bc1dc8a0891cf09dc4734d6582aa056c01b4d6195de0db45544d5387fa121269ec37714ad34b631582809a1b0e7c188827e99f303bc5a34cdb821600da31ec7c50c7a020c3c44cd585760b4c5e14cd3815a18f404281a699a30b4c5764ccf8ad21d22666c39f01f133260fb809d04a933161cf83208213042401b4cc385d61b12660c321064601740f24cbf879e36c265cc4630c6932d61748036996336046c88cad85d616b25a9c80906491bf637e8b52995707dc08782a4994f15142454c9f8546327c15340f99b2203e41d04c9f81063c5a64ec2eb0741325e077819a992b16542c8870899070e846c882650b5932061f6848a98c7021431e4c5d9b0e393a60fc05b05e53076016818a96c70b3415d8b628d7f1afc2d64c0f8ada06e2604c0bd04d52f3616982c717492e4e140830b07412dc62b683d10e992dae0af819296d31a2c2d64b5f859a0b4c5c34b538dee16b2550c265011d28663ba83d89427186c3564a098ab2066a501c0e708ed27e6073828493db0f241d047cb87fa1f2a4f4c16b0ab206624f2c15f13c7) (ReplayFast.packedGroup 6 0x129424f8bba96f7127c5bd49db855a0ac44ed4be38a32144c5f14f3381ba06e2788cab50a3a2af2774ca730a3229b257ccec11dd22bec1578af89dd30ad41608b0a9d8315541d787649d6f15bc6fa425f84be2ba428b8aca882b067466d82e90829276674c89d913713a764e6836d13793a6615d8e87858e297a735c4a5093e2b0260ec55109e100960128c1c93b30abc15a89d89c6316a42cf870893cf0adc15689e69c57299453d82b1137d176e4408d7504c20f1c2ed4def836627226dcc7590e5d33e643985ed1cd53346106835e84eb09d40c68e98992f0e0c1c282da974f3cc45d385ac97d301ec71580a697b317440f4416d978a2fa2016c02d05da05b25ebc1d91bdd2f3e1e88d911d392d7e1a78b5e978b00b401381168d7f361c35f8546974f2094018811696bf05145a3c6c105b511ee1da847a84eb2bc413a8b4716bd21ee071887a968f2d1c13a829d03562e9c13083c107420f841c4833b1bf628f25e1c0851b792e9e0d58aed150a0eec7184ba583260cac13f43038fa60c0a5cbc3bb192d2d5e2b38eb6968f09d45ab4b1f878e32aa589c47d09c5003600687b0860b0e8c182497380ba09fa284c5630a111f6608c83d5037109d666882748f93060443643998ace3ad4724427587322ae414e8a971dbe06ac6d4872f0e62173431b865112e626b41b283c11b2218fc3638a3d031e2e9455482e115e2240c5778a6f0e4e1b9c1d387d90f921f4c1fc830504b6052c1d081930d7a16b42df861103f209d23ecc55b110a1ea43ec85c3100a3ba419b4973853a2a5c5898b1f172e0b84393818f12e62d1c5428a6f04ba1ea25cbcba705622f1258fcdb9172d2c4e58f82b116252e961da83bd17b1097612e83a707f12d1e4b98c9715090e667608df50e621cbc14e83990c8a3b7c74c85cd078209846c88f1107421af42d681f91d86218a1cccedf07320f04578829d152e28f45548a6f15de223e1d3849287333b7c5788e87053a2f3c5eb82e10e4e0a745d28bc319f22f3c5a383a704ba223c402818f07310aae07582aa9b430f1c0fa83bd0ab621c46d0835a9c632bc47188a849e233c441d04f31805e00a408b4f2f879615a479286830e993ca637485150e413c9e32286570df93c962b485ad0dfa1a243a646c38d8612dc16d4f2386ce2f32790c2ef06b53c7e0fa83c71bf53c760fa83c710c53b761d88edc897312e43624f1b9e2a04a40958c269e33324408f8c569e2b31ec0928c569e270bc41d04f118b5200d416d433586d20cd443b4f0f88ea12d422b854685ab35d444085da82eb197c2c5417187463c2a006c2d502ea00340b84f0d838607141284f0b87623c061b983d88bd31fac44083d689271b9c24942ab82ca1b7432f82aa89270edc1b482e1031e156c43b82fb0bd2221c075825b0fb6124c1504ee58cbe0a8a6ecc3cb1bb13b7e1df838307c13b6e327847690a31d3c4284ed18ea60f825d8c6b90ef61c124b9c97317620edc5e24ec983ea0aaa72ec1f500ce0a9414bc39f052d1ad61e381f5070639743d6888910ee190436e865f0d6939761c183bd0ab620140cc80eb02ca383e033839f10e10a6625984b105b502a614c80a89b730ac45d84db785da0e82655cd75110201cc1cf85da98cf172c1444bcd87560f625b4c3c116d1176e1de85da96d309845b449e9876a27a25b4ce5d0d1e218a23dc16b0ab20ce423d8198935b0f041f047bf850a0a0402c87be92a71d3c6c2411b98ce30f408d8c86853b0a744d6895317992d8e1e68db896931a145b449759e02383c07449539da2254c5b18119135a06e41e68d91053a25d45f587330c9218fc3528cab1d922d240c9815b02aa3b7c2d48db6969306445a44ec9879a0e7c17482a71d92008c0844b4987420c9413381dd01d125d64d68b631da204640dc86d10dae36da4a9c29d16c626b408c81b91da2254c1e68d910e5e1cc436886d7022a15ac6c38ec316923b9432e49538e5e1b5c3688731023236a476d8975058e254a76dc3cd1b221e0c2df81f90c223b6c15281931d4239840ee82529b6f15ac6c38db69dcb18b424a4db7879a36dc77281f919993b866608732935b3b844d641a580a2093a084c1a51b0e0422783c2cb14dd3c0e0c88809064d3ac60c88eb09e03009400d80e89a231c1c6884efb8ea6063277cc7330dae1b4476182a303f2373277bc55b077a066277ac6d90e6520161de88049dc32d8c1e0875d1dc20f82778c60f089d35866b08ab89ddf3a4c70c4eed8ada0454775c45d0d1e12423c3c26701aa1e1a6edc5631bb53b9608a8ee49dd307ac773c65f01d60a92772c68105493b861c28ed089bb0ff426e4edf806e099c1d04bcd979a2ae276eca190b0d3b6e76b815b02aa04243c582a5040a00da14bc73f052d3b66133860a9daf071c0e282a2881f0804207808105493b5623187189da72dac0af8eb09da30a745378ecf8586295a766c31f1d120792765c6110d593b2664e82a303f216b2763c1f905490a5e14b835a9d871a1c34685ac82ef05f40bb8036935b26b41658aec970f015c02c832696af3b0c5ab82cb170d3b0e16182d1174902f615382a10bea3c5a054c0bd01513a763988e9d0c563822760c1ab15713afe30d86b09d7b184c1284ebb895e138426f852902dd3ae604684f09d6b12dc2a34dc182b63702732c6d91cc93ace0e181c90641)) (q (ReplayFast.packedGroup 6 0x8fc6df82e707420c8418f83311971022e2b78121018e03b404586a904b21aa432781610a0614d2045c0ed0242031c07e81010ade022a0b0c13116d5022e354864f0e523acc660808b0a6a14bc72885630615022e3c285330ac612bc640808b02c23652076c121018e041c08280eb0a2215bc35689371dea309429a852f0e66186c30786150ac638e43688c811ada2e042d680ed0752263657c89818a9615244c6493783660482409c1c5088e0834173802b1025145e28b89830a26260228bc5170a36267a498c64f08ee247e09880c68ecb35ac2bb8765107224c448f8939126e220465949dd8bde2772612c45d0c9e11fc23b86ad1c0a17246124e518d5a1ca428183269c0b1174356844308fd2cae0488b2a9ad7154c2aa855116892c1e29a844f00c22c1c18f4d0981de3cd267ac5530aaa275a65cc39d008601dc0428e6e996b03bc6b54cad823e04740918c229843158c2834129825604a46104b8183922e02090c1210ade1d740dc4afd88fa2bf25c0c39f05d632e214dc54b0a922e02090c29b02421a944ec8cac98b316b41328e7093cf279c64647f797b61fda60fc54914a51fde6248c1f18b1022e04584e08de3151426f412182421fdc37849f393e6222242dc85b0af11116222883893d7154c2a146f193d61bc45a8829b195b19e43398cac995f11942464cad8ad632b2378c1ab0de20a6a656cdc50e65329e2a58a178a922b3a4f5c56b03561ccc18c86d10dae361c14d86a70cf219cc6e28e3f038e094c4f6838a85370484063422b842a08ac61a412182421a9424386790ce6122414d839913b3070c4f5429b853604843528ef48f0b114c22784d509a60fac2008d9506451bc634089d88537048424486730cf2121c34086a505363cc41ccc54707de30e214dc121015212243398679090e1a940d1819d074236443788d670f0a0e6414d46f1834636440ce85470de20fbc62083988a070184227441587620052090c1211906105409085030d5a2dac36c864f142d326636c8f0316d5140e09086a91de910562b784150a052f861de8b66934f2f844e04159896605622d1c2eb134d10562b58121190210542d14c838ca23bd220ac1a302be21ec6c884148b4704842b58c81034604542d18c8316d6057c77a86d91b223aec65a87831dfa016c7784c8396d6057c77a86d9196a016c2714c33915a125c45441218eba0482612c05b1de52f6e5ed8d25084234e2090c56f024206e24f5c1c705010486088810b0ad615bc0908651034606746c887331b0e27ac6b28ea501c6336c0a4cca70291307e20f8c4e97b710b421c8d1496f7152c2a48bda943f287c24b8a14942f2e1c7304a078a96152450b49dd994e143a113c22716f627724f5c1b902160c2c0c949db93b608d411b8c5893b730fc11c8d088617361c6b241dd861631440928c728243276c503812113d62d442b7875d037215ac08a810b022232046b281931cc207746e08259049e0b9c594c6111b7d281e6b3845d1906193c35649eb8ade1d7460f430b825604a461241218ade30cc1c2821313b614d40dc819d0ad6045408581110346361c6c88d650326122c656854508ba0c2c1878d950a0e1ccc01c805b04be1aa44f580051932346c6a28b29024127ae65789c1092e27ac5034caf893e2eec25282b1173130ce1ef8c328b6b16d41074c838d5211fc2e48ef2986730cc1c546f18de2007c0aa8cae98670b9c2b78cac93b71d7467a8c330ca21ccc36b89db089e280c17949db8ca2183c39986d714063a8c179844d0da21b5c2b78c8313b526462a585491321276e29781b90ac604440d18c8113b5320e187852f0372158c0d18c81190537362a5877c99eb30cc2b78cf5089e114c356852f0b9e38e422e82f299eb1aa4619875d0ade1ccc67a81931cc211742458d938ad606e267ac315195b06e408a8d92988300840118c398f021cca619c0210046056c0c980e300b63bc422786a90c2a37340108023130e15ac6c98d6d195921762a9885c85d33a041748221046e30ca174ce8118720874620429b85d20a6a66bc6490c9e0bca14dc2eb053532d6328864f195f39840c94c379b2a0c8c19081c31ac9307e0dc811513b11bc62a386f10e652f961de83b5155d2f8e0b28ada84ab070c0e2825496a3070c5a8408b81160c9a0cbc5550eee065a5f0c51f1399036e06d803682b30ba40ac473d8aaa1cf40cb49a78da639424c3c01d0036045a3e0c7c1139925f64c3851f0a3a25f24c3c9870a36269a5a8c1c5049d2ca66978d3f085a3142583c7f506410a0e2e7828295fb173c60f436b96520dac583836d15f91bde1e586f71e412be63e88af895b7155439e819893bf2d4428c851d15b508ce2a88576844f129424b89de84372f84113821b046630da113cc2f044e32ba5f0ccd718b2086467a4b8d949e147c52d4b5195d2144c5704b17873e0c92510cbe317ca14745f049f78102020c72949eb93ee0abc4f549db81a6364450782771c0927664ec89da941f364465a83a093e7148c2bc47af8f5e288428f8a0e93cf047c0918c5093b727cc4f389db16a127ce5c68b5d058627ca586c65314052bfe520851d14712be657c8aff162e0ab45864b2f8aaa0ebc42045a38b46302464e436b86ee0dac597433787560cda79ccd6503253cde400819a9e6b0ee43e84b2995fe2ccc1b78b289777) (q (ReplayFast.packedGroup 6 0x6cc21481930b2e00ac01185a90fc2004418d8edf014a23b42f4c3eb08990c6e2cb85a90fc2004418d83eb071223b430d844a899b1b2426645838ca21cb2290c3ed07d611ee06f84808883037c5b5443b8ca219d221ac75d1c1510be06f819288470ec42114429804600c428b875d060e03a2212c37f1015108e1d185e91e1510763b0827488370b841b486e908f507b6373836f03da338a191c2e706fe0c8a208c2e706fe0efc1ac43fb92f612744c24379894e22b21a2c3bb02c1092e1d8885c83df127c2bc413d9bee15ca09ac3ed07d61c32055c55f1b0d025e00888ec809b0f04713404590c2148407a4011812e004420c859f0b2e011430e80970832104402680111322011204bc011082210640158023083a10bc21a80aa809b0fac1bc404587d6011468b843b1a25011621484231a39004620883eb10ea084c0228425048a0044674804d06f21a4c21286a70d52110409a8d2680e315742c1404d808a0fac50c842480230fac02288750822109412683fb04961bb412282130832167c20d804d19de01e40388d41012e181c6bf8d470022351204bc045083601c46a083eb0f6a1092038c045082221d41f58425048a106c67785eb00f209341fd824b0dda084c04b80710f6232343f981ef068a04f414583290fba328a1fdccfb0836340209ac6290269025e138882a8023004404b407184e201c209ac5e307f5011620883eb1a2a21d40228ced048a286a022c3eb1a2a2be466388750426104469784311a72093467f8931026a01142358c7095f30fac68a88750822092c50dcd39086234ba4f9c3cb1cb924c601184190056029c20848758822106442cc02b004602aa3dac6a906f11bb61f586ed000910962128d1b083e34fa212c42508363492220cd43083634a221bc875099510ae5ed842b088210dc68b44338aca151a213c41d0852312a208c41107d6109c6248c4f08363142213c3eb0f6a109c2198d148f6b0fac68d84211a5d1d063da857a8bcb13ec3a040119af600421fdc079051e0fea21ac41107d614441bc8d13086a34c4126824b048a33f40028ceb009a17044f98d35051e179450d86930d5234cc314893110b21ec250dc3eb1a2610d46988a19883228362cf85970c3927ce1f58d13086a34c428883790832165c260441188220fac4f94045826a04cc6388045191510e621c8e56932326440998e4693e7267c6228423188d267e217841d1899104621b8410932300ac01180a6928711344a1844a931b04cc22647418b3e16a43a0870293030fb42b5897d820a12324b6c3b107b12446488851911f9250e30d80a4887b226424f892c88230fac21e842b1a250cfe19f8410928318ac31782a68b3716442cd865c8c0f10642e286248b6f16dc30349378452340a498c2710452074a462c49f17fd2196294806080d3087c092806b00d104be0978e4a90b32164335400b80ba002a42dc9890dce25b23eec1330cd101c62f5821500e235ec41547bd8bda17d41294075862201d23dac53b1799161628e854910d5139e332801481970db45e64045808a09bc06587bd09ce16143da803a8f7b01c40658da70f7908be1178223042e30c21bcc7dd06f10b5e03c828f002638b416b47dd90b6108c432448581be12121bccd191a7610bc4324127824e341a023c46f008e1f741bc48659a46107469b485b9a56106c6a448259432150a409c55313e6150a406c5550af237dc43b47cd8f9a284424b8a1a8f9b129424f8bec8f0b2b7c576851b15911d962a9885a8e73128c2538a0c8c2b0e741f0430d85d63b0c18645178eba36a225cc3cf0e8d11562bd853b1e15111632083ef9bee15ea1e9c6890ad2122a047c643011d0c6632a86d50e650c3e1de83d684370e8c78041218aa214642bb40ed81061f32066c3bb10b9022e090808b019a1aa435387330636247c0c940cd926e15bc3a781210116033432f86810cf219cc3528c410e663bd418d86d706320c3c0d4819301ba037c3f182f307423ab422a83a907a60e0419f834101da25f44c0821b02c2250a076c1210d4a1ccc36b86730cf2310477a808b0636064c06f82f308aa1b4418c8dc510ae158c28b80ed04362502066c1210d5a194448f80cc8733043476c42f185e212e2190c6871b950c5e1de88648627158c246430b8ab61ce212ac081101903b622a83ef1842145c3fb40cd8ade24dc3a781210d5a1ca431f864f011604dc5b5819301d60414083810101fa302418b815b1e12335c1d483d3067e3ab422a8381019a25f44c640cd82b6033418585630a2e086c14d8764819b35946ca83248117048404580cd0d4a19e433989d901ba04dc243848907310336090808b01ba03343548ea30e65033604586510d59022e090808b0d4a1a9c34086790ce63bd43998c41019a121c2448399038a2d4417488c0819b1b5c2b78137019a037c179832104aa09643c08dc50626158c583844f01d90c860c886d70da2209475888131b2a0ba446241618aa611142bb40c987620eb41d58bb28117048406380fd0202022c09881610326056c06486a90e52335c2298c371902158c076c25f0fee23b2064c1211262031c08080fd0262064c1908107020a03ac3a786ad0e66171c18e87f5089a03b406443218b3e16846b240ed82b605540e285f10f9a0c2c01b856304be03b41d489910ec9001e28f800681db) (ReplayFast.packedGroup 6 0x152c2dd83791166000401a83ed1cb6125445085690772139c45b4271907215ea0c3c0010156240c0c3854b10ea23ca0c3c1ab0156240c20f87cd030e09c441c8d75084222f2138c0ab04e2240a210c0350002396c0758805122d107e2dd80350b4a167c2cb83ed0b522e9c24a8569083d01e61df8078883f242448b88bd1c46234a1fdc37f1bbd0fae2a984e886fb129c19dc3bb09cd0c6e1e28ed085ff0f04431427381ba09fa138c03507da15dc71c8910847f154c0f74229827a0242107c7531c0501e61bf807680d31b94406404787be0962020c60d045208b410a8ce0804702446fb85d88003232c00080230a2e242201dc107018d008e000852105962252000c0ab1206011c000802307aa122437683ed006a031c075848b0ac615a40838981007614cc008403b93160bfc4948983131214643e8402386760fea000c0470b3e165c138862107d6083c1398d1f1a6609c402380350b3e165c2d48023049a0e0c62a861d0e5a1c14210898b10b60002011c3eb041e09cc68f8d3304e2011c01d824518aa10840d980228077083c1398d0507d6347c02080050b82084c01a8d511a6633c403c806900261eec6e4803b0e1a31da034c24f008300d410782731aa234cc2f183eb1a3e09c4023823f007a33c462a828f084201044b0806900460a940988c7684e702ac2d2859706361972138c5a50b2e09c421e865c84e3083c023803507d634cc6a88d1f1a96107c21e870a804725ec4a68023006203a473a88a8841f1114107869d0b6a084c2228047006a18dc2d882710fe6083c1ea859700460fac018899712ae1c54139800503d208f477a8e67134a0fcc6908d1319ce31ac03c828f01d204641be45b5888a011c01a86370b6209c442c87f28b631d7435544458c6e00d4222875d0d5d11160238a0c841f011c21e80351a9a0fac1078d1c84e325344bd863b1309083e31b859700461a5c4cb898512ae0fcc13889a5000a3bd40f440478b4a165c01183eb0062106422285bb0cba1c0c22785e5000a079411e8213014603a42da85b1041e34740238c748b6300d463c82730e8d083e2d88023006203a434a899712ae22cc0628c6f041e31922dac03507d634cc6a88d1f1a9616d467845e58b4a165c2dd865d0e620fac38185bb088a00d401180310ea617943d98d1d1a9a09c44ab895d129e1994237894518ea031c08380e88f6717942dd87148e8f00d41f58d21004600c44a7893d08de028c0748c788e2b09c434e89568e1b3a8406345e58e0616942cb85bb0cba111401a8d511a96179434c89ae8bcb0fac2d285970b76197422287031a96112c6c383df1a0a1c542f280008e0716ec222870d07d6113401e80050b4a165c32e80350b3e008c018861f014603a448487031add1c362d285970b76197439881b3089214442cb85bb0b3e187c011803101d216ec22280ab12061d4c2bd88391aea22043d988b7116a1d1c04888a50d6a1c323d9c5a50b2e16ec32e84450156240c3d98861018a26744cb899b0aa602440d584e912de24b435a896290c300d46b78c231362047c0d5880512691ece2dd80ab1206255c4ae895b0aa602442748949128a1ad40d5891a8e8f227c45982b311411c0e13788ca8b7702ac18d40478b76011a222c1b30156240c18d8378887b00d43ae86b0845700d406383eb131901b603687b2826b08ac0024035806a025e0558902806b025c2b7831b0069025e472843d088a025c32f813511e51bb62b7831b0e8d10f621e8981117a11142a980970cbe0fb432083bd11121eb40cd80eb091a158c48888df02c110f632f8445087a00d404b88ad0d0222841dd854b02c21224015802307d614444a1443d812e00d424f868112c610f415d8970887b127c04b8445006a1a044b1865f0aa60eec2c388890f5a2e5c0d5843c891330cc24f84a512f511ee0b18192888b00d43768916826b152c20a4097826a00d61088909015611ec01a859f0b4a1a4443480970a22197c481844510ea0b2c4ae4445894e111443a82cb123511ee01a83ed07d611ec44a4429877a058219dc4a3092e265a01ac5a50b3e361c2af84890ac6153c3488869012e197c01a89030a2206cc1bc88610af500d648187610a2210a42d2859f0b2e00d401585a907821cc432e826107420f84150833b192e3c5a214c59f0b521c0c21488df8a9623ca214c577107235d444084291362267446f849d1a6d10a60b086410851237e4d88979133a24e44d5857d093a13bc6ab44298762249a0c3c5530aaa24e204bcea70b4a167c2cb803500560fac04b844d0896187c051824d0f9a1a446c385630912061c707842890eb0fb41f580e70901218641c888110c121a61f6856b022a1232430c8bd0c82245a1bcc3791166127c4cb482b87d6113a1bcc49d06f11f362b4802b07da00c4712848a8e731f3424e87388fe70fac3f9871b083e202e2168c468fe70fac68984391a6114ee29d83d88f6b1d3c6bb47b1845a24da3a3c54b026a25c2396c757078a21a43a385651c611c360d588988ddb0fb46d246078d22031a2f4cd8307c110a645e891711be38a447e431b8eba1cbc3988651036610a40c987130b3e00ac18d89ad07c20efc30386ed0bd21f5430d8d3c8ddb1d7439781b30852064c6c384d70ac614ba314ca070ef9181e30388290021181e454894d0562258218dc75d0e5e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x35d43fe89e9148e0dbc525437b8dca0c3c17d888901d603bc2918a4705fa129c2a080c686df06c4347808f0b510d060b28736860b14ec2bb41ed8ea21eca0e3c8c70387070c0c288908387071c0e1827283ab0f3c1d0403380661f0a0e7c879100906166c8818503da070c1d481cf11660f6c1e081d50609073e0e783cd06de0d044bb82bb12c90dbe0f6865113b106160c283c51b2106160c281ce86830b4c15f895e85c7022c14e41cf9bea073c17182d312090c164828913119e37f445c4029874600a2171c1b711c1073e1fb81ec838b0e043fb41bb8ac21b32078c6dd1cfd00ce3f58d7511021662010c36f036a23fc1b781a911722434017836f038a00cc01081c7070e0cf46c883a906820f2c1e388e108120d941ec87eb1aea15f42aa819b00de1fc429187ed0fa6220436381bb0b5623bc217814b11aa231c4468913119e0c1418485430b0e1b7c37180f105c6073c0e6866706f516ae2a585770242144428588f8838b00bc470802100660e041b781b503520d9436c81c5074a231a0e2c1c507b21fc4291890d11fe23d445c85550391169e0b588608b3320147738640806700cc0f681a91121072628e878c838b0ebc1d58922806700cc0f6802106ca00bc46388b911220e943e187f10a461cbc0da88ff0aaa364439981c50aee1e342a588f511de07243278760838b23fc48681c50386147c28e88e911ea028c0e482530c361d820e4c3cb03920e1a038c52700e107260e481c302be0c92204c3a3074a251a1b7c1ed11210ab63ad8346842b1134126844a83db00cc16388c6830b0f446c84033805e2382014cd711e1500860108b511e1a00bc47480a30c3607b2010cb51004200a420c80a70266168478685990c3a17ec01788e1121a231c1d2836f11fe147c01982150dba0ab446d836d01961024391403396a200840148419014e04cc1568029006606a40c242ad838e0ab21b7cb51004200a40da80a6855b019c15788ce842b07141af88db06da0abc46782a50cfe1a9c73b891283db07b4456889d059222c20f6c8a712ee0b2c4a5402f9b220f144898d910f520f0401783851182233c15688c6805f36442d583c5077e168438288bd0782071401782150b4e25640f6893a842b07140e18967127e1b9c1b78ce3042a32ea2d3c2ad056206cc44d402f96a21ea445a8d91078a16841e083c30b4e0084014802f0366045c053861b0c0d22f66c883bf11b51ea66c883c311721ea46c883c512251ea66c888d31b220efc3d488db07522354393818f11791ea62ad8d910752071444287a9033603ac1d4858707ba232a469c3c1119d232e148828f190922f6170825d118d22de2968346916b0e1478648b387863642456c2c705a62552454ce1906bd22963b0873091431bfc0d8489f8c7e1cc244cc5a91bd5225637d874490eb0f1c13082a707420bb4177822b01a6038c01b474d8cfe1d323fbc1f51bbd04a665681291852049462f442b854e16941504103820610ac1e083e10fee09f46d847f78782360475287328207040c1e08d8104c2362c13f81e10fee1d1c08680bc8fef098413f83c11b1e174464e8d910d56396c04182fe885709841e081911a1a0e82213c42b0fee267c2138c4490d30a9c76b810890c314546ea48019002066242dc65b13f1023e134808e90b306546fa48579bb6031c0b2865f1b3120c63478e5a905f1e843a4482b8aa21e32403c6fb0dea11a23fec55519691da60ae87688fe7196c501422b84c208aa3f4c2611b5e08ae1508d8f045609fa335c26101a604343054045808a19aa3e6cf5d18ad1eee2578e7e8e8b15943a247b38ac21d243d0874a84f31a243418468807f00fc10c806b100e20c205bc2790741015e3888e7e8027087c0094001816e015c00047a18be61cc4315846a8f1b15242bb43ff87fe039424044918ad2118c34184908007016c57e82f30ba61cca000c00100050c36000830c8f07000461b4781800231623acc00118711d1e0008d948e5b000479c47158002283a387c0011b711c360008d648e1700047934177800205da381c0011e491bf60008f2e8ddb000477c46ab80023b0a34ac001169118360008b748bcb000448545d98002215a2e0c0011c9116fe0008e8a8b7700043c645b58002336a2d8c0011b9d03e600080f88b5b000466645a980021bf22d2c0010fd1167e000882e8b1300042c44597800216fa290c0010f4113a6000878289cf00043c04489800236ca06cc00101b10956000825488f30004727446f800238fa236c0010eb111ae0008dfe88d300042d64037800200da222c7fd06ba082221ec0511c3110860a984790e65107e1cf831e81b7000406880da81af000406b870e87db293452d837314910de65108ab8845700042e887e8803f007c7484211842208ac639846918d908ae236846f1a3508466a08c7d08d6349a055c3af15b5025e1d18454806b0d9458f40118dca150a000c0971b0e15ac2b78001037200440558d870ac608ac1088035018e04cc098819309ae1cbc39983790d5220ac299437980021d82115cd8706f202ac2b1852f04550de605585350023004411588ec830f1dd41e387c306ca32aa018cec105220582015c5610e8900060d981ab005621d4000402b8156240c0c388ad0a9616ec1bc8899000200ac01883ed022e1f3418b88b687db02ac4818187115a) (ReplayFast.packedGroup 6 0x24ba2b0c8070e9e1adc48c82af12390c3e0d48bcf0e9e0c3a2acc9210352214445182d312d514fe1b988d68a77005c47d453787a21bfc5e84527830222ea279c009120113c61f483e7031e155440144bd896e05e40aa879288cf00240b989a10a9a264a0b9c5490a96263a046c3e307d22fac36389a90a9227fc2bb4017921e02340d480091202005c2a588f1011a13944498173112224541698bdd120d023623380091202005c2a488f70a9623c41f288bb011a24543a984bd11ae13ae0af84d5885e06e225ec0091202005c23383e50a9223dc2a588f1011a24543a988e3075e2f74483837307460b4c1ec88930fe2037c29182fd09461e8c47544678012240400b854911ee0f8c1f2872f1a76134c68c41738356238a00bc00912020f941f480170dba05ca119c8bb0352224a00bc00912020f941f4801702e730746cf883d0465005e00489010aa2139400b891508ce243c37488dd121e1d4c471800912020e440b9836506e623dc46b82e71cc9119e00489010aa20fa41f28bcf1176333c1e584f311b9005e00b890e872b0b9c004890106ba0f2445d839387d20f9c0c7880287230fa41f38577072a20e41c9839108151036206848e872f0f8c1f483e718363064401439587d20f9c1828395072e200a206c4b30b110ab61648950852715a429d42838006064c02f87f505e6173c39941738a9212f400483e307d20f9c3c6852f107220ec40d84cb0992052c36381930e662bf460b8c150815005e00b8395111900260048558802f1c9c1f483e507ce155c372877e8013002447880170a7e2c3416388c8829b13ac43b40098a6e241c00482ac801f197c6d140098012003c48a402b875a0ebc48e400f88ce003c0a680170ac21d5427883e307ca19f4015874b0796325468c84d50526016c0c9414d801e13c429840178a6e241a007c537120e157400489150eaa1adc1fb88d1055e2322004c6a70ab6063c1d887270a2214dc1f183e907ce149c141840b0fee10343f58819110a21dc47b84cb0a22005c00780091122243c27281710dce05343c881728507119c27883e30a9a268c4bf875b0e620a0c0da8d23093622ba293c5110a4e2246448890e8f371b1c39941ed879e07b2200c4010f3522461d888fb111b0fa41f285570dca3ae41eb44f1835a13c2353c1ad1175100e6108dc71bb612d425b86a7089616ec201858889e322ec278853f836a224a278c4f1068e1d7c3ad890705a6238a206c18f07d20f9c206853f033121be1de886790ae03ac411c19b05f61eb436e88891cfa1d467b78e38861f0c3c4494559836e238a29bc1b505a6224a279c16b09e6208c29f89e88a5b1ba41da816b10cd0c3e1698906811b14dc046830e89e31444295852d11f6243c47b843111ba15641f483e50ea213c46cf8887111a0c3c48a47518dba1b9448a875110dd22361e581ec90f3159c1a44875832225cc0b1425983b6185c12c40b981720b9c0af886116d5130e5b5815f1da609dc18f40b996d60b9c1c08dc113da02e4261817702b1218677a86d916a5130e17383811b8212a401b413b85ce130c19283810275180613082ed0502363c02c803687db18041f641cf9aea22040e7482f88ba0c643b485470e56179425985971d55201e328874f0e611fde1f383e9080d14de29c85370dca13c23f4c6cf08d217941a847d386da0da454744bb95360d9c55e4175877e21c437981f5073e1b740ba82a2847f037c32784bb1996120a111c57b0af2154c2aa8b4f0a3a2cf210cc54b047d085e10b8c3f043232da10bc217044630ba382c3cf10c518b62e6862d038500860108704841f0084107453b804214ea2a0c0210a8116ae01085aa8003008400047b38042226213cc02104f11e8601088068eb300843d041ed804207b2396c02110e9035e01080d681b7008406d430d80420c32333c0210ccd1c3e01087588e1b008439646bf80421afa385c0210e1d1bf6010870c8ddb00846e146ab80421c2a0bbc02102ed16c601085b08d2b008437e460d80421bb22f2c0210d55176601086948b83008430645bf804217922ddc0210bb116d601085c08b5300842df4597804216ea2c4c0210b69042601081088a4300842d444e980421622273c0210b2d1226010852088db0084274446b8042139a234c0210911036601080d884ab008412a4353804211b20e3c02108d5070e0108468806f008401b402f86a61cba010c021038600ba010c8e100420b040e340219182070c010422f845e339465e821918851ec62af8d928f53059472c478183b619d21a8c1f702260a921a5c35106960e8200cc06f016600623a6c2ed0d351cae258848e85cb171c2e2872a845b08b417247238f620012382c3c704c20a8410087051b6e0362382c3c704c237843f445a786e60c12242c3c7073e0bbc215437b8cb60dec6c644398c9e121214bc3cb052d10c61da85a68023154c008406b886210e2009c06b00251c0e3a7889e8dc70f3c3a643fb877e0fea2d6c39d0b591b7e3238aa08d9b00944ba46678bb21e022d8c3cb0e0516862d085b08b7f0f2c2df45ab8aca201c3a445418aca14ee1e2820e881312bc2948c20830b152c528818508122952107c753105e083a204c301183d0dee1958288830b152c5288549030a294a1b7c2fd1bee0c3a0c2c18514b60c641bd8a5d17ba296425382fd1072)) (q (ReplayFast.packedGroup 6 0x182412b824f055a01740f44609917e01443048358804717ec572857b004620e4440887505ef1dac16582f710ed21d65a28b2b16850e661308db510e90c4603a81b70bf614bc1ef885b041e0f040c88819138e0a740ad810307320c441d082670f0607dc44c8897111a02740ee48978af620e444b8892913321c403e81dc912f0b2c0114893910235d45a0859918150e6603a83c1138e33141cc87831d0a0772448c76704c22e9242dc0751df6083e03a81b71032271c107839d078a0f7413a886310b61d52107c9c7041e1d52446c4a7094a2fca3bbcddd1b59083e4e3881900ea083c3f981b70eee218e14385731ad6218c2d54573966e152c2b9486984be14cc639811d191913c60ab84f108d11dde6038c05177e388c59f45ab8eee15e42a58bfc850f0a1c2d58c0490c720e46ba884f8ffa2a0a107c569041d20660d580748bf7277c57244a98c1e1ac203acab700ea12a41fb85fa8fef1b4423585bb1de2031c750807b0916064c23286fc828b051415044a995ca01d425481b909e7193c399845d0ad613ca254c4a9156e17ee2fd89c6895301d43fb8ab7138e06e4254877784322b42254cdf310722114440877515d202440b882bb0eee2ebc2548baa8fef01d43fb8aea900709843df47f790a206e23f7c0e3006d15ce2b98b4487cb15b43b483190e560f92238c4b308e101d64e38075156d1ed61e782610742397c4278d69193a195c2ec88688f27195c32281c289530e040eb82e713da107c2548e1f04c6055401b479196821dfe1658b1085ef302c17b8bd48eef1ddc5b982bb16c11dde16682b717691db62ff8ba28ed7302c1658ba28ecf1d9c5aa82cb17091d9e16882c3173d1d563aa8bc105962e3a3aac2bf05622e7a3a8c75116c20b445e04751857e0adc5c24725963a0afc5a041ef8ffa35d441c85550a9607ba011cba1173a2e8c5ca855300451bc63ab86b68dc70f3c3da45ff97421b9c5ca43758bfe0dd439246bb8aaa1ddc3fe4287894e2fe20a1c1431bb901d61698ae68033039c4f183a100ea0a1a004c00900311a9e0048f2c899300243b342078c1e081c2fc43f187e213222fdc2c714d917a613083cd0ada1b8c33f8cd30742218c360834d0e11174e1e487e502ee31742e3c4651d0516e61fe85330de116ae253849f17f5163e2538ae68ae72c741be8b408ac3075c6c581910bd1156653682c314a9153e4e38a6d05622a0a29fc4e90c01149e2f786b0881b030c0c9418b881a1db20a2c145010a062a284c6510ad6363422e84f388fe1aec2e985bb185913c623c860a89bb0b9c1c08da08957098442d447182ae1372233c39d00e511563ac8504886f1a0c2d54401895e14221ffc74f0e5d0fa625a8cc287cf118c2a343e584f2103475543e388ba158c28083ff0a8e03f408084b7006d0e5e2b3845d0a02151c1ff84b70b110e5606e8192802f159c24481a68013002400b890082df161c2c7865f0dba1d42014c2ad0c3d005e00b802902dd08ce119876b0a9e064a072c0d501ca00da1c9c73f0eb10ab62e3802b8b8a1cca014c90f002e0e4c03b82ad0a22235c01588bb0356238c1d880291176154c2c780910dba23742938b568057005c25785530e4e14440c783bd060223c42a587f7110a00aa1c9c90f0a3223ea156c511122a243c28f851911d623ec2b2854100ee238c46b853f07460e4c45d8555075e0ab44004393922a159425785470a22119443c817f091211a420042ad82ca0d220b7c8f70a3a243a015c0f10b1d005e00b802b11f5023628b81b8805700ac279808d035622ec393816f060213c42a488f682df23c4393854b09e1023601584f30aa602340a588e302de10dc1c9830101be1fcc76d82ac87270c0445787f30ab10e4606f8eda8467017c0a984ab0e6505be2a9872707c60fa41f3816f11e2152c2b988391076102c26284710c6e1ccc3fa8c1282df05bc47841738e321c5c232846882df154c393854b093e0e4c119408d91c60234279802b02de0c0421789e30326154c39383e307d20f9c2338577100620ec40d81730e661b1c26482ad855a268a0b9c3e307ca11f4608416f805613cc04685530e6a00240b7817305061d841cb416f805613cc0c9855300ee0e442a5899912d2265429f83a308aa129c76e88ab0cbe247a046c02b09e6154c471808d072a01dc29d86c70722152c4cc89690a7e0e8c0b88edd0fde197c3b887250bf605ba1c8c02b09e6154c1c8853f121d0e562a9872707c60fa41f283e702e60a0c6088802811b238c0c985530e4e0024072842f01aa06e42448301011a119c3be824b07221b741b2853f072a2372233c549115e119c4f18559858e254221bc3e307d2152421b878c82df1ab439486b080ef12bc03b86d91dea057c5b5816f09c1153e57e87328057002401589008a77064c75d873289bf1bfc287402b921e00ac2a488f70056152c26f88f08a6f19dc44a44df860214ea187c565095e1224287402b8a7600ac2a08914805700ac4714077895e1b640af852909bd00ae29d830f122a159401583910aaa08cc16980770ac224ca03bcbcf0e9e241a015c36506da0ddc46188dd0dfe0f2c29b81c500ee22ec0158be2861f14ec29f8915072215542a7855907460c3c2b0893305a6225c2dc80cb07b22494450802a8b730f8c1f487ed0fe2206c291857b093a24ac180842f0b72) (ReplayFast.packedGroup 6 0x5e4137460d8c1a1622317c4a5093e2fc2305c4b708f518266ee805108a117fe1698af48193032457b821b1539049e2b781b90ace049c07389e3161a1824436860b096e17fc7348e970d21183625b8c208c170c043bb4609860205e43bb45ff8c621b7a093c5ff0a96049c43d84af0ade06e42b3854708ca122443c850f0a2214a436e8ab3076227ac444888b0a461dd42bd84a517de086c5e445ff824e21ec2b781b90bfe05e41434607895e159c43c850f0a221b7442e45ff824e12bc2b781b90ace21b4303850f0dba21e428880cd14f5049e65381268b8f038c244458f857616361698a86834b05e42448163034915ce1308bd687db1c44303436181c601440c9422f82c600dc0d2c0d30325068e2a28e38824f049c788856f0372159c17b84d1034a068c3cc8bb1045e0fb41b0422f803608ba0d1c38d05ee1dec0dc84d10ace068c0ce8111041a08bc2c484b70a1e2ec41768358845f0bdc3bd820d071a038c0c987d500ba1634183822f16ee0afc5ae41a58ade0bdc2b3820b0f322ec40d283ed896e05e428741a58ade0bdc105879917620e1c3bd84d1034a0d860b185ff0326197c06981610752005a105c2f700961dec2b3819d0b8e12dc2a384870a1e141c0e387290a6a284c3b0419f896a1b12093c56f037215cc2b3858f0c120fb41c6856f05ee012c3bd81b9024e1e64105819f0ec21a4468788cb059a0b4c5b2419f8f320d84328860b02fe067c1d0847901c6064c02e82888c171f941ce87be824f15bc0dc85890222038c0c987d500ba182c3b08c69024e310a305c6510511163e2b781b90ace163c304c4b702f2181e610850f0a221b74125458f8ade06e417b804b0ef615cc1d885c70f322ec4304858f0c0d18260b185ff0326197c0698161091214446ed45c785ee012c3bd85890b8e163c3b081c6834b006c07181d91b7e06940c945ff82c6064c06984890e6d171e17b8567033a16242c787610e62195c36d84b50a1d163e328858e8b57007423d458f81c6076414445738ade134613083cd05ee13441d0836102f221b22acc3a31e45153e30580368a43034c3f744d184c20f1c6f084d10ec2136e39787310cae1b6a268c65108761ccc2ea86da896319446c7448595ee147457143fd8ac61c72188cad915c62abc54e8af7093e14741b383a30e810bde39787330ca21d82178c5490a962cd216aca1d093a2892143c58902fe09be24484790b8d05d62a98aea81f3075c6c582890e523312011c02300ea3a344e3855900ea008c3ae8175135a0e141e08edf1d1a206407c8ae914762a545368aa7111e2baa0bac07500463a342a7415d8a4220d2013c0270036058a07cc7fb00e9008e03a815d0e621cbc2e689c7004603e40c987670ea2038c13d89ad078200bc1d08627085609bc1c4415d80ea06dc4e3815d0b1e2b920aec075036e2b9403a83df0046271c0ae87330ece05d43a8420f81222a9a0bac1031005057603a83dd0ea6008c07c81931032271c3b387510cae038c13d820f07420bb42cb8484804701d40db89c7004609d42c7807500461cc476f89c7036e09d407c8193103205740ba83c1041e0bdc3c8420f81ce09ec16a4175836e218c073875482bb0a4c03a402380ea06dc4e38ae50b1e206403a8753138e06dc5728d6b07be0f7407c819300461ccc0ae820f00b217540f480e704ee16ac1d088391aea22040ba87fd15060bc4033826f85da165a0bacd6b0e4a2d1443a826f02ea0bb43b1420f836e1d4c5728287041e1d543b586b505ef0bdc44485230af60a663eb82cb1dd10a1e39286750f2109be2b9806710e9083e3a981b715ca039c33a886282bb271c03a881901f206dc3a98ae500460f7c1ee8ef50bf615ec41c8d75110205741cf888114762ba4575809100e62a9a0aece4110ea183442740238e521d4c0c981b71ad60574011820f107222043aa876b0f221ad417b420f8af616ac2888b1283cf17b412b40238bf615ec41c80230eaa1dac0fa86b50efe224a0aec7530e520f7c1ee8193036e039c13d886307420c4417682f081f3271c0c8820f01f21cbc4488075041e0f0407c81b70e5e37a439885cd10b6064476f882d0742098413387130fd21c1c2fd8cd918fe358c137876c81f3083c0c889c701f2224407c807507be083c4e387330ece05061e0819104c2040c13f81e7073103e603a83df10b6083c0c8881902821ca46c7871301f207d41278251117e0cc437940f98282271c40c8075036e064410783c110b60f7c3948d8f0e26057414c86cf0daa0a1c4168ae5074203e413381f908d2093c04e807b10d10a6614385fb0c1217fc572415d862a0e84710826702b90a1e23b828682bb1c3c37e81f9049e094403d85ed0549050603a83df10b6083c1e08191036e20644e3873302822dac0ab815d06222f6414c81f5049e22fc1ac86f3073e0bbc26882a285332b9414c82870f46223214cc73316d605745ec85ff0a22097c399862f0caa0ff426d8299096203e40fc8ebc8c5f0bc4133862f08d219741568cc88bff15ec41c888110ea0bde3b582f70bfe21da188cd8d04c20a1c1788f1d00ce37843b184d10de50bc657282d59ad616ac41c888110ea0b5457541418e6601d41ef885b041e0f040c881b71032271c18883990c121c1c01182871b5a19541198ddd02820bc407c85e503f2184c2fc460983ea))) (q (q (ReplayFast.packedGroup 6 0x17c094809d035636ec0c946c380be1d7422346b78cbe031a34fc52103221a6e0bd874c8cdf36fc13744478ac6031c2468f6f08c6111a315c62b0ea61a42137c25704de093a260c257049e172c26044518e521382223c5f31c9908d60b68c20843b111c00a8b6680c7018c11a821c834f020c03d82568177159c0d3817f014e005c05d81288693209c13f406184ae158c280845100c212bc1a487c51cfd19662e386bb17c20c3a323c3df00bd18261ee83a08a3715bc28d82bf0f09111e35d8b0907761822104c66f088e082434f8de28c13232c00a41258c1230ac0928c608c7b316c08f8c928c13047c08e8c268a372a0428d8a7c843b087461a46078c621a422eaca2d067628fa2e3cb0915f60cec58245c19cc60204285400b84fe137c0054163978a261c0b145b59d0a3d8226fc2850ba209fa26dcf1b024e2fa4648421f99e6087c62b44d19cfe133e36183a0897712d43618d7d038512de253849f177912560bd84790695122e071898702511226253849f1705112e24e833a8807112c02a845287d3159435b43e79d6a165a1c9c5bb17950d862f7845286b316ec24543438a3a0c1218ac55310a605c2138c4b509b509be2e5861c842f144457f84850aaa0ebc433420d8ac6100c244810b195d07fe2b18dd90d061a241a987330ff21e4a0eac4af0ac61bd437d879307ce0d4c399418193ea285419d8a1082b71294138413f84ca0a12064c26103a901b60ff89e280c730f410f8cdc80bf15bc064805f03721594106405f80be201c064405f8ade06e4064856f00be018c03686fb0dea1e240888565027e0644290869b1d6a0e7c23187a10f261ccc2ea8280827f018c2b780c900be01b437d86f50f12042c088870d00961e4c3d087330baa0a22036c789022215945b8850f0d061a243f98283050e12d425b81c307d208ba031c05f01921e24088806306221fcc0368c21096e1482036c0c90a161bfc3c48063184212dc306819300da056c20c834280bf032410b84ff06c215bc0dc80c9042e13fc0d8856f0a6a0c5409f83d1030209bc31e8b7102b6014402e805f070e113c156824f10e5085e1ac8419062a04fc0318311019215bc1c986ff037201b613683d1197e09bc31e815b00a2017402f83870416337c65b8cfb19fe30fc10b806c87270d6418a813f019215bc0dc8e7f096a0f441378b7102b609e4156860886b30c54031831106b203221b0c74f1b550d6621e813f0ade06e41e88cbf030209bc31e803902b6017402f83870416337c67d8cff187e17ac10b87b886870e1c10587391a010c562b7835903250c3e2aa884080c715bc0dc80c90aca018c106c4af0a8e21ec1e8826f08c611940ab830f0a761b543d040638ade018c0dc41a58aca137a031c0c9100e018c18a8f1080c7032440387f300c6046e253849f15a9018e03180c906861e243cc820d034a082c1c3836102350d0e2bd883f099e1fcc14180c900c6012c2b2856f01d604440ce83430186038c290812d0c1a12dc044850f1d5a0ab43d043438af621143ba80c9197e018c403849507260b4c55582bb06860eac10d8bac892b064c0ce83d10aca376437f8eaf0d12143c13784b500ba1e4c1444393819206742bd883d0fe60a0c02585650ade082c1c3839316e2143c34484b50c16070c68083e986c20ab475643938ee21b7437a86fb0f261ccc36387211579012e322804b0e65018e2b7806303710a1e2e086890e661e4c1c983e883c3159439b84950dea1bec23187930e1d018e06483d1097a1fcc141826f01c607840ad836100c509be14385b4841709bc1054315997e0c541a1439b894e23121a1c2d305762f1a18ac51d05a62b7a137c343155a0dcc5464019862a0062105c343153d05e615f8aba819305e406489ce82f315bc0dc820b10f612bc1cd83b102f203242b3854708ca1224303854b1385082e06483110ade06e41cd80c902f2281c43588450eea092c36e856f05ee09bc3bd84d10976171c3cc8181041604441c68cd08b8f28140b889fc89770ec41a186e707b20e8c500426f873603240bc8a07049615bc25e84bb137a1e641e485890222038c13744bb8dce27321cdc0c9137d0cce1d88839066621121acc20d03710c4618889c486871f4c25d43158cb2191c0e143118a3a27320bcc56f037205e44f1856703ff039c22e80f682f315bc1cb81b8824f048c08e8c7a81ef12041a18482819315bc0dc80c9097a159c09381790622064406980e3006e16242da879907360e7417b86d10dae03dc0ff81d710121cc43b085bb018d03de29a879d0a0e1dcc07b41ff863e0e2c04e808703fe1e4c1404311832605e4093856f0372032425e815b0b6a0e7425e82f70f6e09fa0bcc56f037208340bc819280d71c6c035880b1a2505e62b780c9037206740ad817884df064c0ad82f708f20c541d0420d81a6171a093c07701931fcc093856f037209bc064820d0372159c14182f70622143c5d886f90f320f2436d820b055a3ab41b08de486230bdc2a284b5096e1b6c15683131d5a0d842c4420d824e15bc0dc80c904de21b417b877b06221e641e481110c1a082c071838d041a064c1ac805d1c690c462b782f71762142a064c26f10da159c0ca88790a2214a4317857b108a1dd438c84630ade0bdc1a9879d0e0203246ce426f830206740bc887b032a0c446ce417982fe) (ReplayFast.packedGroup 6 0x1cb200cc54b062d000e00c805f000615bc043c04707be040c1e0826101860e8404484af0a52102473f834f010d02261e0826107420e640c980e3011208d62b183c104c2133c2a382e30226121c2cb823505fd0b8e2b18e5b009a1a345e18f050a1d030e1ef80c2846b3c4c11a414185de080c29f40c3878209841d0866b0206158c06184af0e3221ec23181410226165c24384691e260bfc11a84950e9908d66de88e70a1d05063358e5b009a1a341a987330a7605040fb846881870f0413083a1073214d40c980e3010e022617685970a42080402640878ac613442678b5f0a0d006600181b10df61bd402f8831022603ac4508b690d1e09845b1875707820f7c08183a10032133c6de85dd046a102461085110236158c6b681930f42030c30c80870112140a11ac05f020622840d883c104c215bc1d085dd1062044c5b18dbd16d21bec37a868f0ac6371c29a87191ada064c3d087810c5a3aea0d2c23503490a162a5854917ed09de57b8a8906762bca11ac51d15fe1aec54041a595fe1aec54441858f260a12097c5c518cd02be2a58185160501b6229844d0b9221ca02dc5ef1edd003624f84a7096e2fd46008b390a920eec3e8400380be1d74036800300be016c00681a500f60f741ef812f015e209c031844904fe01041cf8444834b017c006805b000601b40d2849f094e140456a41a587be069403d83df104e02bc2248722834b111c2248723104e01f4094c1a50dbd01b602f8003001a01b4052c07b014a03b60d58986815f01ec1ee8063025e209c6e3850b103e0a22036c05f0eba14040068447091214442bd883911020964104400380be1d740014063833a0b8a001c06d0006017c1ef805b001a1fcc08d806301da113c22988650e4501b602f875d04b2000c02f83dd07be016c00687f30912158c03680bb01d60b8c20482830536113c13b82ad06be1c0430f406d833a02bc094806d089904a622185c910e6371a057c45300db144411a406b8ac6114c2268e3d1dfd000e02d805f025209643ae87110a02158c22385290005016e2b1805f0eba016c036873880b7003402d806b00be1d7412c83df015d09de2e386bb061e2d9c1db8b5a815f02bc2b180bb00c609da171c9870cd2384c0408e411c76398c1aa406b80be0964006805b015e1d742b1856f07be06740358277971a08d62bd88391102082652c8a4707d629720e9cb0d1cd502ee05880831cf101ae0318e330f39016e00680af00be1d742b18277001a188c0e9805f07be08d411b83dd04b2016c09481910ade188c5c689e70af614d4189883900ee14ec2318d750e521b3c26987bf0daa0d4c063846f0be6010c36f806b02ca2dfc77b8b0080b704a43f2879904120ba45c689e70af613e441c88810176016c0358b7d16fe02445b642779cf61ce212cc75300bd08d67218c8683a7314c08f8c8e809f076470e400d809e003403d8047130e2f14096ce371cc6045c6c580bf0e3208ba043c57b0a4a04b2030c6570de50036027800d00be191c3ae84af07ba06ac2b180610a5208d42828c21069e384c1d040618ac612bc01c8061069a143a028c0510f3900363f9800d009e017c1ee8647010e06ac4c38bc503a6096413b86130de63784720804b174d09de0d387cf045d096615684fe83a72f144c380811c26398c6c5822e810f0034027805f07ba191c334804700aa075c12780830d8501562b18bc502c6064c7318083034e093c309861904ee12ec1d08b470a1d011e0d5805e8073158c01c80830102069c26089dd04dd00e63378e790bea1302006c04f0c8e15bc29a800d04b200e402385631842151425a8358808f02040ce8e0d1c760d2c35482568073017c006856f0a6a013c1ee86470cd21c6c306825905c6308425d84cf0c22069c706400d8ade14d4027864700be139439c805506520184043800d0a6a01540d58bc5007203e423d40399cc61704041870104dd0036109826d007207644c38047049e00140ca85f10c3a16bc00681d2810f15bc29a851b19450186040819d0916045c24a80bf098238e202ac6690a16014642482570bde09ba027c05f0eba013c03084fd00a20274050869f010d0146027806109fa12bc323805100aa21ec05381fb06be1bfc38084fb0d8901562578c2080a31c4c21e8192809f017c3ae806109fa111c29484af09e20764027805500a2114414444f19c321b7a043c4f10325018603081290e261a7c0fd8086869b1be4380879304de1ccc1a6826506a51c4e0c1869e80c313f402f86470e2614a4392861b00c11c9629484468e3b28b443b8a8a8e27017c3ae87128e37006c0ec80471652093a389c4fd00be0f7432386df095e1c4c38d40bb8ace02ec2a3471b8ac6031c26086311d1d1c4e2b28c6304ae38f413746f3873e09941ae86f90385018603080468d87011c12786131b7d13f628084fc89ff076c02344fd89fa1d7402f44fd8d8615bc29a84ff09fa1a7c0fd8183013a021a27ec6df09fe1b0c32384fd00bd140e28180468007031c00186070bda113a27ec4f909fa15bc29a83dd03561bcc224809d1b7a0e8413b8e01018d1bce3a98003089e184c362c607018d13fe361805f0ade14d4094809d01421b1427f81a58ac6031c388850f034a1c0430344ff89fe05ec24a83fb045d1b1636286df8ac6031c3888ee30a1d1b16361856f0a6a)) (q (ReplayFast.packedGroup 6 0x184c3c9403f80860d7c0278e18805700e402f800b07060efc01581fd03f608f401f860300d500fe3018657051100ae01c805f00160e0c0158053018e00fc38088a880db1be4790403f8016017c1c1802b03b600fc2b18124807f158c6ec86f704f100ae1c18251007e1c043128d7f005500fe021835f0e2609fa01cc05f001600fc01c406b84fe0a241cf86f30e521e4c1ab819e807f07f43a980508073017c0058383049e095c0ed81d9007e00e202ac0550df2070c3c9813e80ab3c840218184807f0e0c12b8613049e076c2b180c70e22181c39f86f70d2900e602f83bf0c4a0d6c021835f05da1c4c0c1854e8017011c02f800b178a00e4041832d1c76398c1778dbf1b16167416d83dd016d00e6023800b007201ec71b8e631b1600fc0b68409178a261c117403f80be002c0238e3700f6398c6c582ef022e02fc71d8563178a03ac000803f1cf216741e9865f05b61c6405b8a070f5e0ea40b087d113ad00e6323824f03ae00e4023800b01d6191c000816d0812281c188805507521f444d9405582da102402a403f9c7618ac73c4039808e002c3238038801700fc005880f018d002e01f800b0c8e011c02f83dd013a111c09484491b7636f40358250801700fc023800a80a3158c09280c6807f017c1ee803f0ac60142035c167032500fe02f83dd0c8e093c0eb81db007e095c30984bb0ac6031c3a98606807f191c02f856307ba00fc028c711018e18c47478c63045500fe26080c680173bbc36f400393c6039c005400180be00041e0803f02260144035800280cb098410e83c107420cfc03282ff09be1792035c2610b6a0d22001c051007e017c0008003022604344d683c104c20e8478d806581c6148438a82ed07110146000803f0006063402f89ad1dbe0e14026c57304c20f0408a8235074100fe02f8001009a000c72d85f50782004e130800d807e1cc2000c01300be00040d58e2f00190006001800101ce3c6a020c51102c1004e006805f00063b7c0008013035605b420489e301ce058c1c286151b15004e0008b0d001a000422e856300be000c76f856f0cd2374c0238be900a2278c1c28162801b1404000c013008e00040068e2f018d003602f8e8d0026017c0018047000218e409580eb00ca03ac0208563017638e473c854500f6020461084090a22003410f40658e72188c0208c570472353a031c3850c2a1582009c0030002004c75f80130832000c10980470002046c03185631aaa34dc73c8815010633ca009c05f0006084c023800107aa004c349806317d2074c5e2826d1e2a355429080831a6e0b5c67940638002031a009c003008e000427287391aaa136c0638be91cc6315c03280831a6e33cc2f184171d8a004a020c489015e196201fc02f0f250006020805f015a02940568041090e000c02f8001007e3a34020805f19f201b4736844f0a5203b4179403f8ac60f146bb8749062601aa000c041015a02c4243800300be15bc09a800107c20efc38c82e28003010405680b10ac6000c02f856f03c619e4000832900c613a401f4063877e1be4031879c807f09b435986210b5e172c01f8bbb056e089a01fc00518ae33cc69b85eb007d000602080ad016204d42b1848703c619e42b7800300020b942744001871219e42b186b30c423a7c2ca812f0b960b743b980010f39078e02080ad016204d42b1805f0ade181414a83db00c61e74380833d04ca1a4209ac00300be0f140a78d7704f60f841c487390c46078c00281351a9e315c69b842d03e102b6020800300be02b416c80a1042a09f430d86510d650bbe7068e6304fd09f603d8edf090e158c302877304fa0f843ee839d0786158438c850f1cc6182a13ec487048e0e1413e86910e321dec3974215890e158c1e2874904f60f8417785cf042a0c4e27b843285df01ec0d58e3a83e3353c6798d371cce1e940f8884d057e16da16cc04100be02b40d58be8815b010402f80031dbe02b4243856f05b20f8412b839d078a158438c85ed05c6186c025869085c719a414a8535096a308216cc04100be000c76f80ad05b20b8c2f682490c3209ec13e861b0d210b8e229844f10ca094a16cc041090e158c16c82e30c2e16ec172c4b50a8d0b8e16c85ed00060b9430e42d98082017c0018edf015a158c2b7825303b609ec16c86b30b760f6c33480b70d821e7216cc56f0c0a0a562b187730cd21e72095c003025509f61328d2c84f70f1421b421d877e3782095c12b1e31010602f8e8d008104ae0958123185501062b182ef008217b4092c69108c61232020c2ef0c0a39b402f80030ac6197c09282950e5e1cc413e85a504f61d6402083bf05b212bc389850e808306ac08d804107120f6c313404187c201041d480af04390a5617786051cda158c001805f0e5e064c5d28759073a0f8431387e1052a1b6a092c2ef0c0a39b402f80031dbe1dcc0928edf0356158c397873104fa16941288253070a1b6c02b87110a523bbc28741258ac604943028edf0ee639b40d5880f0e5e064c18981d70db6135c171431383261cbc13f8251073a189c3f082e285df017c0018563078a1d2434481f38d061bb2024c191042609b40028c9119e6353c64d873b009207ca174c77d16dd0b8e28585051d2612bc3054141840205041d0422b8aca1cfc28740c38782396c026822b04021a7a044c04d0402) (ReplayFast.packedGroup 6 0xeec0b340878086125c558854b010e04b40b6419f9cfe19e438083610fba031a0ccc7310c7e1924183872f0ac601dc14187f680b31f4456d80eb02ca01620c2c5631aea22040cd819901d6059406387110cbe386c287416d94f628cc55f83bb0e3e3c440b3c7d1001f003c0b04087810e2aca0b1c46b0e5d021e021849f010d01061dd8040810f06a44df40418082021a096c12f025a010a09acadb026a1f42096cab3093a2aea094ced506a501662b180c70e221d642874043825204b402c83af0aaa010c53f854b0af22cbc20a8813107203ac32f86dd1aea0d040cc405f8ade017c0a0c0dd05ee19447514129808604a4545405980860164516412d808629ea08bc3f30506348a05bc0dd16d502b633c808b8e160d4c3528732808704b41d6812900b2010c045854b0a922b5c56780771526050410d408b825204b402c804302ce15542bc8839108a1dd44408b2f01d61aec04580ad016e058c08b41678aaa15e4422877510720eb410d81cf15ed045e08b8a9c82c715542bc8839055e058c0e78a7482c70eb42aa8579107235d40cc816502c60ad42aa85791072073c52e41638ca20b9c42581d707020e74132824306ba1c0423540b782c62aba056c129025a01640218b2f0d7615542bc8839110221143ba808b075a09dc10d82b5041202b405b8a9d06762a6205bc2af016e29c419d8a74816f0b9c1c085550af220e402f81d7057a2bd405b8072815b2abc19d8aaa811715640458167012202b454e416795ee058e0078414815b0abc04882b5139e29d452e865101ba3742045c277012202b2021ca37148629042a5841510260cec18a86e70cbe1b7451f8a2f14620abc15a8a2b145219441c0884b0d5e1ab40218245011504b6094805915662afc519854b07760054007830e825304a453f812f0252029c0964151855e29a20a0c5550fd61fc46ba8523033215ec0e481650a3e2b3c2048ac0825305042aa854b0af221143ba812d025205443a78807029e297c53c83a501962a220a8c129025a05041d785550a9615e441c8d7503322cbc54382c914be05942a58579108a1dd40758a890436054453b4129825e04b40a082af02520af453841298a962cbc1d785550af220e46ba819902ca03ac0b18129029d058e2bc88450eea054410582bd07b20e8c54c4151850e07820a0c059145a04b402c814102a104be33e87030e9e1594097874482a30abc5154141825a0164403813f857a28fa096c0590ade06e453d812d1bae2aec05d8059025a28cc1dc8dd70dfe053c0ff8b7b1e220c3c56d813581d60594094412d8aca04b433e874f0e0636ac097c8950dd904b609680bb157504b602c812d0a962aca096ca3307720c3c09680eb01ba0a1c1058387026e203c1468cdc825b28cc1dc85550af220e46ba8199107a1dc418780eb02ca2af40f0820b0e6e04b40ea8f10825b1b7437d86f50e421e4c3cd412b857620da05fc2b114c9016605f81a900b226e205fc1a9000202fc02c8836824b0abc53841178d6e1052076ca5f05922a1a061c2af14cd02fe0d48059137d02ee1598a64816f0e7413940b19d3226e2057c2af14e902b615e8af4814f0af456a40a5874a032a050c28d19c9021e082820d1c8e100a041c553045101b63b28065953e1b9c55e405980ca000402c406b94e60244531406580023a62030c7ff1d32016653282b114f501560f4805d00b2064a027c5630e320542026cdbf0cf2031a000c05f0002013c02683c104c2378406183e11dbe04340898064809b017c000804f07820f8402a862700be0004027818d07820f84026838880ab013c000805f04c20f0472d868d0019014e1308140809f017c000856f04b2021a000c05f1d1a0002025c5631cf238e40638081199500ae0b0864107762742005c03900560ef41dc89fa8003000400589b90572272a024c54b0895002e000800b1369011e332834480570c3c01c400b8056017c0058edf035605b40238409095e158c00089b906021c642878739090e2124679828f1aa9011e015805f00163b7c0d5816d00c6158c138804b0e5e143c3bd81c68057002c01580470ac6012425785290a0a1d64063404980be002c0d585011dbe0004503831119ea273c4e685770efa26cc41c81cf13e1011e02f8563078a1d243a586fb03e500ae00588470ade011c005805f0ac601241f0839d078a2f5c0158711009d0126023873900160904123824d0091013e06385f30c0d01261098c9119e6353c02485df046231ea023c05f0016011c1f083c50ac6031c3888e6d0c0a181c318846f03cd011e0058563008e12bc398872f0cae19141a986cf018e11543de87e11819011e2b78001134e1ce4005803f8a6a352201cc9d513a20cec4eb400b8fe6002a015c0a700fa1e72005c05f008e002c1df8383005600e401f8bc5130e013c03d812c809f01b4127825703b6075c30981c308c61c640254039808e00ac02f800b077e00e401fc1fd01060cb471d8de10f2500e6015805f00160e0c1df8047007201ec71b803f1cc6137c380805480731ce4023802b130e03ac02f800b07060004127825703b618941af816504aa02fc38c8a07032e26ca015c05f00160e0c1df80390056028404e869f009e07f411e827f05121254030404f87060efc04e869f014201b402781db00aa1c041ad804305da153a027c2510512)))) (q (q (q (ReplayFast.packedGroup 6 0x15943784081820e1e52025c37f020501062a9813d0b1500160028a7f0096001402080810a92270c5678541035612bc56c8a37014214441fe40a180820014025800101020ac42a48b9b03562c3c38f81cf02b62e62040c04b000a01044e180a115aa129c35d80808143001402589c300821fec56c8ad70142147c28e8ac1159e1c7c04040a19a1202060d58a3680b7147c560400f801e3cd202cc1670aa61cd438f8058807f29cc28e8a6a8073269c18889b30e3e273a015c2b11455002e3fd8a8a800b0104005875d000a00ac28880070e621cbc31f86490d9e1c2c38c85bb00b61ac2015c041000a07142a5802b092e127c0d9817b0aa615dc41c81ab039e274a015c04100161d7400281c50a9615ec41d84c5005606ac74687310c6e06cc01c803f0e32115c23a89cf0d76031458a403f801601043ae87310a960014015856f0e5e00e431b857b1076131406686dd0e32115c7b784751052103201cc56f007d00ae2bd883b098a20e4020800b0eba00140e2854b0ade06ac74687310c6e06cc015803913f62e4438c80c5187500e6020800b0eba1cc431b8e8d0356152c38c8457039e11d44e880c5161500ae29a82831a5600e40e78a8a801700140e2854b0016144400384af018600ac04083bb01e21d92015c02b14f90206566802b8a3e09da005c1c501022bd4040800500961ce42bd81c500822a2c41f83630002152c0d580a1030227bc0058a270c7600aa040c00500961ce42bd8839008202040d581cf147d0206002804b0e720714020854b067600040d581d5026901462a581d280732c641f98b1a805717f414886a0800b071402080390eba0014099802b0a2215c402880598a2212144378afe80a312bc3988e7f0c7e1d6425481c6805704cc002849f0ac607142a5804b19ea15dc41c888100a200ac0e7865f13a2031c71c8e79019a15140408e5880a30714002849f139e012e0d98040800b00e4020875d038a152c09980050a22012c25784091daa067c385404b8446121457f81cf1071001601c813300821d7469b86930832152c2bd8d49107614a42628e8d03661cc439781990c6e18fc324877b038e013c02a8d570096115c00285e70d4611d41168d4e807301440c280590aa6014400081c50a9615e441c81cf03b204cc01c81970e621cbc0d2859b0251076602c854b0aa615e441c81cf00a200040208133032e144457f84af081201dc38c8ed51cfe11941358b5f0c11065e2a580590aa615e441c81cf038a014401c8001032e075459041cf910235d42b1830b1dee073c43b41d58a96074c1658b0a83a7154c2bc88391aea158c185880d1dee073e2a287a8826b154c2bc8839110200e4015880d0cbe1b7409a41978a96016402881c507760cec06680150dba197c09a86bb147d04d62a98579107235d4005803901d60d0477b413383560102050c54b0d76073c4eb405980a200040e289cf039e2a2a028c1c5008206bc02c8135093a04cc28880a100a104d62a981af0a9615e441c816d0ba9028607580a107760ef459040a18a220282099c49d0aa606bc2a58577107205b451f40598082071409a854b00b214442428051095e3b540998e7f06c21c2a02cca8b035e290c1dc8058826b071409a849d15e904d602081af038a152c09a84090a52059422380eb032e290a09ac1c51516071402081af0a96121452183b90269073e15882bf1751001e0038acb0a3a2b0a0e2c5410081061624e849f139505fe540851d151105ee3178a1e82a30e6c16a414f8a2620aa097c39f098504b61df8e40820b000401140d984c2019a056c3c70389010e1d78800808301040218ad6810f19443994043820a03640978041010e010c53f8ac115b228dc252851f138602b450b812c820b010c0208087015f2b042518ad4810f010404380d9146e029c0978ad9015e1c7c50b40a7814e29fa06cc087008229fc0d4800102a1030e24e84971591028651f8af50aaa208a02bcd7302dd014606380510be6015a02fc3ad07620ebc59140418a96010c24e8497010e0104050805f14fa0eb451a8acb025e2b3405185110a3a2b0c20087eb0186086c6418a9081470eb4018405f8086021c24b849f093a152c02080a1025e017c4d980af139d017e097808700be02bc52080a3020a036451641059482154c1d885630a222bfc0b784af111614143ba86f90e02086c2368ef5145d03662a983b10ac605842bb824b0cbe211436e8e390e2e1dd42a2850f04360ad4157817b145e28a451580d9070203e475f40af8762053a051ca4114621df40568afe80bf04bc0438a4315ee2a2c02f810506ca0ddc1b98a5d153a186c05187cf015d04161d7855510020c140b284090909017e1d283a314ea017c54e40a1950e28fc56483ad02fe04140508aaa82ff28fc57a814f82ce1c7c10b410595e61bfc0a781350a22147473f84af15bd02862aa8a87075a2bcc2b1836d0142144428e8adf095e102428281650dba15f44008cb10f55028609a80588083010c24f8497008206a44e0404d9ae20242020c1850a96010c24f8087039e01040d489b88083010400088368083158c0828799018e0fb432f86730cf205fc0208163009a0e1c10580a11911073e42881a9139d0616021849d093e06a44e541738e9e1c0c0b1416d877a0612043c087156502b676a80ad018e05cc0988192825b) (ReplayFast.packedGroup 6 0x2962028caf314e21fac028817105822a6426e8a58830f061c53281b5039d061e0da811c829305c426e8a60823b0b240f04065859228aa006c00d00ca2a1c55d81b50576272a032c1e9001b06d400680651576296416689ca80cb00340da8065033a26fa032c2d3059e26d2006c1b5001a2b5455d89cb15e607b457a814904c201940d68a3f1e3e2aac71486e715ce0bec43b855d01d62214443888b098a1f6c3ba80cb02e20e3c54c811d02460cdc0eb807703d619d456f82a50c6e153478785e480cb0dcc1b68a99038a2aaa006c1b5030e06b40da800d03fe07545198f1f00ca2a7c17d88771c5203ac44480750f5a3bdc0b285811bb507560068581036a07fc0d681f303aa3c7c16989bd1c521b9c03a82fb01d6215a0ffc1ed157e0b4c4e74187830e2aca0fec2bb139d07ce55e82d31399052632b8780801b06d40f181f3035a09840da87310c8a1cbc2e688b7068e15fc295800d003611ac74d85a104fe05540a4400d84c21dec00683c7070e082c0c48d071942128470a414988d60714186868d0b4206240a441f3836a0824130873110fa07f469181ff03e5082624c84a1138107fe1f98ab505a627120fec731036a1914705870b10f616840fd8387041607cc24c8d0683f709841e38db683e72ac416989c083e32bdc1bb8a5c83d306d40f1c1e314f6079e2c789b883c70af415f89be83c30b4c4db41d585a626ca0e7c2cb137d069615f8a7a83470b2c532419d85a229320c3c2d3138500b63988649100e1c0c1e58163026a00b200ec855003a1c220b3c0c905da03620b1c74f0e06058c2c8816682db1b3c36a85b082cf19dc3d9401d9c1219c46c2885507a21ae43608583074209ac604801c805b1ecc33b802d0e1611b46f087e30b5609aa0aec1b30045014e1e4826100a5056e3a7867d07fe1cc46d586b90a4e11b20abc3811ca504d6381874f02ba192439841119e662daa012c3d1028a1e2200ec0250f11006e00e801b01c61c32087c0050045042e173815f16d639941c0886081f3041c0fa82a88117195c39486450d561fe42d8406783ea019c15281a504d2022a06cc57302120362069c0dd0702075c6c5841f04c61bf404c81fb098d016606e8058815f0b9c1c08dc102ee21c2029c0531bc2193427484e71c0d014e13083c91b1e034c02983a10542043c30040a190f6174c0ce811102161624234843e80db2aac1f589f0803f01e41fd801f010a39bc766406381f2018a02cc87b0326055c01d846908f216ca01dc1010073026c09b4005807200ec559800500d9013616389c2800b075401c8ad500762acc02d80050a1a00e401d8ab300da00e456c804d007201642a48acf00ee2a4c00281a9146e00ec5598ad702e21fac440815b01222a8a02cc03900762acc1d88ad701422a8c373876503520162050c039000a2b5401d8ab3020e008402dc2c914d1013601c8ad9000a00e401d8ab315ae05ec53483a5009a00e400281a9146e2b5c01d8ab30762056c02d87eb0b0a086c5678077152501360268aa280db00044e182c714d1013602680ca80d7056c3f5405b9072061c422403b807200ec2a08ad8807700e456b803b15aa06cc4e184a7035628dc0e7883900d6016c2bd4059807228dc02c80ae807700e4002803b0f4e28da01dc039000a028456c8553007607544e184a5158205b441c8ad700d7154c01c871f03922b3a02cc3bd00b100ee0d581b300021d7400280a1007226b451b8ad915ae270c1de872f0e6218fc324806b154600ec3738acf0a921d92035ca691dbe0b0c528403b80ee0e2402a807a807300e4002813500761e9c0c2403b8072001401d800500721f2409a806b02ce06ac163854b157e2a7c1db806c82cf152c4e785530af221143ba81ab02ce26fa035c7c9000226dc53a8219107222040354167874a0b1c74e896c826b06a401c40a585922bd201dc68f022a031a01cc039014a28cc01d800113660b1c515403b807600e400280a5010228fc24e8a331486154c2a585791072220408382c9145600845188091148102962a080050072290c2a981b3000226cc51580a5007200045158a3f059626ca052c49f018a152c3ae87310af218dc0b34039814a15bc0dc85410071029601d803880a32bcc53880a5155500ee09a8004807315bc02881b900a200e42aa854b000a00ec55f8af5093a21fc597884501d61dd41648a75004209845578559153a03746c582cf14b900ee00281a310722204320865f0075076e1b28b1f14c5076616483331555014601c81b3000206140288af5139e0b2c53a41a38aaa152c00285770a22041c42b403980720754421403983aa00042aa854b000a1d7439886370072273c53a849f018a15e40b3c83b098a11d422b85630d02068c2a3403983aa152c1de8051093e00e40b341d5810200120e9c3851359069633d8ec680f70f041a981a50cf6184412982a5054601ec750826708d2064a0e2c3c71c8106963ae84350e16067e10181f90711066610282a4832f098413941818e62166c0b1413b878e0b9c1d082671c42080c100870f08d61c3437e8649027505ee06e84b082b72204320865f1aea20140758599078e2c7c10081f50f160e3437e869b01ae064a09ac68f007504ce3a783e881e326b41e082610b0610ec32880f10f7e09243594129820e0082078c6511725030e3ae84248143)) (q (ReplayFast.packedGroup 6 0x60c73c413d8a82290a031c13d00c6002c09f80750ade056c157814114d904fe55b813d827a001204dcbeb0c9e10bc06f852f02aa120c3b7846108be026c387860f08a504f609e8063072201d209ec00101ee210a092c549008d047e25386ba80c7002c0f48063009a2ada076c2af14d902c609f8a3280c703dc002400b801629da02fcd790fa1002e000805f0366018c51680b1021e2a244dc8a7f093e0dbc00540b18a2e018e031810f145a2a244dc811b06de0a4c5454063951202c44f180e700c60dea058cd670ade02c436c8ef51c160c6403b8b6b02be190c1ee83df0fbe11f406a83270e2a327427181e5038602762998613013a113a058ca2d0aaa05fc540878d10722204149871d15161b9c53c837f023e04b2055c0eb025a01e420886f9106639b4319846e80c70e14073806280bf00040f480ab14f6017c0028a83145a2a2453f813d075e152c56d81cf02d62a2c0b18a7880bf02ac53d864f17ba3bd402f817f145a2a245408a8b031e1524058885d15b6049454140ab8426001453d8a83145a2a1c53f813d0a9602ac0b580ed059e29e40698a46842706b40768a7a841b0b2452f41e98002210a09ec4e503d22a22000c1ab027a000453d42098e9e382a09ec1a90279080e2a28202827b06ac09e42038b7213820bcc2b3136d04f609e800110a205e44df41ff8a322af2058c64f17d61b1c05841cf8a32073a09ec1a9000206ac09e40838a92020a09ec9bf157e2af409e84f302f104f62a989bf000a2acc03a854b093e146409e8cb283db024c54f40418a321b9402041eb857a2a620f4c5191505013615e8ae6800306a4000401d8db2382c5f58760800300744dc801d1d0e0414544851900020134428858c809b0f542b781e91516013453f854b049507a632d85091149007615d801d1375075618880770f81007615d83ad07aa00740f189ca803b0f5400e84f3000a01d43e089cd139e270c372854b10b9073e372885c8397041474c41c7858e298204fc2e10766097440b409b813e026c01b41bf81ba1cbc6c58ba4837719440df80870daa06ea0dfc6cf010d06ee33385bb1d95061e0c3800d035b038442f412582ca1b7411f40b18aae145425683d70162221422b881b07e211fa00ec74f02c6382409286770039049e09385f70549061e0c38391001900b63a7802c830f06cc0c340f781ee10ba0cec4050901065e2b5845d12f905ce18c85691d561cac13c416d8ad2041c77541498e5e1cc42e685a881ef158c06f845d07c603da099c6550e1d01562eb805482570e7c175842a824f1c0c0e38834824b1d3c29b817282471ca466040f38ec203ca08fc39f08cd045e399816d04ca18d2079c73101e61cba078c261079e00840988d8f09be37843c985d904061c1205dc2630b6501ee3778aac805f00bc0928aba805f0af405d400d801a06dc017407194e61b94536404d95121b94541400d805e00341fb802f001a01ec0388ab314d2020402640cb85862932038c0cb14ca02044df82c3149a1d6c34083471d7e1ac45588133093601c408b8ab4819702040658a73037629d44db875b035a28ac1668a4501e2048c08f868106a23afc3e6812681e3201417d8d750dce1fac0a48a62819702040d68197010203c416383a5139a04ac0ce87eb02e2032c4dd84dd137906766ba888110ee166437381f5137903c604080f0832f0b1c4d941338e6218fc3978ebf0c220d4c298412b858226d2078c1bb018f0b1c4e740b18e4e12b40df83d680f701ec715812b016103161578a6080f706d4017406b94e60abc54440338eba03c2017c033001a3a3400680c7005e2a5c14e8081139100be01981ab147a063c0638033001a1d744d68a6f074e0bd41e08ad315de06cc4e480c50e621cbc31b86490c7e01540998aa907120ed403582e100f62bc456e86db0e4e156c373802f04b61f9c44588110b8611cc32f8ebf158d04ce53789c9006600343ae8edf1d9d031e542803314de0ac46f74033818e2ae4577800d0066272414e8a9706e604cc4a98af10762108c0b88ae50fd612fc3e48aa905c21b9c74a4133801a00cc0dc40c7957200340198de7139100ce0cb81a9157229bc1d280c715de28f41d78033155235840358af10ab61b9c412406b82661d3c0ce8ae4806728f40638ab914de0e9409a8af100d62a5c26e813b176e00ca035cab915de108c0b8806b15c9031e0638a6f032f2bbc0cb880715e1065e3288ab9072a0374399814b05121b1c0e5831d152e0e8c1b981711b120c22063cab9055e2a12006c00d018e2bbc0cb89c904ea1d4c57881cf03aa2a140f481ab147907a61e0826107420b7c14e8a97077a37ec0f581e115521b9c19a41e184c207ec10e8203040214843c98d8e83ab00340cb8e451391073e0068aed032e3c1c4e4419d883610c454b8e0b15b9065e0d980c7801a2bb455c80c705a62722063c00d15da067455c83950296037416782bd14ae2a141308129032e362c55481cb152e0e8c1b3855905c20c0c3f6401b872a055400d80dd0922031c3a186890e1e1e4c64e803b08f10676006818795722bb41648a6e801b06dc0064051857e28b2006c00d030e2aec0288a7103da0672028c18715762bd45388051033b0abc5434051830e2aec5798a71035a28fc0288d7511023bdc402864110ee0594075865f0dba1b9c5558ec90582) (ReplayFast.packedGroup 6 0x9601e8e0b004900f6012856f002e0bd400d81b907820f7c5b580d51ace057c77a86d9063201dc732864308fa0c9c271878305d604ac0f28533019a069a012c2f5003600940c6856f002e00940dc83df063500a616882c314e1009600b856f03720094212856f02ee00941bf82e7002e277c29782f500360f046b3812d04ce00a40fa80ad02ae059401e80eb13ee02a43c187290662051451f84dd02fa1cf201ec2f5003607d41e08157015a15bc0968267002e0dfc4ef852f054a1e7c3c1832300fa06440ee89b309ba273a014c12302c500960bb8025025e008a012c0171ace0f7c17a801b078200a406981770e0e00a46b383df05ea006c1e08085021a044c01286fd0f061d1c13480a9063e1ca423580c9007a17e2064c1010ef1021617a801b054a1a34343870f08d619542f28711198500a62b7817713be14bc17a801b07820f7c6b3813f0172032404282050052276c2298a4f0466109a09fc10d022604fa064c2a505421a34343839f0191034e0fb81f901a61e1c012878304d211aa0bbc2f5003614046b3817681a70f04196829f03f2327404780d282fb152460141778ac611741f34095812a0a9410285ac82c73ac423b415d800a2b9c55b82c914d9056e1678a7080070984001415594c6024c53a414183da2afa097c4e50e0e01ec088c56f0a5e277c6b1407b9caa01ec57b40db937a273c31489cc802f005c17a87a700350326091870e817b19ec0cc40b9817a0e7c1338eb10e1902be14d8a4b14ba1df452d408580fe209c05e87d5083d00966b38714802f0bd400d811505ea006c04280b9002e13942b781a9015e04445b5815f01b615b470488550f12009406486850d16325436687090d7e1b4c10140db85ea006c4368111002e139417a801b017202bc38385a302be2dac0d483cd01b604bc36682611b5e075c15082810b3e0c92097c1a11cf5044617a801b01720444057c9e1015d0446042801709ca0bd400d886d079a036c1e68e211be21cbc0c0845d1bd903f61c08e0e80b7016c55940cd8c2618640e140b9819a0bd400d886d002e139417a801b035604441e6815f01720e2c06d812f1d12388415080fd054d04460d480850356005c27282f500360f342b7852f13be04440a082e702fa3884396818082830e2c7088d0b18b618f470b4111835206ac6b387870f8e05dc62d863d0716385c685408582aa04442b7801709ca0bd400d81ab0ec204540d487b5079a1e240128e21074205041338733015e197436682ad03be064c386823b010a094a08dc1850236270a0aac2f50036045417a801b02aa1e240d88225055100961cf82e7004905562b781ab0ec105160a286970d3235620a2cd5f0d3a356a0a0c6d70da211ac2ec8ec6827f1c343a38eb082230bd400d856f03563bb43b04109873e0bac2ec82a2820307e4309825681b70e7c0a24017802e06bc08780db004503f664e846e81b70bd400d81150ace39ea069c70f0caa070a066c2f5022a006a05bc64f17d61b5c36884e7011e0a9435685f108d5005e0d482f5003601d400283cd097a359c0848787002d01ce27289df0a72152c142852d1545015e5798aab08622b7a00ec513159d006e00d80570016000400e80b701860efc1bf81b305ce03340398839029e042c56f89c51c462b8a039cd7500e628244e7409d8aee04843eb887f15ad0076000800b00ae006c05b809d003901e603c8a38813b139438384e5031215bc21a875d0a5e277c6528d6309de34ea00ec1b309ca06242a8856f019a02746ba8839029e01e40ac80d30156279400e40d38a9606142bc40cd947e29044d98a43094e14641f78df8816f0a4c00d409d93d21ff44de403788ba040407e80db033a00da04dc569091d00765b580e51ace057c5b58e0b1dea1b6418c83df0c8611f419381e50b7e0274271401b819a006c02b800b0002044409f809b016e002c02b801b019a0004088813f0a32026c2b780d3003a152c08580aa813713944ef83ad01362b8457b85490061026e27289df0ade034c2a58549159e2b8c04d86e5181e2712069c3ad1a12073c56d89cf02d62abc15782b514ea034c52e413f82b6006a05bc2bb139a0abc05b8a7282230eb42b78a410222290c0e7854b0a9228dc2758a3882230abc4038a2a819b002c0008a330036015c1dc80638ade2af40318ab50412007455f8ab30163152c0e740638a9210c40e78a9f02c62afa00dc06300ae002c000801a808f28cc4f48a9e803715bc08880b100362b7c2a4814f0a2612b4684883b1396206c3f980dd072a2b5405d814b0dfa132c1f9803b80762b2200dc56f022202c415e83b909ca15bc55d8379156a15240a784ad15b61f44684804710761fcc0b580eb137e2afc40d8ab3153e0e540a4814b0036132c1f98ab081572a8c7148ad880f32a947148ae280db2b6c0b58aab153e0b245314063805e002a02bc06302ba01e402b81b300c5015e031800b027e01dc00285410772015c03685490aaa140473480eb0cbe066c6ba87ad107222242bd86411446129c601405780ee0ee42aa851103aa121402b8cb480db00142a083b90aaa342456d87d10aee059441c80ab1102273c33680cd00da1b9c512407980c6002c0008079027f145c002413d8cbe39a203cc1b300ee28e42a4807715fe158c09e83bb008e21740b08b4b0dba1b9c32f8b2d00f2))) (q (q (ReplayFast.packedGroup 6 0x2a5454c8e2910fe2a3441c8129012600d4530401f80ca155400283a3003e2b9c43f82c910720ccc53685db154d007e1d1854b00ca01bc040854b1072007a040ce290126027c01a81da80df01941d18e290a960ef41458555023209b406e81291b1e2aac46c8637093a21fc18780150eca20e441d806f107d0166040803180ca02740188abf000a2bac56c854b000e2a741d1803b808a2bda018c065013a016406a80a701a601942aa81190a96036c02482af14e203741ca80af0062025456f8497007611a206dc54b01a601942aa81190016233454383a3093a21fc164830f002a1d9441c883b107e1a5c037c6610cc61a646ba80930afa01bc04f405980ca027402c80cf956602f4051c54b019d016603280050ade036c54180b70a9602540518497158a03b402c85fa81b7001c06d8a9301eb108c56b40db800a03d415780fb01a2036a07dc0050ade037432882f7072a0a243fa8de9065608440dd89de81eb0014066800a81d33cac54440db800e0316062800a80cb06cc0038005035228dc51d8a33145e154406d8a2d01d228fc43f88450eea1564518812900c903a60d48a370a9628cc0028a3b01d2290c0038a2f074600b45208a3107560112074c1a9000e28bc51980051476108c52040db8352001451d8a370a96001c5178a330746030452040d780b62b5206acab314f6012455d40d3800a2a0c5738049016d03465368a75084629ca067c1cf1579033654180c994f62a2c2118a8881871d841c3820b00f63442060c3ad008901be393806f031e13b40b486eb080e116c07a878f03821a9c26483f907ea074417c8412811705240458116817b001455b40bb8d26078a056c56b015902e608d800c816f001456840b58aae13d204ec3af013902ce653800c80370bd400d40af819e02ea056c769031502ae24e8068815315242a885750999027e2a9809e81330ebc2aa8098808b154428c85a680631c9c1d7818f029e12b42898839081600c4760816104962b6c22c845b00de1784022404f88ba013a04fc3b1060902761de83b9177101fe0c7816b00fd02661b98342812b2cbc1488414812735d4440814d1ded00a61b38028810b01f42118bd280ff0ecc170855106d21464374809f067214f405a40798d9201e203ec0931ae2156203cc3691e5101de259809a807b146401e40738bca165c1534035875e0e942aa8577060a01cc01a883880e70e942aa81d90aed018e1de81ce809719fc3a781270971010e22e85bc807b0ed40b5852d0a722b6a014c16b0085005e3ae89ac800f001c17a801b000605ec00382f50036000c00b850d000e0bd400d800304c215bc3b081be802f06cc001c2f50036001c00b856f0006012c0dc4003802e15bc0dc800705ea006c081800307be00a2001c0170ade06e400382f50036040c1ef810303a6000a003c00705ea006c371803d0216018a01ec03d000a005c031800705ea006c2b787070312168c0ac8b6b086a3bd40dc846d01ae04c405e4063800e0bd400d86e3007a001400b8d6b000e329c17a801b13be01cc0318577107221146ba877500ee290c5758a75075e3b0456d89e9074a03ac0b28aaf0f8603f40f84077800e00f417a801b002e00144ef807300c635ac65383b100ee01e409d816110ba1f441558ada80f30014012854b0aee217441c807b1102083c5744077800a290451d82f1039d01ce01e80070eba030c0d9812f021d018e00b8a33156e018c1de8abe807b001c17a801b0a2e005c2b784d5007a005c036c56f011900f605c80b701fe1bf201cc6811cd1009600280ab15a1007e2a880050139001e00b8007003e00942b782f500360b9c1e38e2103021d840dc8039070200f4522815b14c900f601e82c100af0b2452c403d949a0b1455d4039838a099c1738297081e1c3409889f31d61009600b8007000a062400f82f5003615bc0dc80251c163aa401c4025800a277c01240399dea2dac0af86d902b204c406b89410cba17441938b1710420e2a012c15d007201cc01240399466019451f402580da0ebc1da8a9e803f06cc012837f05ce001c002801705ea006c2b7810f0236042c09689df0a5e099c2bd8839103a007c43880ad1b82059436e80e90f2e064c4e288bf03b9007e212837f05ce0f0400f8eb11dc21c3436b86d10f3e27dc04a4025804a001c0d980299c160bd400d810f031a04ba012c75307be06cc0038005004a0a640ea4025800e005c087811b05ea006c2bd88391102055401280291dea39945b586d90b362e1c18685930b7d00a6087807901b61524165805700f90096003802519323bd2012c0db005202ba003c025088202a417a801b004a02e401e80df085e1bf410080ff023215bc01c8535000e31fc6498cf700ee080407f82a5015a0e0404c85f304dd01de05986231aba177c11086ca807b02a403b89df002e0bd400d80250172030421786fd01fe037c066838b010a0f3c01e807f0191033607f8099026d02161c5856f007214d43118d0b1aba0dac11b8a530a92021434c842916f20b245ac40c18366009205cc26701f6118406880c08153009417a801b02da02a203fc0df017201fc09b40c9879e042477083a10da2099c2ec870d01fe0a92054c0250ade06cc3b0401f85ce007a042cb8b05d22e2203ecb4d165a1df45a54077804a0bd400d81070a0100f62c885930265) (ReplayFast.packedGroup 6 0x14bc66c8ddd1cde31fc64981bd039a04e40048ca4801f00d400781ab0056271c4e28311136600142a48429077a017a015c9c5139a26cc2a48062801f00d417a801b0ade1d8439787310b9a002c08289c7009e03ca005c02f137d000600581ab001e002c0d489b914f6072c0058001001e006c064400f801606ac024800b005a0464007802b00460c0415d8ab509e615241be8aba8057012400580ad09ca0124005802d001e0aec2b7837909e600aa024c02d0092012a026c0a31565012e15d80be809300b40058119000a01d400780010092152c0598ab301420212024c119000a01d41dd81cf05762af2017c423139900b600581ab001606a4017802d004613cc002402f801e0eec00581a9005a13cc01b402d937e0af44e5400f8016006c0d481fd032a006c6ce400b801600b4516400b805a003c00f81b314f6002c540801d150e00bc00f400b801606cc53d83a30a920264544402f835a0832016c00f0062003c00f81b30fe600ba015cabb024a2ad200ec0df0c9e10e40c98d530842120a007c00f003a28b2012c51914810076012800f003a01240158b0d00963a3408283bb190600b459280b1164d00b6016854b1662108c59d402d8776073c016404b8776041417881cf1d1a00b615d802c8093003c024401d9366003e007802500960074026802300a30c04002404d877a013428b8a89016229fa026c4e50016006c066404b804a15bc02581ef009a023405b404d804a012c00e87fd0f5a22240f78cb31086145c56b404b877200942b7801d0096271c0468004809715bc0468037939a02c44e1401d804a15bc0468036801f003c0368024801f001401180b3006e0ef40e7800f151202cc0f7801d1a11003e0598037077a001401189c51372144c007403780362b6454581ef139d00960128a3f006e009402840498036290a01bc9b3004b012c543803700b6015c0124037804a016c01b80490096013425383bd061e005432f80eb1066008a02dc049006e129c1b7804b151101362a48a8080930124025c061004a00dc0258e23009a015c02d4061877200dc3fe87ad1112012c1eb8e2315e5016e2a48ade809b00dc02580ef05f61b747118d09009a14443dd87d6809b342428887fd0f5a22247118d7510720ee42aa804d02de2b9a026c14f15bd012e025801b15e9012e01b87fd1aea20e4012811f094e013402580578602008a025c5490095013600d82fd15ed012e00d8ae2806f26e401289cb0fe605e201ac01b139d009601a803714fe0014011801b0049012600d8a8a806f07bc01b8e2315a900de0f7801b15b100d64dc801b139e272c02489c28037001c00d402d80ae282a00dc01b006200b401a80011dda00dc01680350002006c00289bb058e17a45304035809a00d400dc0070036012c0168a99006e00b416989ba806f0a4c0168a8e8037006c016800b03d600da023c54b152500de016829300362a3a016c037008e00b45398293157a007c157816d1511011e026803710a22bcc14981f2806f00dc0238197003d011e01b8851008e016c037885107ca041405c82fd108a1dd410d83ad197e079a02dc03710a20a4c4df8abb034600dc14989bf10a22aec1498cbf0349011e01b81a9006e0a4c42880471dda1fcc0304047806e21441498005016601d44ef8047107a1dc402d83a3018201940f3406f823a01ae4e582c714e101960d88cbf0dba04741978ade80b700dc4288293000a01d40598047107a1dc44ef89bf156a2aec364807906ea2a7c52680bb02ce068a01bc04d003e037c2178037003e0bd46d68143013500de03b803702e50166363837480af2f7c0f78b32809b0a4c421404b82da007a023c551024205442bc4003800626ea022c55102e900ee070865b1b1d00d65ee801e80630e4400f402d835a007a014c0d114c900962a58a8b151202ac5434021804a152c0ca818917ca01ec3838ca902d62abc0e78aac803f06cc00f8021156601942aa80291576065405e887f107235d4023802d14f603c453282c501f22932016c02100ca065405e8ab30aaa00a455d887f107235d4023849d003e00bc0ff8abd000e2a3c0458ab50152052c1ca4029804200a453d80bd003e019409a8a9f007a2af2014c02100ca001c54780bd003e00c40168a65153e01fc55e4021806a01941d780070aaa00140148a93152a152c01d8a99093a21fc164830f107229840758d75004227a4546403b805200d4003801f00ca00c401d83a514c100a601a8065000e007c2aa8005074600ec0228ad115aa00a455180f100b50116032801f000e00d41d1803b000a0114573849d009501162a58065003e001c01a83a300760ebc022804b093a2bca025c54b00ca007c0038035074600ec1d78555061e15e40758839108a35d43ba857d0f8605941b28371041603c47078057148900ee1d78555026a082c02580eb1e6d00d600f8005006a2a0c026880701d900d600380650076016401a8a990592298201ac0d7074600d202cc03b000e0314032801f005a15541d1805900522a8a02cc065074600ec1d7854b008a01aa01dc007006200ec0f5800a807700c405383a30062019401ac3af0a9601140744031900e007e00f8abf00ca00145758007153a0e8c56c854b075e00ea00fc065077a033c00f80071526001407a8ad0803f019401880070aaa00142a58059003e)) (q (ReplayFast.packedGroup 6 0x7c01283c1004e0e9c00780150926006a004c1b900461cc4399832104c200b41e0803100661af43c085e51106070a001c1b30056003458681b7002200d400a8009003e00740d580270836006c0158003001900ae0d9802a806f00ec012402b836e00dc015802480770b2c01a40378a2e0032001c003057e008a01ac017006a2aec00681b50fe601aa01ac1b7002d00ae00882cb002d003e01b8abf003200ac53a803b023200340078af5057a00d201dc037157e273c2ff800d00562c3453a4035806a2a2a015c037157e029401b8abf018e00dc55f802b055e2a2a015c0190056003201bc1b7003100d600686e1020e273a017c02f00de068c4df40338e521efa007c653001d00c613083c1074100be0378aba8057157c021400b801a002c0118d970042003400580230956009416480168017004415d8020800b00341808397035600bc2b38005096a00ac0108be71dda002a015c45d005600c4119847e8063192c1c9402f83520042000c001002100b6000800980120042000c001030d00ae000841c8053000413a4027800228f2012c00114dd008e0008a848043000455c401f80022a5a00ec00115c9006e0008aa880330004578401780022bb200ac00115dd004e0008a56802300044e4400d80020032007c0e108ed002e0008cd48013000414e40078eb636a2002c45d1ead000e1e382611bc2278c073827f09be01746da8072800300742a9800700060464000801b00120014255800b002a1fac440854300f6008c00380150fd622041d88016801700040018119000a12ac004801d000e003c32780150fd6004c44084a5001600641808011004500663e58aca8017000c003801d0012000408c8005095600543f885230fd622041d883d5002e008c008800b1535005e2a9813d0b0d002e0a7800a802b0b1c539817114c1004e002800f17d6004c00083190d9e139c04783530c9e002400e85530fd61fc444085230a8615ec36e8511002a0c0412f40159aa6081c23880e48027000400180050956002400381c7000a000400184ab001200741638a73007e025a007c0090002000c08c8005095601ba002c009003a001c0018119000a008c00b800f153601f4556400f803a00240018119000a008c00b80130762001c0008ad70a96127c163801514e6197c00740178762001c2118047039d004e00181190012001c0008025002e01bc1ea83c70142004a00bc00907aa00a2009c01b0ade1d8439780f30ef6004a004c019001213cc2b780190012145c6fa80028013006400e80030232001401180090eba1cbc39881ab0c9218fc3ae80050036005c010801e802f000400b875d006600140038edf00561b3c38584e7033e0a94075802714560b0c5144027804e0bea015c6db0d720444013c6e500e20b0c52d40098006007455982191072207424f854b023200140118009000e2a3c00c8001157a0104034865f1466003c53280270016032c000811500cd009e64f80b4803300640158abb005a2aac00e855300062bcc04888890a46072456f8027023238a402b402d804e000400184ab14e2007435a82c314b100ae0008003003212ac015802d0032000400184a7023212ac00e82cb005e015c5398a63007e020c535402d803200b40d58001000612ac00e800105a20b2c51586b5148900be515836f14e500b600180010232006400d856f0ec21cbc0dc802d0f92008a016c56f000604640dc800109ca11743d8886d105e051a00cc01d000e000c08c8001017200645478a991526152c0d58a2f062e0b2c5304009803605040048ab2805706ac0d140299d6e000a00cc0030232001401180b9003a009400c8af315760dbc013c1ab147d00960018119000a008c05c801d000e006c2b780c30356007c714836f1559007e51b8a41004a373451840198006046400280230172006400f81ab0006001400d82cb0051007e00081fb01b206ac55e801f09b20bf200fc01b0ade293455e81ff00b20bda00cc0030232001401180b9003a00647398001077a0dbc0268a730d6a0b1452d401980020f1c0018119000a008c00e8261003228cc51b8a4103c2152c7728040803300041de836f009a006456b401d8002006c00e8a430056007c6cb8af4803f009c00f402b803600745218d9b00362b642a58003000a011424f8579108a1dd400e8a43000e2a740008559155e009c57a8053058e29d2013c2d30005007e00d8d9d003b065400181190ade06e4001801b000200742558a750a2e0b2c57a401d8036000c08c800500462b642a58555093e15e441c8d7513d22abc000801d14ea0b1c55f82cb15ea1d7476f82c314b900760ca81190ade06e41e382611bc207ec0f0808905fe17942cb80e309bd00266fb8218800700040048003003e06cc003803b151e2984003803105922a62001c0090005002e55a842315c1002600d856f0012002c00f81b301be10bc00e87610f4636b40a9872e8017002400d8051004600ac00480510046000400d800b035626cc4e589cf139a0dbc01e80b9137a1fcc35a89b7058a26d2005c00900a2002c0114009801200c4004801b004e00ae00581ab0a2e26cc4e783bd006d009e0008681138e39a4002400b801600d2007c651010e098478e87be80130bd4000828b003615bc007801f035206cc06f842f020e06b407b87611b5a009c014805513be) (q (ReplayFast.packedGroup 2 0x2164001800d001200e4586802305620092004c00b001200a2005c02107aa046400587d8801304643af875d0356003c00480170ea6009c7118018801f00443af800e80231d7c3ae8036801f09b4006865b0049001600280028013008c00480170e6200440128753004e0b1400786b5002500463988753005a) (ReplayFast.packedGroup 1 0x300021fcc0064001800a00bc0068007000100160da8000800706dc000c0010006009c002800a8007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31528 : (runProg 6 (evenMask 217) (s31528,get4 s31528 0) p31528).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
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
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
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
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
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
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [11] [16, 32] 1 0 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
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
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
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
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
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
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h24 h64 h76 h78 h80 h88 h99 h103 h104 h124 h126
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u94 := (R u126 (R u93 (R u78 Z1536 78) 93) 126)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s31528 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3641,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z979,(R Z4835 u124 124),Z979,Z979⟩,⟨Z1753,Z5813,Z1753,Z1753⟩,Z2648⟩,⟨⟨(R u65 Z125 65),Z3880,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z1143 u88 88) u94 94),(R (R Z4972 u12 12) u76 76),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨(R (R Z1972 u104 104) u110 110),Z7029,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,(R u103 Z2823 103)⟩,⟨⟨(R u103 Z333 103),(R (R Z4103 u12 12) u76 76),(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1327,Z5198,Z1327,Z1327⟩,⟨Z2231,(R Z7705 u104 104),Z2231,Z2231⟩,Z3045⟩,⟨⟨Z557,Z4564,Z557,Z557⟩,⟨Z1441,Z5383,Z1441,Z1441⟩,(R u80 Z2480 80),Z3357⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3722,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u24 Z996 24),(R Z4886 u124 124),(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1822,Z6713,Z1822,Z1822⟩,(R Z2678 u124 124)⟩,⟨⟨Z183,Z3996,Z183,Z183⟩,⟨(R Z1195 u88 88),(R (R Z4992 u12 12) u76 76),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2046,(R Z7352 u64 64),Z2046,Z2046⟩,(R Z2861 u64 64)⟩,⟨⟨Z360,Z4203,Z360,Z360⟩,⟨(R Z1355 u94 94),Z5231,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R Z2265 u12 12),(R Z7744 u104 104),(R Z2265 u12 12),(R Z2265 u12 12)⟩,(R Z3075 u64 64)⟩,⟨⟨(R u80 Z757 80),Z4655,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R (R (R u93 (R Z1499 u77 77) 93) u94 94) u125 125),(R Z5496 u124 124),(R (R (R u93 (R Z1499 u77 77) 93) u94 94) u125 125),(R (R (R u93 (R Z1499 u77 77) 93) u94 94) u125 125)⟩,(R u113 Z2514 113),Z3424⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3762,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1023,(R (R (R Z4934 u12 12) u76 76) u124 124),Z1023,Z1023⟩,⟨Z1838,Z6833,Z1838,Z1838⟩,Z2764⟩,⟨⟨(R Z244 u77 77),(R (R Z4058 u12 12) u76 76),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u24 Z1212 24),(R (R Z5012 u12 12) u76 76),(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2150,(R Z7523 u104 104),Z2150,Z2150⟩,(R u113 Z2934 113)⟩,⟨⟨(R u65 Z440 65),Z4276,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1392,Z5299,Z1392,Z1392⟩,⟨(R u109 Z2318 109),(R Z7798 u104 104),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3243⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4741 u12 12) u76 76),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1581 93),Z5573,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u49 Z2532 49),Z3505⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3825,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1070 93),(R (R Z4953 u12 12) u76 76),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 Z1906 109),(R Z6900 u64 64),(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2789⟩,⟨⟨Z289,(R (R Z4078 u12 12) u76 76),Z289,Z289⟩,⟨(R u29 Z1255 29),(R (R (R Z5039 u12 12) u76 76) u124 124),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R Z2187 u110 110),Z7582,(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3003⟩,⟨⟨Z505,Z4384,Z505,Z505⟩,⟨Z1411,Z5334,Z1411,Z1411⟩,⟨(R u109 Z2411 109),Z7825,(R u109 Z2411 109),(R u109 Z2411 109)⟩,(R Z3315 u124 124)⟩,⟨⟨Z926,Z4793,Z926,Z926⟩,⟨(R (R Z1654 u88 88) u94 94),Z5732,(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,(R u49 Z2586 49),Z3586⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3647,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z983,Z4855,Z983,Z983⟩,⟨Z1761,(R Z5857 u124 124),Z1761,Z1761⟩,Z2652⟩,⟨⟨Z141,Z3885,Z141,Z141⟩,⟨(R (R Z1147 u88 88) u94 94),(R (R (R Z4976 u12 12) u76 76) u124 124),(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨(R u103 Z2023 103),(R Z7127 u64 64),(R u103 Z2023 103),(R u103 Z2023 103)⟩,(R u103 Z2830 103)⟩,⟨⟨Z340,(R (R Z4108 u12 12) u76 76),Z340,Z340⟩,⟨Z1333,Z5207,Z1333,Z1333⟩,⟨Z2238,Z7712,Z2238,Z2238⟩,(R Z3049 u124 124)⟩,⟨⟨(R Z561 u76 76),(R Z4580 u124 124),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R (R Z1463 u76 76) u124 124),(R Z5412 u124 124),(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,(R u49 Z2492 49),Z3375⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3730,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u24 Z1000 24),(R (R Z4921 u12 12) u76 76),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1826,(R Z6740 u104 104),Z1826,Z1826⟩,(R u49 Z2682 49)⟩,⟨⟨Z190,Z4012,Z190,Z190⟩,⟨(R Z1199 u88 88),(R (R Z4997 u12 12) u76 76),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z2053 u39 39),(R Z7397 u64 64),(R Z2053 u39 39),(R Z2053 u39 39)⟩,Z2877⟩,⟨⟨(R u24 Z369 24),Z4216,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1360,Z5247,Z1360,Z1360⟩,⟨Z2270,Z7750,Z2270,Z2270⟩,(R u126 Z3195 126)⟩,⟨⟨(R u80 (R u78 Z805 78) 80),(R Z4663 u124 124),(R u80 (R u78 Z805 78) 80),(R u80 (R u78 Z805 78) 80)⟩,⟨Z1553,Z5505,Z1553,Z1553⟩,(R u113 Z2518 113),Z3462⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3773,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1030,(R (R Z4939 u12 12) u76 76),Z1030,Z1030⟩,⟨Z1864,Z6841,Z1864,Z1864⟩,(R u126 Z2771 126)⟩,⟨⟨(R Z269 u14 14),(R (R Z4063 u12 12) u76 76),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u24 Z1216 24),(R (R Z5017 u12 12) u76 76),(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2157,(R Z7539 u104 104),Z2157,Z2157⟩,Z2962⟩,⟨⟨(R Z455 u77 77),Z4324,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1396,Z5306,Z1396,Z1396⟩,⟨(R u45 Z2330 45),(R (R Z7802 u64 64) u104 104),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R Z3260 u125 125)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4746 u12 12) u76 76),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1591 93),Z5608,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u113 Z2551 113),Z3528⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3849,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u93 Z1083 93),(R (R Z4957 u12 12) u76 76),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1936,(R Z6991 u64 64),Z1936,Z1936⟩,Z2809⟩,⟨⟨Z296,(R (R Z4082 u12 12) u76 76),Z296,Z296⟩,⟨(R u93 Z1286 93),(R (R (R Z5044 u12 12) u76 76) u124 124),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2198,Z7590,Z2198,Z2198⟩,Z3009⟩,⟨⟨Z525,Z4435,Z525,Z525⟩,⟨Z1417,Z5342,Z1417,Z1417⟩,⟨(R u109 (R u103 Z2422 103) 109),Z7846,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3321⟩,⟨⟨Z934,Z4803,Z934,Z934⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5744 u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u49 Z2590 49),Z3613⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3679,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z988,Z4864,Z988,Z988⟩,⟨(R Z1787 u39 39),(R Z6533 u99 99),(R Z1787 u39 39),(R Z1787 u39 39)⟩,Z2661⟩,⟨⟨Z164,(R (R Z3974 u12 12) u76 76),Z164,Z164⟩,⟨(R u24 Z1158 24),(R (R Z4981 u12 12) u76 76),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R (R u103 Z2027 103) u104 104),(R (R Z7151 u64 64) u104 104),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,Z2835⟩,⟨⟨(R u103 Z344 103),(R (R (R Z4112 u12 12) u76 76) u124 124),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1341,Z5216,Z1341,Z1341⟩,⟨Z2242,(R Z7732 u64 64),Z2242,Z2242⟩,Z3056⟩,⟨⟨(R u80 (R u78 Z708 78) 80),Z4596,(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨(R u29 Z1471 29),Z5430,(R u29 Z1471 29),(R u29 Z1471 29)⟩,(R u113 Z2506 113),Z3385⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3737,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1004,(R (R Z4925 u12 12) u76 76),Z1004,Z1004⟩,⟨Z1830,(R Z6805 u64 64),Z1830,Z1830⟩,(R u113 Z2719 113)⟩,⟨⟨Z194,Z4034,Z194,Z194⟩,⟨(R u24 Z1204 24),(R (R Z5002 u12 12) u76 76),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R u109 Z2115 109),Z7495,(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R (R Z2891 u88 88) u104 104)⟩,⟨⟨(R u80 Z381 80),Z4232,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1369,Z5259,Z1369,Z1369⟩,⟨(R (R Z2292 u76 76) u124 124),(R (R Z7770 u99 99) u104 104),(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,(R u126 (R (R (R Z3208 u94 94) u110 110) u125 125) 126)⟩,⟨⟨(R u80 Z813 80),Z4720,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R u29 Z1557 29),Z5527,(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u49 Z2523 49),Z3488⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3799,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1037 u88 88),(R (R Z4943 u12 12) u76 76),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R Z1868 u99 99),(R Z6856 u104 104),(R Z1868 u99 99),(R Z1868 u99 99)⟩,(R u126 Z2775 126)⟩,⟨⟨Z277,(R (R Z4067 u12 12) u76 76),Z277,Z277⟩,⟨(R u24 Z1220 24),(R (R Z5023 u12 12) u76 76),(R u24 Z1220 24),(R u24 Z1220 24)⟩,⟨Z2171,(R Z7543 u104 104),Z2171,Z2171⟩,(R u126 Z2979 126)⟩,⟨⟨(R (R Z482 u12 12) u14 14),Z4343,(R (R Z482 u12 12) u14 14),(R (R Z482 u12 12) u14 14)⟩,⟨Z1403,Z5316,Z1403,Z1403⟩,⟨(R u45 Z2383 45),(R Z7808 u104 104),(R u45 Z2383 45),(R u45 Z2383 45)⟩,(R u126 Z3293 126)⟩,⟨⟨Z903,Z4770,Z903,Z903⟩,⟨(R u93 Z1595 93),Z5658,(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R u113 Z2555 113),Z3555⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3857,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u24 Z1108 24),(R (R Z4962 u12 12) u76 76),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1945,(R Z7002 u99 99),Z1945,Z1945⟩,Z2815⟩,⟨⟨Z314,(R (R Z4087 u12 12) u76 76),Z314,Z314⟩,⟨(R u93 Z1299 93),(R (R Z5050 u12 12) u76 76),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2210,(R Z7607 u104 104),Z2210,Z2210⟩,Z3020⟩,⟨⟨(R Z535 u12 12),Z4520,(R Z535 u12 12),(R Z535 u12 12)⟩,⟨Z1424,(R Z5360 u124 124),Z1424,Z1424⟩,Z2440,Z3333⟩,⟨⟨Z960,Z4814,Z960,Z960⟩,⟨Z1712,Z5760,Z1712,Z1712⟩,(R u113 Z2605 113),Z3618⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3707,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z992,Z4870,Z992,Z992⟩,⟨Z1818,(R Z6565 u64 64),Z1818,Z1818⟩,Z2670⟩,⟨⟨Z173,Z3984,Z173,Z173⟩,⟨Z1190,(R (R Z4987 u12 12) u76 76),Z1190,Z1190⟩,⟨Z2042,(R Z7265 u104 104),Z2042,Z2042⟩,(R u24 Z2847 24)⟩,⟨⟨Z353,Z4195,Z353,Z353⟩,⟨Z1348,Z5225,Z1348,Z1348⟩,⟨Z2248,(R (R Z7740 u64 64) u99 99),Z2248,Z2248⟩,Z3066⟩,⟨⟨(R Z747 u16 16),(R Z4611 u124 124),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1483 29),Z5464,(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u113 Z2510 113),Z3413⟩⟩,⟨⟨⟨Z35,Z3758,Z35,Z35⟩,⟨(R u24 Z1008 24),(R (R Z4930 u12 12) u76 76),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1834,Z6812,Z1834,Z1834⟩,Z2737⟩,⟨⟨(R u65 Z226 65),(R (R Z4054 u12 12) u76 76),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u24 Z1208 24),(R (R Z5007 u12 12) u76 76),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨(R u109 Z2128 109),Z7516,(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u113 Z2921 113)⟩,⟨⟨Z406,Z4252,Z406,Z406⟩,⟨Z1383,Z5281,Z1383,Z1383⟩,⟨(R u45 Z2298 45),(R Z7776 u99 99),(R u45 Z2298 45),(R u45 Z2298 45)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u80 (R Z828 u76 76) 80),(R (R Z4737 u12 12) u76 76),(R u80 (R Z828 u76 76) 80),(R u80 (R Z828 u76 76) 80)⟩,⟨(R u29 Z1567 29),Z5541,(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u49 Z2527 49),Z3498⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3818,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1041 u88 88),(R (R Z4948 u12 12) u76 76),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u45 Z1879 45),Z6863,(R u45 Z1879 45),(R u45 Z1879 45)⟩,Z2779⟩,⟨⟨Z285,(R (R Z4073 u12 12) u76 76),Z285,Z285⟩,⟨(R u24 Z1224 24),(R (R Z5028 u12 12) u76 76),(R u24 Z1224 24),(R u24 Z1224 24)⟩,⟨Z2182,(R Z7551 u64 64),Z2182,Z2182⟩,(R u126 Z2991 126)⟩,⟨⟨Z495,(R Z4358 u124 124),Z495,Z495⟩,⟨Z1407,Z5326,Z1407,Z1407⟩,⟨(R u45 Z2395 45),Z7818,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3300⟩,⟨⟨Z921,Z4784,Z921,Z921⟩,⟨(R (R Z1629 u16 16) u64 64),Z5701,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,Z2575,Z3574⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3864,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1128,(R (R Z4967 u12 12) u76 76),Z1128,Z1128⟩,⟨Z1956,(R Z7012 u104 104),Z1956,Z1956⟩,(R u103 Z2819 103)⟩,⟨⟨(R Z325 u39 39),(R (R Z4098 u12 12) u76 76),(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1311,Z5193,Z1311,Z1311⟩,⟨Z2219,Z7625,Z2219,Z2219⟩,Z3041⟩,⟨⟨Z551,Z4552,Z551,Z551⟩,⟨(R Z1434 u12 12),Z5372,(R Z1434 u12 12),(R Z1434 u12 12)⟩,(R (R Z2459 u16 16) u64 64),Z3351⟩,⟨⟨Z969,Z4822,Z969,Z969⟩,⟨Z1736,Z5802,Z1736,Z1736⟩,(R Z2626 u99 99),Z3633⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3642,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z980,Z4839,Z980,Z980⟩,⟨Z1754,Z5849,Z1754,Z1754⟩,Z2649⟩,⟨⟨(R u65 Z126 65),Z3881,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1144 u88 88),(R (R Z4973 u12 12) u76 76),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R (R Z1974 u104 104) u110 110),(R Z7087 u104 104),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,(R u103 Z2827 103)⟩,⟨⟨Z334,(R (R Z4104 u12 12) u76 76),Z334,Z334⟩,⟨Z1328,Z5199,Z1328,Z1328⟩,⟨Z2234,(R Z7706 u104 104),Z2234,Z2234⟩,(R Z3046 u124 124)⟩,⟨⟨Z558,Z4568,Z558,Z558⟩,⟨Z1444,Z5386,Z1444,Z1444⟩,(R (R Z2482 u104 104) u110 110),Z3359⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3724,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z997,Z4888,Z997,Z997⟩,⟨Z1823,(R Z6723 u104 104),Z1823,Z1823⟩,(R Z2679 u124 124)⟩,⟨⟨Z186,Z3999,Z186,Z186⟩,⟨(R Z1196 u88 88),(R (R Z4993 u12 12) u76 76),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2047,(R Z7370 u104 104),Z2047,Z2047⟩,Z2867⟩,⟨⟨(R u24 Z363 24),Z4206,(R u24 Z363 24),(R u24 Z363 24)⟩,⟨(R Z1356 u94 94),Z5234,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R Z2266 u12 12),(R (R Z7747 u64 64) u104 104),(R Z2266 u12 12),(R Z2266 u12 12)⟩,(R Z3077 u64 64)⟩,⟨⟨(R u80 Z758 80),Z4659,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 Z1501 29),Z5498,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u113 Z2515 113),Z3427⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3763,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1024,(R (R Z4936 u12 12) u76 76),Z1024,Z1024⟩,⟨Z1858,(R Z6838 u64 64),Z1858,Z1858⟩,(R u126 Z2768 126)⟩,⟨⟨Z247,(R (R Z4059 u12 12) u76 76),Z247,Z247⟩,⟨(R u24 Z1213 24),(R (R Z5014 u12 12) u76 76),(R u24 Z1213 24),(R u24 Z1213 24)⟩,⟨Z2151,Z7524,Z2151,Z2151⟩,(R u113 Z2939 113)⟩,⟨⟨(R u65 Z441 65),Z4310,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1393,(R Z5300 u124 124),Z1393,Z1393⟩,⟨(R u109 Z2319 109),(R Z7799 u104 104),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3246⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4742 u12 12) u76 76),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1582 93),Z5577,(R u93 Z1582 93),(R u93 Z1582 93)⟩,Z2548,Z3506⟩⟩,⟨⟨⟨Z87,Z3829,Z87,Z87⟩,⟨(R u93 Z1076 93),(R (R Z4954 u12 12) u76 76),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 (R u103 Z1911 103) 109),(R Z6951 u104 104),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,Z2792⟩,⟨⟨(R u78 Z290 78),(R (R Z4079 u12 12) u76 76),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u29 Z1260 29),(R (R Z5041 u12 12) u76 76),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R Z2188 u110 110),Z7586,(R Z2188 u110 110),(R Z2188 u110 110)⟩,Z3004⟩,⟨⟨(R Z509 u76 76),Z4388,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1412,Z5335,Z1412,Z1412⟩,⟨(R u109 (R u103 Z2419 103) 109),(R Z7832 u64 64),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3317⟩,⟨⟨Z927,Z4799,Z927,Z927⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5735 u124 124),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u49 Z2587 49),Z3591⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3649,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z984,(R Z4856 u124 124),Z984,Z984⟩,⟨Z1762,Z5859,Z1762,Z1762⟩,Z2653⟩,⟨⟨Z147,Z3886,Z147,Z147⟩,⟨Z1148,(R (R Z4978 u12 12) u76 76),Z1148,Z1148⟩,⟨(R (R u103 (R Z2024 u99 99) 103) u104 104),(R Z7138 u99 99),(R (R u103 (R Z2024 u99 99) 103) u104 104),(R (R u103 (R Z2024 u99 99) 103) u104 104)⟩,Z2831⟩,⟨⟨(R u103 Z341 103),(R (R (R Z4109 u12 12) u76 76) u124 124),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1335,Z5208,Z1335,Z1335⟩,⟨(R Z2239 u99 99),(R Z7717 u64 64),(R Z2239 u99 99),(R Z2239 u99 99)⟩,(R Z3050 u124 124)⟩,⟨⟨(R Z562 u76 76),Z4588,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R (R Z1464 u76 76) u124 124),Z5414,(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,(R u49 Z2493 49),Z3378⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3732,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u24 Z1001 24),(R (R Z4922 u12 12) u76 76),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1827,(R Z6747 u64 64),Z1827,Z1827⟩,(R u113 Z2708 113)⟩,⟨⟨(R Z191 u76 76),Z4015,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1200,(R (R Z4998 u12 12) u76 76),Z1200,Z1200⟩,⟨(R Z2055 u39 39),Z7490,(R Z2055 u39 39),(R Z2055 u39 39)⟩,(R Z2887 u104 104)⟩,⟨⟨(R u24 Z372 24),Z4219,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1363,Z5252,Z1363,Z1363⟩,⟨Z2273,(R Z7753 u64 64),Z2273,Z2273⟩,(R u126 (R (R Z3205 u110 110) u125 125) 126)⟩,⟨⟨(R u80 (R u78 Z806 78) 80),Z4692,(R u80 (R u78 Z806 78) 80),(R u80 (R u78 Z806 78) 80)⟩,⟨(R u29 Z1554 29),Z5515,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2519 113),Z3463⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3780,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1031,(R (R Z4940 u12 12) u76 76),Z1031,Z1031⟩,⟨(R (R Z1865 u99 99) u104 104),Z6842,(R (R Z1865 u99 99) u104 104),(R (R Z1865 u99 99) u104 104)⟩,Z2772⟩,⟨⟨Z270,(R (R Z4064 u12 12) u76 76),Z270,Z270⟩,⟨(R u24 Z1217 24),(R (R (R Z5018 u12 12) u76 76) u124 124),(R u24 Z1217 24),(R u24 Z1217 24)⟩,⟨Z2158,(R Z7540 u104 104),Z2158,Z2158⟩,(R Z2968 u62 62)⟩,⟨⟨Z459,Z4326,Z459,Z459⟩,⟨Z1400,(R Z5307 u124 124),Z1400,Z1400⟩,⟨(R u45 Z2331 45),(R Z7803 u104 104),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R Z3261 u125 125)⟩,⟨⟨Z883,(R (R Z4747 u12 12) u76 76),Z883,Z883⟩,⟨(R u93 Z1592 93),(R Z5622 u124 124),(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u113 Z2552 113),Z3545⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3852,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1091,(R (R Z4959 u12 12) u76 76),Z1091,Z1091⟩,⟨Z1937,(R Z6993 u104 104),Z1937,Z1937⟩,(R Z2810 u39 39)⟩,⟨⟨Z300,(R (R Z4083 u12 12) u76 76),Z300,Z300⟩,⟨(R u93 Z1287 93),(R (R Z5046 u12 12) u76 76),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2199,(R (R Z7597 u99 99) u104 104),Z2199,Z2199⟩,Z3011⟩,⟨⟨Z531,Z4455,Z531,Z531⟩,⟨Z1418,(R Z5349 u124 124),Z1418,Z1418⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z7848 u64 64),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3325⟩,⟨⟨Z936,Z4804,Z936,Z936⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5746,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u49 Z2591 49),Z3614⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3689,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z989,(R Z4865 u124 124),Z989,Z989⟩,⟨(R Z1788 u39 39),(R Z6537 u104 104),(R Z1788 u39 39),(R Z1788 u39 39)⟩,Z2664⟩,⟨⟨(R Z165 u12 12),(R (R Z3975 u12 12) u76 76),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1167,(R (R Z4982 u12 12) u76 76),Z1167,Z1167⟩,⟨(R (R u103 (R Z2028 u99 99) 103) u104 104),(R Z7157 u64 64),(R (R u103 (R Z2028 u99 99) 103) u104 104),(R (R u103 (R Z2028 u99 99) 103) u104 104)⟩,Z2840⟩,⟨⟨(R u103 Z345 103),(R (R Z4118 u12 12) u76 76),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1342,Z5217,Z1342,Z1342⟩,⟨Z2243,(R (R Z7733 u99 99) u104 104),Z2243,Z2243⟩,Z3060⟩,⟨⟨(R (R (R u78 (R Z722 u77 77) 78) u94 94) u110 110),Z4603,(R (R (R u78 (R Z722 u77 77) 78) u94 94) u110 110),(R (R (R u78 (R Z722 u77 77) 78) u94 94) u110 110)⟩,⟨(R u29 Z1472 29),Z5434,(R u29 Z1472 29),(R u29 Z1472 29)⟩,(R u113 Z2507 113),Z3390⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3739,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1005,(R (R Z4926 u12 12) u76 76),Z1005,Z1005⟩,⟨Z1831,Z6807,Z1831,Z1831⟩,(R u113 Z2720 113)⟩,⟨⟨(R u1 Z195 1),Z4036,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u24 Z1205 24),(R (R Z5003 u12 12) u76 76),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R u109 Z2116 109),(R Z7500 u64 64),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R (R Z2892 u88 88) u104 104)⟩,⟨⟨(R u80 Z384 80),Z4239,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1370,(R Z5265 u124 124),Z1370,Z1370⟩,⟨(R (R Z2293 u76 76) u124 124),(R (R Z7771 u99 99) u104 104),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,(R u126 (R (R (R Z3209 u94 94) u110 110) u125 125) 126)⟩,⟨⟨(R u80 (R u78 Z817 78) 80),(R (R Z4734 u12 12) u76 76),(R u80 (R u78 Z817 78) 80),(R u80 (R u78 Z817 78) 80)⟩,⟨(R u29 Z1564 29),Z5531,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u49 Z2524 49),Z3489⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3800,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1038 u88 88),(R (R Z4945 u12 12) u76 76),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R (R Z1869 u99 99) u104 104),(R Z6857 u104 104),(R (R Z1869 u99 99) u104 104),(R (R Z1869 u99 99) u104 104)⟩,Z2776⟩,⟨⟨(R u78 Z281 78),(R (R Z4068 u12 12) u76 76),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R u24 Z1221 24),(R (R Z5024 u12 12) u76 76),(R u24 Z1221 24),(R u24 Z1221 24)⟩,⟨Z2176,(R Z7544 u104 104),Z2176,Z2176⟩,Z2982⟩,⟨⟨(R Z483 u12 12),Z4352,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1404,Z5318,Z1404,Z1404⟩,⟨(R u45 Z2385 45),(R Z7810 u104 104),(R u45 Z2385 45),(R u45 Z2385 45)⟩,(R u126 Z3294 126)⟩,⟨⟨Z906,Z4774,Z906,Z906⟩,⟨Z1604,(R Z5677 u124 124),Z1604,Z1604⟩,(R u113 Z2556 113),Z3564⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3860,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u24 Z1111 24),(R (R (R Z4963 u12 12) u76 76) u124 124),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1947,(R Z7009 u104 104),Z1947,Z1947⟩,(R u103 Z2816 103)⟩,⟨⟨Z321,(R (R Z4088 u12 12) u76 76),Z321,Z321⟩,⟨Z1304,(R (R (R Z5051 u12 12) u76 76) u124 124),Z1304,Z1304⟩,⟨Z2211,(R (R Z7611 u64 64) u104 104),Z2211,Z2211⟩,Z3023⟩,⟨⟨(R Z536 u12 12),Z4534,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1426,Z5367,Z1426,Z1426⟩,(R Z2456 u64 64),Z3335⟩,⟨⟨Z962,Z4815,Z962,Z962⟩,⟨Z1723,Z5775,Z1723,Z1723⟩,(R u113 Z2612 113),Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3708,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z993,Z4872,Z993,Z993⟩,⟨Z1819,(R Z6567 u64 64),Z1819,Z1819⟩,Z2673⟩,⟨⟨Z174,Z3986,Z174,Z174⟩,⟨Z1191,(R (R (R Z4988 u12 12) u76 76) u124 124),Z1191,Z1191⟩,⟨Z2043,(R (R Z7271 u64 64) u104 104),Z2043,Z2043⟩,(R u24 Z2850 24)⟩,⟨⟨Z354,Z4196,Z354,Z354⟩,⟨Z1349,Z5228,Z1349,Z1349⟩,⟨Z2253,(R Z7741 u104 104),Z2253,Z2253⟩,Z3067⟩,⟨⟨(R Z748 u16 16),(R Z4612 u124 124),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u93 Z1489 93),Z5474,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u113 Z2511 113),Z3417⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3759,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1013,(R (R Z4931 u12 12) u76 76),Z1013,Z1013⟩,⟨Z1835,(R Z6817 u64 64),Z1835,Z1835⟩,Z2750⟩,⟨⟨(R u65 Z227 65),(R (R Z4055 u12 12) u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 Z1209 24),(R (R Z5008 u12 12) u76 76),(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨Z2133,Z7520,Z2133,Z2133⟩,(R u113 Z2927 113)⟩,⟨⟨(R u1 Z408 1),Z4254,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1388,(R Z5282 u124 124),Z1388,Z1388⟩,⟨(R u45 Z2299 45),(R (R Z7781 u64 64) u99 99),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R Z3235 u64 64)⟩,⟨⟨Z830,(R (R Z4738 u12 12) u76 76),Z830,Z830⟩,⟨(R u29 Z1568 29),Z5542,(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u49 Z2528 49),Z3500⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3821,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1042,(R (R (R Z4949 u12 12) u76 76) u124 124),Z1042,Z1042⟩,⟨(R u45 Z1880 45),(R Z6868 u64 64),(R u45 Z1880 45),(R u45 Z1880 45)⟩,(R u126 Z2780 126)⟩,⟨⟨Z286,(R (R Z4074 u12 12) u76 76),Z286,Z286⟩,⟨(R u24 Z1225 24),(R (R Z5036 u12 12) u76 76),(R u24 Z1225 24),(R u24 Z1225 24)⟩,⟨(R Z2183 u110 110),Z7559,(R Z2183 u110 110),(R Z2183 u110 110)⟩,(R Z2996 u124 124)⟩,⟨⟨(R u78 Z502 78),(R Z4360 u124 124),(R u78 Z502 78),(R u78 Z502 78)⟩,⟨Z1408,Z5328,Z1408,Z1408⟩,⟨(R u45 Z2398 45),Z7819,(R u45 Z2398 45),(R u45 Z2398 45)⟩,(R u126 Z3304 126)⟩,⟨⟨Z922,Z4788,Z922,Z922⟩,⟨(R u80 Z1638 80),Z5718,(R u80 Z1638 80),(R u80 Z1638 80)⟩,(R u49 Z2576 49),Z3575⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3866,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1131,(R (R Z4968 u12 12) u76 76),Z1131,Z1131⟩,⟨Z1957,(R (R Z7015 u64 64) u104 104),Z1957,Z1957⟩,Z2820⟩,⟨⟨Z329,(R (R Z4099 u12 12) u76 76),Z329,Z329⟩,⟨Z1321,Z5194,Z1321,Z1321⟩,⟨Z2221,Z7690,Z2221,Z2221⟩,Z3042⟩,⟨⟨Z554,Z4556,Z554,Z554⟩,⟨(R Z1437 u12 12),Z5373,(R Z1437 u12 12),(R Z1437 u12 12)⟩,(R (R Z2460 u16 16) u64 64),Z3352⟩,⟨⟨Z970,Z4825,Z970,Z970⟩,⟨Z1737,Z5803,Z1737,Z1737⟩,Z2628,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3644,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z981,(R Z4846 u124 124),Z981,Z981⟩,⟨Z1756,Z5853,Z1756,Z1756⟩,Z2650⟩,⟨⟨(R u65 Z128 65),Z3882,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1145 u88 88) u94 94),(R (R Z4974 u12 12) u76 76),(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨(R (R Z1976 u104 104) u110 110),(R Z7106 u64 64),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,Z2828⟩,⟨⟨(R u103 Z335 103),(R (R Z4106 u12 12) u76 76),(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1330,Z5204,Z1330,Z1330⟩,⟨(R Z2236 u99 99),(R Z7707 u104 104),(R Z2236 u99 99),(R Z2236 u99 99)⟩,(R Z3047 u124 124)⟩,⟨⟨(R Z559 u76 76),Z4576,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1450,Z5404,Z1450,Z1450⟩,(R u49 Z2490 49),Z3372⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3725,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z998,(R Z4898 u124 124),Z998,Z998⟩,⟨Z1824,Z6724,Z1824,Z1824⟩,(R Z2680 u124 124)⟩,⟨⟨(R Z188 u76 76),Z4004,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R Z1197 u88 88),(R (R Z4995 u12 12) u76 76),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2048,(R Z7382 u64 64),Z2048,Z2048⟩,Z2868⟩,⟨⟨(R u24 Z365 24),Z4207,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R Z1358 u94 94),Z5238,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R Z2267 u12 12),Z7748,(R Z2267 u12 12),(R Z2267 u12 12)⟩,(R Z3078 u64 64)⟩,⟨⟨(R u80 Z759 80),Z4660,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u29 Z1502 29),Z5499,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u113 Z2516 113),Z3430⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3764,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1025,(R (R Z4937 u12 12) u76 76),Z1025,Z1025⟩,⟨Z1859,(R Z6839 u99 99),Z1859,Z1859⟩,(R u126 Z2769 126)⟩,⟨⟨Z263,(R (R Z4060 u12 12) u76 76),Z263,Z263⟩,⟨(R u24 Z1214 24),(R (R Z5015 u12 12) u76 76),(R u24 Z1214 24),(R u24 Z1214 24)⟩,⟨Z2152,(R (R Z7531 u99 99) u104 104),Z2152,Z2152⟩,(R Z2942 u125 125)⟩,⟨⟨(R u65 Z446 65),Z4316,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1394,Z5302,Z1394,Z1394⟩,⟨(R u109 Z2322 109),(R Z7800 u104 104),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R Z3258 u125 125)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4744 u12 12) u76 76),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1583 93),Z5580,(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u113 Z2549 113),Z3512⟩⟩,⟨⟨⟨Z88,Z3830,Z88,Z88⟩,⟨(R u93 Z1077 93),(R (R Z4955 u12 12) u76 76),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z6963 u104 104),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,Z2796⟩,⟨⟨(R u78 Z291 78),(R (R Z4080 u12 12) u76 76),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1278,(R (R Z5042 u12 12) u76 76),Z1278,Z1278⟩,⟨Z2189,(R Z7587 u64 64),Z2189,Z2189⟩,Z3005⟩,⟨⟨Z512,Z4406,Z512,Z512⟩,⟨Z1413,Z5336,Z1413,Z1413⟩,⟨(R u109 Z2420 109),Z7835,(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3319⟩,⟨⟨Z932,Z4801,Z932,Z932⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5740 u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u49 Z2588 49),Z3595⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3651,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z985,Z4859,Z985,Z985⟩,⟨Z1763,Z5865,Z1763,Z1763⟩,Z2654⟩,⟨⟨(R Z162 u12 12),(R (R Z3899 u12 12) u76 76),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u24 Z1154 24),(R (R Z4979 u12 12) u76 76),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R (R u103 (R Z2025 u99 99) 103) u104 104),(R Z7145 u104 104),(R (R u103 (R Z2025 u99 99) 103) u104 104),(R (R u103 (R Z2025 u99 99) 103) u104 104)⟩,(R u103 Z2832 103)⟩,⟨⟨(R u103 Z342 103),(R (R (R Z4110 u12 12) u76 76) u124 124),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1336,Z5211,Z1336,Z1336⟩,⟨(R Z2240 u99 99),Z7725,(R Z2240 u99 99),(R Z2240 u99 99)⟩,Z3054⟩,⟨⟨(R Z563 u76 76),Z4594,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R (R Z1465 u76 76) u124 124),Z5420,(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,(R u49 Z2495 49),Z3382⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3733,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u24 Z1002 24),(R (R Z4923 u12 12) u76 76),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1828,(R Z6798 u104 104),Z1828,Z1828⟩,(R u113 Z2713 113)⟩,⟨⟨(R Z192 u76 76),Z4016,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨(R u24 Z1202 24),(R (R (R Z4999 u12 12) u76 76) u124 124),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u45 Z2084 45),(R Z7493 u104 104),(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R (R Z2889 u88 88) u104 104)⟩,⟨⟨(R Z375 u16 16),Z4220,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1367,Z5254,Z1367,Z1367⟩,⟨Z2279,Z7761,Z2279,Z2279⟩,(R u126 (R (R Z3206 u94 94) u125 125) 126)⟩,⟨⟨(R u80 (R u78 Z807 78) 80),Z4696,(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨(R u29 Z1555 29),Z5517,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2521 113),Z3465⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3793,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1035,(R (R Z4941 u12 12) u76 76),Z1035,Z1035⟩,⟨(R (R Z1866 u99 99) u104 104),(R (R Z6848 u99 99) u104 104),(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,Z2773⟩,⟨⟨(R u78 Z275 78),(R (R Z4065 u12 12) u76 76),(R u78 Z275 78),(R u78 Z275 78)⟩,⟨(R u24 Z1218 24),(R (R Z5020 u12 12) u76 76),(R u24 Z1218 24),(R u24 Z1218 24)⟩,⟨Z2159,(R Z7541 u104 104),Z2159,Z2159⟩,Z2970⟩,⟨⟨(R (R Z480 u12 12) u14 14),Z4332,(R (R Z480 u12 12) u14 14),(R (R Z480 u12 12) u14 14)⟩,⟨Z1401,Z5309,Z1401,Z1401⟩,⟨(R u45 Z2334 45),(R Z7804 u104 104),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R Z3263 u125 125)⟩,⟨⟨Z900,(R (R (R Z4748 u12 12) u76 76) u124 124),Z900,Z900⟩,⟨(R u93 Z1593 93),(R Z5635 u124 124),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u113 Z2553 113),Z3547⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3854,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1095,(R (R Z4960 u12 12) u76 76),Z1095,Z1095⟩,⟨Z1940,Z6994,Z1940,Z1940⟩,(R Z2811 u39 39)⟩,⟨⟨Z302,(R (R Z4084 u12 12) u76 76),Z302,Z302⟩,⟨(R u93 Z1292 93),(R (R Z5047 u12 12) u76 76),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2205,(R Z7598 u99 99),Z2205,Z2205⟩,Z3012⟩,⟨⟨(R Z533 u12 12),Z4476,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1420,Z5353,Z1420,Z1420⟩,(R u109 Z2424 109),Z3327⟩,⟨⟨Z941,Z4809,Z941,Z941⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5757,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2602 113),Z3615⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3690,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u24 Z990 24),Z4867,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1789,Z6541,Z1789,Z1789⟩,Z2666⟩,⟨⟨(R Z166 u12 12),(R (R Z3976 u12 12) u76 76),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1186,(R (R Z4985 u12 12) u76 76),Z1186,Z1186⟩,⟨(R u103 (R Z2029 u99 99) 103),Z7165,(R u103 (R Z2029 u99 99) 103),(R u103 (R Z2029 u99 99) 103)⟩,Z2841⟩,⟨⟨(R u103 Z346 103),(R (R Z4119 u12 12) u76 76),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1343,Z5221,Z1343,Z1343⟩,⟨Z2245,(R Z7734 u99 99),Z2245,Z2245⟩,Z3061⟩,⟨⟨Z724,Z4607,Z724,Z724⟩,⟨(R u29 Z1475 29),Z5448,(R u29 Z1475 29),(R u29 Z1475 29)⟩,(R u113 Z2508 113),Z3395⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3741,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u24 Z1006 24),(R (R Z4927 u12 12) u76 76),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1832,(R Z6810 u104 104),Z1832,Z1832⟩,(R Z2731 u125 125)⟩,⟨⟨(R u1 Z206 1),(R Z4040 u124 124),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u24 Z1206 24),(R (R Z5005 u12 12) u76 76),(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u109 Z2121 109),(R Z7514 u104 104),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z2893⟩,⟨⟨(R u80 Z390 80),Z4240,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1380,Z5278,Z1380,Z1380⟩,⟨(R (R Z2294 u76 76) u124 124),(R (R Z7772 u99 99) u104 104),(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,Z3211⟩,⟨⟨(R u80 (R u78 Z818 78) 80),(R (R Z4735 u12 12) u76 76),(R u80 (R u78 Z818 78) 80),(R u80 (R u78 Z818 78) 80)⟩,⟨(R u29 Z1565 29),Z5536,(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u49 Z2525 49),Z3495⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3811,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1039,(R (R Z4946 u12 12) u76 76),Z1039,Z1039⟩,⟨(R Z1870 u104 104),(R Z6858 u104 104),(R Z1870 u104 104),(R Z1870 u104 104)⟩,(R u126 Z2777 126)⟩,⟨⟨(R u78 Z282 78),(R (R Z4070 u12 12) u76 76),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R u24 Z1222 24),(R (R Z5025 u12 12) u76 76),(R u24 Z1222 24),(R u24 Z1222 24)⟩,⟨Z2177,(R (R Z7545 u64 64) u104 104),Z2177,Z2177⟩,(R u126 Z2989 126)⟩,⟨⟨(R u78 Z491 78),Z4354,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨Z1405,Z5321,Z1405,Z1405⟩,⟨(R u45 Z2386 45),(R (R Z7814 u64 64) u104 104),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3298⟩,⟨⟨Z907,Z4780,Z907,Z907⟩,⟨Z1606,Z5694,Z1606,Z1606⟩,(R u113 Z2557 113),Z3568⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3861,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1120,(R (R Z4965 u12 12) u76 76),Z1120,Z1120⟩,⟨Z1948,(R Z7010 u104 104),Z1948,Z1948⟩,Z2817⟩,⟨⟨(R Z323 u39 39),(R (R Z4094 u12 12) u76 76),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1307,(R (R Z5053 u12 12) u76 76),Z1307,Z1307⟩,⟨Z2212,Z7612,Z2212,Z2212⟩,Z3037⟩,⟨⟨(R Z537 u12 12),Z4536,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨Z1428,Z5368,Z1428,Z1428⟩,(R Z2457 u16 16),Z3339⟩,⟨⟨Z967,Z4816,Z967,Z967⟩,⟨Z1731,Z5798,Z1731,Z1731⟩,(R u113 Z2614 113),Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3716,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u24 Z994 24),(R Z4873 u124 124),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1820,Z6681,Z1820,Z1820⟩,(R Z2675 u124 124)⟩,⟨⟨Z177,Z3990,Z177,Z177⟩,⟨Z1192,(R (R Z4990 u12 12) u76 76),Z1192,Z1192⟩,⟨Z2044,Z7285,Z2044,Z2044⟩,(R u24 Z2853 24)⟩,⟨⟨(R u24 Z356 24),Z4199,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1353,Z5229,Z1353,Z1353⟩,⟨Z2254,(R Z7742 u104 104),Z2254,Z2254⟩,Z3068⟩,⟨⟨(R u80 Z755 80),Z4620,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u93 Z1490 93),Z5488,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u113 Z2512 113),Z3420⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3760,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1018,(R (R Z4932 u12 12) u76 76),Z1018,Z1018⟩,⟨Z1836,(R Z6831 u104 104),Z1836,Z1836⟩,Z2757⟩,⟨⟨(R u65 Z232 65),(R (R Z4056 u12 12) u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 Z1210 24),(R (R (R Z5009 u12 12) u76 76) u124 124),(R u24 Z1210 24),(R u24 Z1210 24)⟩,⟨Z2136,(R Z7521 u64 64),Z2136,Z2136⟩,(R u113 Z2928 113)⟩,⟨⟨(R u1 Z420 1),Z4256,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1390,Z5297,Z1390,Z1390⟩,⟨(R u45 Z2307 45),(R Z7789 u99 99),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3237⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4739 u12 12) u76 76),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1569 29),Z5555,(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u49 Z2530 49),Z3501⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3823,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u29 Z1044 29),(R (R Z4951 u12 12) u76 76),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6876,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,Z2783⟩,⟨⟨(R u78 Z287 78),(R (R Z4075 u12 12) u76 76),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u24 Z1226 24),(R (R Z5037 u12 12) u76 76),(R u24 Z1226 24),(R u24 Z1226 24)⟩,⟨(R Z2184 u110 110),(R Z7580 u104 104),(R Z2184 u110 110),(R Z2184 u110 110)⟩,Z2999⟩,⟨⟨(R u78 Z503 78),Z4368,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1409,Z5329,Z1409,Z1409⟩,⟨(R u109 Z2409 109),(R Z7822 u64 64),(R u109 Z2409 109),(R u109 Z2409 109)⟩,(R u126 Z3305 126)⟩,⟨⟨Z923,Z4789,Z923,Z923⟩,⟨(R u80 Z1642 80),Z5720,(R u80 Z1642 80),(R u80 Z1642 80)⟩,(R u49 Z2578 49),Z3578⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3868,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1140,(R (R Z4969 u12 12) u76 76),Z1140,Z1140⟩,⟨Z1969,Z7017,Z1969,Z1969⟩,(R u103 Z2821 103)⟩,⟨⟨(R u103 Z330 103),(R (R Z4100 u12 12) u76 76),(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1322,Z5196,Z1322,Z1322⟩,⟨Z2222,(R (R Z7697 u99 99) u104 104),Z2222,Z2222⟩,Z3043⟩,⟨⟨Z555,Z4562,Z555,Z555⟩,⟨(R Z1438 u12 12),(R Z5379 u124 124),(R Z1438 u12 12),(R Z1438 u12 12)⟩,(R (R Z2461 u16 16) u64 64),Z3353⟩,⟨⟨Z971,Z4826,Z971,Z971⟩,⟨Z1749,Z5806,Z1749,Z1749⟩,Z2645,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3645,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z982,Z4850,Z982,Z982⟩,⟨Z1759,Z5856,Z1759,Z1759⟩,Z2651⟩,⟨⟨(R Z139 u99 99),Z3883,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨(R Z1146 u94 94),(R (R Z4975 u12 12) u76 76),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u103 Z2019 103),(R Z7120 u104 104),(R u103 Z2019 103),(R u103 Z2019 103)⟩,(R u103 Z2829 103)⟩,⟨⟨(R u103 Z336 103),(R (R Z4107 u12 12) u76 76),(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1331,(R Z5205 u124 124),Z1331,Z1331⟩,⟨(R Z2237 u99 99),(R (R Z7711 u64 64) u104 104),(R Z2237 u99 99),(R Z2237 u99 99)⟩,(R Z3048 u124 124)⟩,⟨⟨(R Z560 u76 76),(R Z4578 u124 124),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R (R Z1462 u76 76) u124 124),Z5408,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,(R u49 Z2491 49),Z3373⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3726,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z999,(R Z4902 u124 124),Z999,Z999⟩,⟨Z1825,(R Z6730 u64 64),Z1825,Z1825⟩,Z2681⟩,⟨⟨(R Z189 u76 76),Z4006,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R Z1198 u88 88),(R (R Z4996 u12 12) u76 76),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2050,Z7390,Z2050,Z2050⟩,Z2871⟩,⟨⟨Z366,Z4212,Z366,Z366⟩,⟨(R Z1359 u94 94),(R Z5244 u124 124),(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨Z2269,Z7749,Z2269,Z2269⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R Z776 u77 77),(R Z4662 u124 124),(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R u29 Z1505 29),Z5502,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2517 113),Z3460⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3767,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1029,(R (R Z4938 u12 12) u76 76),Z1029,Z1029⟩,⟨Z1860,(R Z6840 u104 104),Z1860,Z1860⟩,Z2770⟩,⟨⟨(R Z268 u14 14),(R (R Z4062 u12 12) u76 76),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u24 Z1215 24),(R (R Z5016 u12 12) u76 76),(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨Z2156,(R Z7532 u99 99),Z2156,Z2156⟩,Z2946⟩,⟨⟨(R u65 Z447 65),Z4318,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1395,Z5303,Z1395,Z1395⟩,⟨(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u125 125),(R Z7801 u104 104),(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u125 125),(R (R (R u109 (R Z2328 u77 77) 109) u110 110) u125 125)⟩,(R Z3259 u125 125)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4745 u12 12) u76 76),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1590 93),(R Z5581 u124 124),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u113 Z2550 113),Z3519⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3843,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1082 93),(R (R Z4956 u12 12) u76 76),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1924,(R Z6984 u104 104),Z1924,Z1924⟩,Z2802⟩,⟨⟨(R u78 Z293 78),(R (R Z4081 u12 12) u76 76),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u93 Z1281 93),(R (R Z5043 u12 12) u76 76),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2197,(R Z7589 u104 104),Z2197,Z2197⟩,Z3006⟩,⟨⟨Z524,(R Z4410 u124 124),Z524,Z524⟩,⟨Z1414,Z5339,Z1414,Z1414⟩,⟨(R u109 Z2421 109),Z7844,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3320⟩,⟨⟨Z933,Z4802,Z933,Z933⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5743,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u49 Z2589 49),Z3596⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3672,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z986,Z4861,Z986,Z986⟩,⟨(R Z1786 u39 39),(R Z6371 u104 104),(R Z1786 u39 39),(R Z1786 u39 39)⟩,Z2660⟩,⟨⟨(R Z163 u12 12),(R (R Z3973 u12 12) u76 76),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u24 Z1155 24),(R (R Z4980 u12 12) u76 76),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R (R u103 (R Z2026 u99 99) 103) u104 104),(R Z7146 u104 104),(R (R u103 (R Z2026 u99 99) 103) u104 104),(R (R u103 (R Z2026 u99 99) 103) u104 104)⟩,(R u103 Z2833 103)⟩,⟨⟨Z343,(R (R (R Z4111 u12 12) u76 76) u124 124),Z343,Z343⟩,⟨Z1337,Z5213,Z1337,Z1337⟩,⟨(R Z2241 u99 99),(R Z7729 u64 64),(R Z2241 u99 99),(R Z2241 u99 99)⟩,Z3055⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4595,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1469 29),Z5425,(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R u49 Z2505 49),Z3384⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3735,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1003,(R (R Z4924 u12 12) u76 76),Z1003,Z1003⟩,⟨Z1829,Z6799,Z1829,Z1829⟩,(R u113 Z2714 113)⟩,⟨⟨(R Z193 u76 76),Z4023,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨(R u24 Z1203 24),(R (R Z5001 u12 12) u76 76),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u109 Z2110 109),Z7494,(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R (R Z2890 u88 88) u104 104)⟩,⟨⟨Z380,Z4227,Z380,Z380⟩,⟨Z1368,(R Z5255 u124 124),Z1368,Z1368⟩,⟨(R (R Z2291 u76 76) u124 124),(R (R Z7769 u99 99) u104 104),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,(R u126 (R (R (R Z3207 u94 94) u110 110) u125 125) 126)⟩,⟨⟨(R u80 Z811 80),(R Z4712 u124 124),(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R u29 Z1556 29),Z5526,(R u29 Z1556 29),(R u29 Z1556 29)⟩,Z2522,Z3467⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3794,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1036 u88 88),(R (R Z4942 u12 12) u76 76),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R (R Z1867 u99 99) u104 104),(R Z6849 u99 99),(R (R Z1867 u99 99) u104 104),(R (R Z1867 u99 99) u104 104)⟩,(R u126 Z2774 126)⟩,⟨⟨Z276,(R (R Z4066 u12 12) u76 76),Z276,Z276⟩,⟨(R u24 Z1219 24),(R (R Z5022 u12 12) u76 76),(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z2164,(R Z7542 u104 104),Z2164,Z2164⟩,(R u126 Z2978 126)⟩,⟨⟨(R (R Z481 u12 12) u14 14),Z4336,(R (R Z481 u12 12) u14 14),(R (R Z481 u12 12) u14 14)⟩,⟨Z1402,(R Z5311 u124 124),Z1402,Z1402⟩,⟨Z2382,(R (R Z7807 u64 64) u104 104),Z2382,Z2382⟩,(R u126 Z3292 126)⟩,⟨⟨Z901,(R (R Z4750 u12 12) u76 76),Z901,Z901⟩,⟨(R u93 Z1594 93),Z5643,(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u113 Z2554 113),Z3550⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3856,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u24 Z1107 24),(R (R Z4961 u12 12) u76 76),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1943,(R (R Z7001 u99 99) u104 104),Z1943,Z1943⟩,(R Z2812 u39 39)⟩,⟨⟨Z308,(R (R Z4086 u12 12) u76 76),Z308,Z308⟩,⟨(R u93 Z1293 93),(R (R (R Z5048 u12 12) u76 76) u124 124),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2209,(R Z7605 u104 104),Z2209,Z2209⟩,Z3018⟩,⟨⟨(R Z534 u12 12),Z4480,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨Z1422,Z5359,Z1422,Z1422⟩,Z2435,Z3328⟩,⟨⟨Z959,Z4812,Z959,Z959⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5758 u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2603 113),Z3616⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3691,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z991,Z4869,Z991,Z991⟩,⟨(R Z1791 u39 39),Z6543,(R Z1791 u39 39),(R Z1791 u39 39)⟩,Z2667⟩,⟨⟨(R Z167 u12 12),Z3983,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1187,(R (R Z4986 u12 12) u76 76),Z1187,Z1187⟩,⟨Z2041,(R Z7207 u104 104),Z2041,Z2041⟩,(R u24 Z2844 24)⟩,⟨⟨Z347,(R (R Z4120 u12 12) u76 76),Z347,Z347⟩,⟨Z1347,Z5224,Z1347,Z1347⟩,⟨Z2247,(R Z7735 u99 99),Z2247,Z2247⟩,Z3062⟩,⟨⟨(R Z746 u16 16),Z4608,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1476 29),Z5449,(R u29 Z1476 29),(R u29 Z1476 29)⟩,(R u113 Z2509 113),Z3399⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3756,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u24 Z1007 24),(R (R Z4928 u12 12) u76 76),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1833,Z6811,Z1833,Z1833⟩,Z2734⟩,⟨⟨(R u65 Z221 65),Z4048,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z1207 24),(R (R Z5006 u12 12) u76 76),(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨(R u109 Z2122 109),Z7515,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u49 Z2895 49)⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z4244 u124 124),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1382,Z5279,Z1382,Z1382⟩,⟨(R u45 Z2297 45),(R (R (R Z7775 u64 64) u99 99) u104 104),(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u80 (R u78 Z819 78) 80),(R (R Z4736 u12 12) u76 76),(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨(R u29 Z1566 29),Z5537,(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u49 Z2526 49),Z3496⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3816,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1040 u88 88),(R (R Z4947 u12 12) u76 76),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1871,(R (R Z6862 u64 64) u104 104),Z1871,Z1871⟩,(R u126 Z2778 126)⟩,⟨⟨(R u78 Z284 78),(R (R Z4071 u12 12) u76 76),(R u78 Z284 78),(R u78 Z284 78)⟩,⟨(R u24 Z1223 24),(R (R (R Z5026 u12 12) u76 76) u124 124),(R u24 Z1223 24),(R u24 Z1223 24)⟩,⟨Z2178,Z7546,Z2178,Z2178⟩,(R u126 Z2990 126)⟩,⟨⟨(R u78 Z492 78),Z4356,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1406,Z5322,Z1406,Z1406⟩,⟨(R u45 Z2394 45),(R (R Z7817 u64 64) u104 104),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3299⟩,⟨⟨Z920,Z4783,Z920,Z920⟩,⟨(R u24 Z1611 24),Z5698,(R u24 Z1611 24),(R u24 Z1611 24)⟩,(R u113 Z2558 113),Z3572⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3863,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1127,(R (R Z4966 u12 12) u76 76),Z1127,Z1127⟩,⟨Z1950,(R Z7011 u104 104),Z1950,Z1950⟩,Z2818⟩,⟨⟨(R Z324 u39 39),(R (R Z4095 u12 12) u76 76),(R Z324 u39 39),(R Z324 u39 39)⟩,⟨Z1309,(R (R (R Z5055 u12 12) u76 76) u124 124),Z1309,Z1309⟩,⟨Z2218,(R Z7617 u64 64),Z2218,Z2218⟩,Z3038⟩,⟨⟨Z550,Z4538,Z550,Z550⟩,⟨Z1431,Z5369,Z1431,Z1431⟩,(R (R Z2458 u16 16) u64 64),Z3341⟩,⟨⟨Z968,Z4817,Z968,Z968⟩,⟨Z1735,(R Z5799 u124 124),Z1735,Z1735⟩,(R u113 Z2616 113),Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3719,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u24 Z995 24),Z4875,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1821,Z6683,Z1821,Z1821⟩,(R Z2676 u124 124)⟩,⟨⟨Z180,Z3992,Z180,Z180⟩,⟨Z1193,(R (R Z4991 u12 12) u76 76),Z1193,Z1193⟩,⟨Z2045,(R Z7312 u104 104),Z2045,Z2045⟩,(R u24 Z2859 24)⟩,⟨⟨(R u24 Z359 24),Z4200,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R Z1354 u94 94),Z5230,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2259,(R Z7743 u104 104),Z2259,Z2259⟩,Z3072⟩,⟨⟨(R u80 Z756 80),Z4652,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u93 Z1493 93),Z5495,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u113 Z2513 113),Z3422⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3761,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1019,(R (R Z4933 u12 12) u76 76),Z1019,Z1019⟩,⟨Z1837,Z6832,Z1837,Z1837⟩,(R u126 Z2762 126)⟩,⟨⟨(R u65 Z233 65),(R (R Z4057 u12 12) u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u24 Z1211 24),(R (R Z5011 u12 12) u76 76),(R u24 Z1211 24),(R u24 Z1211 24)⟩,⟨Z2149,(R Z7522 u99 99),Z2149,Z2149⟩,(R u113 Z2933 113)⟩,⟨⟨(R u65 Z434 65),Z4258,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1391,Z5298,Z1391,Z1391⟩,⟨(R u45 Z2312 45),(R Z7797 u104 104),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3242⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4740 u12 12) u76 76),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1580 93),Z5572,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u49 Z2531 49),Z3503⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3824,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1065,(R (R Z4952 u12 12) u76 76),Z1065,Z1065⟩,⟨(R u109 Z1905 109),(R Z6893 u104 104),(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2787⟩,⟨⟨(R u78 Z288 78),(R (R Z4076 u12 12) u76 76),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z1254,(R (R Z5038 u12 12) u76 76),Z1254,Z1254⟩,⟨(R Z2185 u110 110),Z7581,(R Z2185 u110 110),(R Z2185 u110 110)⟩,Z3000⟩,⟨⟨(R u78 Z504 78),Z4378,(R u78 Z504 78),(R u78 Z504 78)⟩,⟨Z1410,Z5330,Z1410,Z1410⟩,⟨(R u109 (R u103 Z2410 103) 109),Z7823,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,(R u126 Z3306 126)⟩,⟨⟨Z924,Z4790,Z924,Z924⟩,⟨(R u80 Z1651 80),(R Z5722 u124 124),(R u80 Z1651 80),(R u80 Z1651 80)⟩,(R u49 Z2579 49),Z3581⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3875,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1142 u88 88) u94 94),(R (R Z4970 u12 12) u76 76),(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨(R (R Z1971 u104 104) u110 110),(R Z7021 u64 64),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,Z2822⟩,⟨⟨Z332,(R (R Z4102 u12 12) u76 76),Z332,Z332⟩,⟨Z1323,Z5197,Z1323,Z1323⟩,⟨Z2225,(R Z7698 u99 99),Z2225,Z2225⟩,Z3044⟩,⟨⟨Z556,Z4563,Z556,Z556⟩,⟨Z1440,Z5381,Z1440,Z1440⟩,(R u80 Z2468 80),Z3355⟩,⟨⟨Z972,Z4828,Z972,Z972⟩,⟨Z1751,(R Z5811 u124 124),Z1751,Z1751⟩,Z2646,Z3639⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31528 ok31528)
