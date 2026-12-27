import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s20981 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391869) (lf 57349) (lf 57349)) (node (lf 57728185999399) (lf 8855247897879028072492) (lf 57728185999399) (lf 57728185999399)) (node (lf 57730333745161) (lf 90170020102166) (lf 57730333745161) (lf 57730333745161)) (lf 7449976939)) (node (node (lf 13490266249) (lf 1080971124496269356) (lf 13490266249) (lf 13490266249)) (node (lf 1071952929991475342) (lf 9298113875234985246772) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 134704738771155) (lf 1153029265336860720) (lf 134704738771155) (lf 134704738771155)) (lf 16309182643)) (node (node (lf 10537312403) (lf 1135030259721961539) (lf 10537312403) (lf 10537312403)) (node (lf 1515577) (lf 123159664394326) (lf 1515577) (lf 1515577)) (lf 761883) (lf 141303419248833)) (node (node (lf 1302559) (lf 7084324430306089467934) (lf 1302559) (lf 1302559)) (node (lf 1581247) (lf 9445480638052814864392) (lf 1581247) (lf 1581247)) (lf 1876163) (lf 3260743))) (node (node (node (lf 1597587) (lf 85767142006812) (lf 1597587) (lf 1597587)) (node (lf 101716168319113) (lf 8855392013067104190508) (lf 101716168319113) (lf 101716168319113)) (node (lf 5302231115) (lf 828752495148138532) (lf 5302231115) (lf 5302231115)) (lf 130307900154029)) (node (node (lf 95118293049483) (lf 1008905279020490804) (lf 95118293049483) (lf 95118293049483)) (node (lf 7583703085) (lf 123157516910646) (lf 7583703085) (lf 7583703085)) (node (lf 9003002018649834291348) (lf 1153049056546455600) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 1135041811574325428)) (node (node (lf 10256777031044682629126) (lf 8855193845887406506012) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 499755) (lf 747687708499165220) (lf 499755) (lf 499755)) (lf 6510321693) (lf 3277079)) (node (node (lf 6510092317) (lf 8264961087021922041886) (lf 6510092317) (lf 6510092317)) (node (lf 1153027620231151800) (lf 118756383326216) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 7315693637) (lf 3424597))) (node (node (node (lf 11074117765) (lf 810737553727979550) (lf 11074117765) (lf 11074117765)) (node (lf 1417261) (lf 105564793733166) (lf 1417261) (lf 1417261)) (node (lf 121509793800333) (lf 140748495257636) (lf 121509793800333) (lf 121509793800333)) (lf 1957999)) (node (node (lf 43433863667727) (lf 13087801408) (lf 43433863667727) (lf 43433863667727)) (node (lf 64325255864341) (lf 1135012667535769664) (lf 64325255864341) (lf 64325255864341)) (node (lf 122610110881991) (lf 118760409858116) (lf 122610110881991) (lf 122610110881991)) (lf 114852675792889672658419772)) (node (node (lf 12416376981) (lf 9297969746852769595420) (lf 12416376981) (lf 12416376981)) (node (lf 1466523) (lf 972885282054144068) (lf 1466523) (lf 1466523)) (lf 9298167940976408625308) (lf 3457325)) (node (node (lf 99517145063557) (lf 131951999451166) (lf 99517145063557) (lf 99517145063557)) (node (lf 117111747322053) (lf 9395634188) (lf 117111747322053) (lf 117111747322053)) (lf 7047274567) (lf 3490139))) (node (node (node (lf 11208302727) (lf 10603749406) (lf 11208302727) (lf 11208302727)) (node (lf 8707709974640019669132) (lf 864790089736650804) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5839167571) (lf 129753513033766) (lf 5839167571) (lf 5839167571)) (lf 70926084153393)) (node (node (lf 401421) (lf 131948912164931) (lf 401421) (lf 401421)) (node (lf 65424767508519) (lf 116561923440716) (lf 65424767508519) (lf 65424767508519)) (node (lf 53332287332425) (lf 127557845188696) (lf 53332287332425) (lf 53332287332425)) (lf 140753998954686)) (node (node (lf 253979) (lf 10469621788) (lf 253979) (lf 253979)) (node (lf 12685058221) (lf 9445372551661757775880) (lf 12685058221) (lf 12685058221)) (lf 8657838169) (lf 3277113)) (node (node (lf 100617059360903) (lf 116559507521576) (lf 100617059360903) (lf 100617059360903)) (node (lf 118210990497927) (lf 101164599672846) (lf 118210990497927) (lf 118210990497927)) (lf 16577781927) (lf 3285391)))) (node (node (node (node (lf 1106053) (lf 3506557) (lf 1106053) (lf 1106053)) (node (lf 57727649128485) (lf 100067101294636) (lf 57727649128485) (lf 57727649128485)) (node (lf 128106595147913) (lf 1098960780235505686) (lf 128106595147913) (lf 128106595147913)) (lf 16040943787)) (node (node (lf 5033287691) (lf 1135014320024813612) (lf 5033287691) (lf 5033287691)) (node (lf 26941189365801) (lf 131953475846196) (lf 26941189365801) (lf 26941189365801)) (node (lf 134705007239381) (lf 1098987168514752560) (lf 134705007239381) (lf 134705007239381)) (lf 13724936101522781798452)) (node (node (lf 10537312389) (lf 1135039060579942512) (lf 10537312389) (lf 10537312389)) (node (lf 35737953542185) (lf 9298240000213807661152) (lf 35737953542185) (lf 35737953542185)) (lf 1810635) (lf 3195139)) (node (node (lf 999886538786652302) (lf 7084333437505344225310) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12819226783) (lf 972852292208689160) (lf 12819226783) (lf 12819226783)) (lf 1892547) (lf 3391821))) (node (node (node (lf 2483101701) (lf 1080953531236483100) (lf 2483101701) (lf 2483101701)) (node (lf 1044936279962468516) (lf 117659287601196) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1679437) (lf 1098968476816900132) (lf 1679437) (lf 1679437)) (lf 139104396091565)) (node (node (lf 112711552835717) (lf 918834384642531382) (lf 112711552835717) (lf 112711552835717)) (node (lf 91882494649641645491191848) (lf 7822320312737077985344) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 65426915254343) (lf 108863999754296) (lf 65426915254343) (lf 65426915254343)) (lf 1684411689229533238)) (node (node (lf 12282159251) (lf 7895981168451274506268) (lf 12282159251) (lf 12282159251)) (node (lf 516139) (lf 11006861348) (lf 516139) (lf 516139)) (lf 8389369933) (lf 3522845)) (node (node (lf 1351843) (lf 8265006123018195828766) (lf 1351843) (lf 1351843)) (node (lf 565315) (lf 134149546344456) (lf 565315) (lf 565315)) (lf 15906709733) (lf 3424599))) (node (node (node (lf 13221798021) (lf 864777994370547742) (lf 13221798021) (lf 13221798021)) (node (lf 59926672416781) (lf 1008901980485697582) (lf 59926672416781) (lf 59926672416781)) (node (lf 1062962225558880396) (lf 828753594659766310) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 16175194343)) (node (node (lf 86871016292486) (lf 13423370312) (lf 86871016292486) (lf 86871016292486)) (node (lf 93091568025196665124454420) (lf 8855446067257749012544) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 122609976533143) (lf 134153572876356) (lf 122609976533143) (lf 122609976533143)) (lf 141304224719085)) (node (node (lf 14564139159) (lf 864776895597117468) (lf 14564139159) (lf 14564139159)) (node (lf 4362575925) (lf 972886381565771846) (lf 4362575925) (lf 4362575925)) (lf 6510338079) (lf 3522863)) (node (node (lf 8412526040113757855906) (lf 94569274638376) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 117111747289221) (lf 118756651761676) (lf 117111747289221) (lf 117111747289221)) (lf 7449927719) (lf 3408225))) (node (node (node (lf 13355835527) (lf 783718705078321192) (lf 13355835527) (lf 13355835527)) (node (lf 61026184060967) (lf 105565196386356) (lf 61026184060967) (lf 61026184060967)) (node (lf 14430134419) (lf 140748629475366) (lf 14430134419) (lf 14430134419)) (lf 141303419363565)) (node (node (lf 10134659219) (lf 1080980466318344259) (lf 10134659219) (lf 10134659219)) (node (lf 65424633159703) (lf 123158993305676) (lf 65424633159703) (lf 65424633159703)) (node (lf 1549291054346960968) (lf 140751984918616) (lf 1549291054346960968) (lf 1549291054346960968)) (lf 70926889525345)) (node (node (lf 1269899) (lf 9298113862040845713436) (lf 1269899) (lf 1269899)) (node (lf 16980091053) (lf 6789140484234552836104) (lf 16980091053) (lf 16980091053)) (lf 1153045214564942040) (lf 3350935)) (node (node (lf 8486285992611741450374) (lf 9298167911833444024360) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8486466154191170060422) (lf 129751902421006) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 13282160193960349040680) (lf 3457393)))) (node (node (node (node (lf 1597573) (lf 756694358065217564) (lf 1597573) (lf 1597573)) (node (lf 31339370061833) (lf 8265006130714777223212) (lf 31339370061833) (lf 31339370061833)) (node (lf 128107668906121) (lf 135249997512726) (lf 128107668906121) (lf 128107668906121)) (lf 68727060930605)) (node (node (lf 11476787339) (lf 1008901984982138926) (lf 11476787339) (lf 11476787339)) (node (lf 3288719401) (lf 105565330604086) (lf 3288719401) (lf 3288719401)) (node (lf 134705007206597) (lf 15838576688) (lf 134705007206597) (lf 134705007206597)) (lf 134706483601589)) (node (node (lf 14295408773) (lf 7084261378811794538524) (lf 14295408773) (lf 14295408773)) (node (lf 12416639157) (lf 747682759421771784) (lf 12416639157) (lf 12416639157)) (lf 1826971) (lf 3482023)) (node (node (lf 253981) (lf 95668115193886) (lf 253981) (lf 253981)) (node (lf 4362575921) (lf 101164197019656) (lf 4362575921) (lf 4362575921)) (lf 1925283) (lf 3359055))) (node (node (node (lf 2483200005) (lf 13087506460) (lf 2483200005) (lf 2483200005)) (node (lf 1044936279962452104) (lf 131952938975276) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 12249052438445024641036) (lf 107763145932836) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 130307497500845)) (node (node (lf 918828891447050372) (lf 954868679756505152) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12148170899) (lf 7896125303430559924288) (lf 12148170899) (lf 12148170899)) (node (lf 103367511432038939215151174) (lf 130854232637496) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 16577880247)) (node (node (lf 14429708439) (lf 7895990175650529263644) (lf 14429708439) (lf 14429708439)) (node (lf 1564861) (lf 1044926383417786406) (lf 1564861) (lf 1564861)) (lf 16980386013) (lf 3227941)) (node (node (lf 1351717) (lf 9298077834343338311710) (lf 1351717) (lf 1351717)) (node (lf 1614019) (lf 9002983960264349253640) (lf 1614019) (lf 1614019)) (lf 16443613413) (lf 3211609))) (node (node (node (lf 1543626759) (lf 107212987547678) (lf 1543626759) (lf 1543626759)) (node (lf 90673421238059478307651596) (lf 8265105211006091182126) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 61028197523471) (lf 1098969576328527910) (lf 61028197523471) (lf 61028197523471)) (lf 1080995317913796782)) (node (node (lf 1006739465) (lf 1008918479804039244) (lf 1006739465) (lf 1006739465)) (node (lf 6936804533563976614036) (lf 138551351017536) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9076798002144061571222) (lf 118760544075846) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 1153060609204125884)) (node (node (lf 14564139145) (lf 9298023790048298139676) (lf 14564139145) (lf 14564139145)) (node (lf 8389107765) (lf 15973179502) (lf 8389107765) (lf 8389107765)) (lf 15101321431) (lf 3522869)) (node (node (lf 1368103) (lf 98967321215016) (lf 1368103) (lf 1368103)) (node (lf 8412634141899923931268) (lf 82472901722126) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16040927463) (lf 3539297))) (node (node (node (lf 1122313) (lf 13087604776) (lf 1122313) (lf 1122313)) (node (lf 91277957943850287122169894) (lf 8265060178308352278580) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 48933972254741) (lf 891813885987192880) (lf 48933972254741) (lf 48933972254741)) (lf 140753663541480)) (node (node (lf 14161436819) (lf 1008923970718318659) (lf 14161436819) (lf 14161436819)) (node (lf 135802102669479) (lf 14362001486) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101272279) (lf 130857722298476) (lf 15101272279) (lf 15101272279)) (lf 17249050865)) (node (node (lf 6241361941) (lf 123155772080156) (lf 6241361941) (lf 6241361941)) (node (lf 4362592303) (lf 9002749773083725561864) (lf 4362592303) (lf 4362592303)) (lf 140752589668568) (lf 3522881)) (node (node (lf 26940786663461) (lf 7895990184446622285868) (lf 26940786663461) (lf 26940786663461)) (node (lf 57729259987013) (lf 90169885884436) (lf 57729259987013) (lf 57729259987013)) (lf 132506789388457) (lf 3252619)))) (node (node (node (node (lf 1597575) (lf 864780749122306076) (lf 1597575) (lf 1597575)) (node (lf 92919941079177) (lf 7896125292435443646508) (lf 92919941079177) (lf 92919941079177)) (node (lf 8560262138234951729288) (lf 7969741127546529169444) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 139104396091627)) (node (node (lf 3020136461) (lf 864790088998453300) (lf 3020136461) (lf 3020136461)) (node (lf 35737416605737) (lf 954863182198456374) (lf 35737416605737) (lf 35737416605737)) (node (lf 8117540287063797563540) (lf 17180917808) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 1135041812513980628)) (node (node (lf 7822230220957683957892) (lf 86871887822876) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12416622761) (lf 747682759824424974) (lf 12416622761) (lf 12416622761)) (lf 1810525) (lf 3178761)) (node (node (lf 794655) (lf 7896017198347805163550) (lf 794655) (lf 794655)) (node (lf 96718788228421268288241712) (lf 7969876220142187741192) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 1876069) (lf 3490127))) (node (node (node (lf 10000343173) (lf 878294296917508126) (lf 10000343173) (lf 10000343173)) (node (lf 11611234443) (lf 864786791201767470) (lf 11611234443) (lf 11611234443)) (node (lf 130305886871749) (lf 129753378816036) (lf 130305886871749) (lf 130305886871749)) (lf 8855504637150434525356)) (node (node (lf 1171471) (lf 1008913531800387648) (lf 1171471) (lf 1171471)) (node (lf 8929043885775664726162) (lf 954868679756595264) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 103367511432038939215052822) (lf 108864805060676) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 1112522164304265398)) (node (node (lf 118208171532435) (lf 810733700068573212) (lf 118208171532435) (lf 118208171532435)) (node (lf 1564851) (lf 891820488761327684) (lf 1564851) (lf 1564851)) (lf 14832803997) (lf 3211559)) (node (node (lf 88255274414891845003001860) (lf 116558836432926) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 46734412161093) (lf 90169349013516) (lf 46734412161093) (lf 46734412161093)) (lf 16443547813) (lf 3359067))) (node (node (node (lf 4764917767) (lf 1008893184392585246) (lf 4764917767) (lf 4764917767)) (node (lf 846771849111306380) (lf 9298167915131978907694) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 12322920488879339945998) (lf 107763280150566) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 70926084202601)) (node (node (lf 3288457225) (lf 1135019269370642508) (lf 3288457225) (lf 3288457225)) (node (lf 9002857884217955877012) (lf 123158724870216) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1777753) (lf 134153707094086) (lf 1777753) (lf 1777753)) (lf 17249001695)) (node (node (lf 972878684649324680) (lf 8265060165114212745244) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 12953559221) (lf 1099008059235991579) (lf 12953559221) (lf 12953559221)) (lf 14967038111) (lf 3473719)) (node (node (lf 88859811120682653817520134) (lf 8265006128515753967656) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 47834058006599) (lf 828740400520232974) (lf 47834058006599) (lf 47834058006599)) (lf 16577847527) (lf 3260777))) (node (node (node (lf 13490004103) (lf 918841537910636588) (lf 13490004103) (lf 13490004103)) (node (lf 105015105872015) (lf 954862082686828596) (lf 105015105872015) (lf 105015105872015)) (node (lf 102762089264516544363790356) (lf 1062950674377408560) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 16443662547)) (node (node (lf 46732801187861) (lf 15033720928) (lf 46732801187861) (lf 46732801187861)) (node (lf 7010591510958326464662) (lf 117661971955796) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101272265) (lf 135255903092846) (lf 15101272265) (lf 15101272265)) (lf 17248952513)) (node (node (lf 990878240020267148) (lf 8264898036627138740254) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4228243487) (lf 91268592222216) (lf 4228243487) (lf 4228243487)) (lf 106994141370981130044981282) (lf 3260741)) (node (node (lf 31339370061863) (lf 7084360466799689891884) (lf 31339370061863) (lf 31339370061863)) (node (lf 57729259986953) (lf 108861583835156) (lf 57729259986953) (lf 57729259986953)) (lf 1080992019110461608) (lf 3449251))))) (node (node (node (node (node (lf 155655) (lf 3416479) (lf 155655) (lf 155655)) (node (lf 57727112241161) (lf 9297969755648862617644) (lf 57727112241161) (lf 57727112241161)) (node (lf 110514274869385) (lf 91269531746326) (lf 110514274869385) (lf 110514274869385)) (lf 16040960235)) (node (node (lf 900812293645844612) (lf 11544059948) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1071961176664260750) (lf 117659824472116) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 134704470319301) (lf 13288128560) (lf 134704470319301) (lf 134704470319301)) (lf 1108019665060905138)) (node (node (lf 12147925139) (lf 1135030264486920288) (lf 12147925139) (lf 12147925139)) (node (lf 35737953558581) (lf 131955757547606) (lf 35737953558581) (lf 35737953558581)) (lf 104576584825608356753915930) (lf 1157563658807279808)) (node (node (lf 2080563215) (lf 7895981169550786134046) (lf 2080563215) (lf 2080563215)) (node (lf 12819292335) (lf 828737101985349640) (lf 12819292335) (lf 12819292335)) (lf 1876131) (lf 3293511))) (node (node (node (lf 7158066364012550996100) (lf 963856087936163868) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 128104447385737) (lf 116559775957036) (lf 128104447385737) (lf 128104447385737)) (node (lf 15772262603) (lf 891802890870849572) (lf 15772262603) (lf 15772262603)) (lf 139104396091621)) (node (node (lf 112710479093899) (lf 12080930868) (lf 112710479093899) (lf 112710479093899)) (node (lf 4362477609) (lf 131953610063926) (lf 4362477609) (lf 4362477609)) (node (lf 1761367) (lf 1153051255569743920) (lf 1761367) (lf 1761367)) (lf 2023543)) (node (node (lf 10256777044238822162438) (lf 92369446043676) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 499739) (lf 90170355744804) (lf 499739) (lf 499739)) (lf 6241820749) (lf 3326231)) (node (node (lf 794689) (lf 100066161770526) (lf 794689) (lf 794689)) (node (lf 140750441922748) (lf 127552476479496) (lf 140750441922748) (lf 140750441922748)) (lf 7315693605) (lf 3539285))) (node (node (node (lf 13221601413) (lf 810734798842003486) (lf 13221601413) (lf 13221601413)) (node (lf 59926403964965) (lf 918829986730311726) (lf 59926403964965) (lf 59926403964965)) (node (lf 130305886822541) (lf 8560262117887677497380) (lf 130305886822541) (lf 130305886822541)) (lf 62129856700463)) (node (node (lf 96217938911371) (lf 1135012667535679552) (lf 96217938911371) (lf 96217938911371)) (node (lf 64324987297813) (lf 116561118134336) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804250415303) (lf 127556503011396) (lf 135804250415303) (lf 135804250415303)) (lf 114852675792889672658288700)) (node (node (lf 14563860629) (lf 7822239228152575868956) (lf 14563860629) (lf 14563860629)) (node (lf 1400987) (lf 1044942876092203076) (lf 1400987) (lf 1400987)) (lf 1826911) (lf 3359023)) (node (node (lf 99517413499013) (lf 138549069316126) (lf 99517413499013) (lf 99517413499013)) (node (lf 112713432342661) (lf 1062926485121531916) (lf 112713432342661) (lf 112713432342661)) (lf 7047274535) (lf 3539291))) (node (node (node (lf 13355786375) (lf 13087522846) (lf 13355786375) (lf 13355786375)) (node (lf 1062952877763625100) (lf 7896071253637961613364) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14430150867) (lf 130853024677926) (lf 14430150867) (lf 14430150867)) (lf 13577380161132323242032)) (node (node (lf 401417) (lf 639043) (lf 401417) (lf 401417)) (node (lf 65424767508503) (lf 9298113888429124780108) (lf 65424767508503) (lf 65424767508503)) (node (lf 12691792317210438565960) (lf 129756868477016) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 140753462083774)) (node (node (lf 1286299) (lf 7896161312436369653788) (lf 1286299) (lf 1286299)) (node (lf 12685058205) (lf 81372987424776) (lf 12685058205) (lf 12685058205)) (lf 12987084341976450695256) (lf 3359035)) (node (node (lf 127005875364007) (lf 117659019165736) (lf 127005875364007) (lf 127005875364007)) (node (lf 1035945575462789314) (lf 107761669537806) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 15503777959) (lf 3342703)))) (node (node (node (node (lf 1138821) (lf 3539325) (lf 1138821) (lf 1138821)) (node (lf 31338833158153) (lf 864785691690139692) (lf 31338833158153) (lf 31338833158153)) (node (lf 128107668906181) (lf 1153003976569258006) (lf 128107668906181) (lf 128107668906181)) (lf 1071986469458493610)) (node (node (lf 9597722763) (lf 810743601377476654) (lf 9597722763) (lf 9597722763)) (node (lf 35737416622125) (lf 9298239976024551850036) (lf 35737416622125) (lf 35737416622125)) (node (lf 134704738771141) (lf 1153030364848504880) (lf 134704738771141) (lf 134704738771141)) (lf 13724904574675183108148)) (node (node (lf 12147990677) (lf 16912769148) (lf 12147990677) (lf 12147990677)) (node (lf 1405154423445291048) (lf 138553498501216) (lf 1405154423445291048) (lf 1405154423445291048)) (lf 1810587) (lf 3285391)) (node (node (lf 999903581552459926) (lf 7895990176750040891422) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1564847) (lf 1044909887320358920) (lf 1564847) (lf 1564847)) (lf 1892515) (lf 3440973))) (node (node (node (lf 4630585349) (lf 1080971123422527516) (lf 4630585349) (lf 4630585349)) (node (lf 1044928033423917192) (lf 8855446056262632734764) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 59929625468997) (lf 1153011673150652452) (lf 59929625468997) (lf 59929625468997)) (lf 132507057627309)) (node (node (lf 112711552966797) (lf 900825483422752832) (lf 112711552966797) (lf 112711552966797)) (node (lf 1466419) (lf 109964048269376) (lf 1466419) (lf 1466419)) (node (lf 48934106488855) (lf 118759604551736) (lf 48934106488855) (lf 48934106488855)) (lf 13798700558169410289718)) (node (node (lf 14429642899) (lf 8264916049926136627228) (lf 14429642899) (lf 14429642899)) (node (lf 417835) (lf 1044925283906158628) (lf 417835) (lf 417835)) (lf 8389369885) (lf 3359007)) (node (node (lf 1368227) (lf 105563719991326) (lf 1368227) (lf 1368227)) (node (lf 581699) (lf 135249057988616) (lf 581699) (lf 581699)) (lf 16443580645) (lf 3473751))) (node (node (node (lf 7231862348606289805445) (lf 878307491057238046) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 59926403915789) (lf 1135002771931119662) (lf 59926403915789) (lf 59926403915789)) (node (lf 1062970472097464460) (lf 891803990382477350) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 16175194287)) (node (node (lf 95667109314694) (lf 112155421147203) (lf 95667109314694) (lf 95667109314694)) (node (lf 134702322573461) (lf 123158187999296) (lf 134702322573461) (lf 134702322573461)) (node (lf 135804116066455) (lf 135253084520516) (lf 135804116066455) (lf 135804116066455)) (lf 141304224653501)) (node (node (lf 12416360585) (lf 7822284264148849655836) (lf 12416360585) (lf 12416360585)) (node (lf 4362575917) (lf 1044943975603830854) (lf 4362575917) (lf 4362575917)) (lf 6376054863) (lf 3178801)) (node (node (lf 8412490009117514285188) (lf 7895990182247599030312) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 125908377182341) (lf 129751768203276) (lf 125908377182341) (lf 125908377182341)) (lf 7986798663) (lf 3440993))) (node (node (node (lf 11208417415) (lf 1008898686447255592) (lf 11208417415) (lf 11208417415)) (node (lf 61026184060943) (lf 9298023803242437673012) (lf 61026184060943) (lf 61026184060943)) (node (lf 8929188018558074372242) (lf 8560262118987189125158) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 141303419363561)) (node (node (lf 12013707411) (lf 14228414548) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730989123407855654) (lf 9298167931624653324364) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 123709622509781) (lf 129757942218856) (lf 123709622509781) (lf 123709622509781)) (lf 70926889525313)) (node (node (lf 1286173) (lf 8265105201110486532124) (lf 1286173) (lf 1286173)) (node (lf 16980091037) (lf 90169080578056) (lf 16980091037) (lf 16980091037)) (lf 123709958095064) (lf 3375425)) (node (node (lf 8486322021408760414342) (lf 138549740404776) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1035945575395639430) (lf 130851414065166) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 108807456308923179341512744) (lf 3482023)))) (node (node (node (node (lf 1138823) (lf 774708756574732316) (lf 1138823) (lf 1138823)) (node (lf 57728186064937) (lf 8855301941074556616748) (lf 57728186064937) (lf 57728186064937)) (node (lf 1044953874296258756) (lf 747687701318516772) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 62129722466349)) (node (node (lf 13624270987) (lf 1080959579020197934) (lf 13624270987) (lf 13624270987)) (node (lf 4362477615) (lf 8265060179407863906358) (lf 4362477615) (lf 4362477615)) (node (lf 121510330671253) (lf 15972810800) (lf 121510330671253) (lf 121510330671253)) (lf 139104664461525)) (node (node (lf 14295670933) (lf 711654508266242076) (lf 14295670933) (lf 14295670933)) (node (lf 12953526455) (lf 85221278351368) (lf 12953526455) (lf 12953526455)) (lf 1728715) (lf 3514795)) (node (node (lf 4362330141) (lf 7084360459103108497438) (lf 4362330141) (lf 4362330141)) (node (lf 4362543153) (lf 8560117987306438590472) (lf 4362543153) (lf 4362543153)) (lf 1990851) (lf 3408207))) (node (node (node (lf 4630683653) (lf 1134996726765027356) (lf 4630683653) (lf 4630683653)) (node (lf 1400875) (lf 138550008840236) (lf 1400875) (lf 1400875)) (node (lf 12249124496039062568972) (lf 108862657576996) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 139104127393965)) (node (node (lf 918828892453707914) (lf 963875884313002048) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 16308936883) (lf 8265060184905422045248) (lf 16308936883) (lf 16308936883)) (node (lf 103366625961301253300994070) (lf 134152767569976) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 16577781975)) (node (node (lf 12282159239) (lf 8264925057125391384604) (lf 12282159239) (lf 12282159239)) (node (lf 1548467) (lf 101165472088112) (lf 1548467) (lf 1548467)) (lf 15101304989) (lf 3260709)) (node (node (lf 29140078370853) (lf 963857187447881758) (lf 29140078370853) (lf 29140078370853)) (node (lf 1630403) (lf 9445777875628221857800) (lf 1630403) (lf 1630403)) (lf 15906676933) (lf 3277145))) (node (node (node (lf 2617368583) (lf 954849988058832926) (lf 2617368583) (lf 2617368583)) (node (lf 90673421238059478307602444) (lf 117659421818926) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 12322920488879339946054) (lf 1153012772662280230) (lf 12322920488879339946054) (lf 12322920488879339946054)) (lf 1974385)) (node (node (lf 122893) (lf 1080976073842098252) (lf 122893) (lf 122893)) (node (lf 9002857885867424759972) (lf 112163608428616) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9076770979996205891734) (lf 127556637229126) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 1153060608667254972)) (node (node (lf 101165137297544) (lf 109961632350236) (lf 101165137297544) (lf 101165137297544)) (node (lf 4094009373) (lf 16375513115) (lf 4094009373) (lf 4094009373)) (lf 1843423) (lf 3359031)) (node (node (lf 30239724216359) (lf 7379517376979811090472) (lf 30239724216359) (lf 30239724216359)) (node (lf 8412670170696942895236) (lf 6125057700878335901710) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16577798375) (lf 3342691))) (node (node (node (lf 4899282953) (lf 1134999476013858856) (lf 4899282953) (lf 4899282953)) (node (lf 91277957943850287122169870) (lf 8855355988668131672116) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 64327403610133) (lf 12348489776) (lf 64327403610133) (lf 64327403610133)) (lf 140753663525096)) (node (node (lf 7748434236364146507923) (lf 14362001475) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135801968418983) (lf 15033172046) (lf 135801968418983) (lf 135801968418983)) (node (lf 14564384969) (lf 134156257230956) (lf 14564384969) (lf 14564384969)) (lf 17249050849)) (node (node (lf 85837127663780156267462668) (lf 9298167905236374257692) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4362592287) (lf 9445471630853560107016) (lf 4362592287) (lf 4362592287)) (lf 140752589652184) (lf 3547567)) (node (node (lf 31338833174565) (lf 8264925065921484406828) (lf 31338833174565) (lf 31338833174565)) (node (lf 40136939708425) (lf 828743699055116308) (lf 40136939708425) (lf 40136939708425)) (lf 128108474212521) (lf 3277175)))) (node (node (node (node (lf 1204363) (lf 878307490923020316) (lf 1204363) (lf 1204363)) (node (lf 101716168335497) (lf 8265060173910305767468) (lf 101716168335497) (lf 101716168335497)) (node (lf 1044953874296258696) (lf 8560036937906308562980) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 132507057873069)) (node (node (lf 5167620109) (lf 918833285130903604) (lf 5167620109) (lf 5167620109)) (node (lf 3288703017) (lf 1008906378532208694) (lf 3288703017) (lf 3288703017)) (node (lf 9003002018649834406036) (lf 1044953867785797680) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 1135041812513980596)) (node (node (lf 1237015) (lf 7084306414808068325404) (lf 1237015) (lf 1237015)) (node (lf 12953526441) (lf 85221681004558) (lf 12953526441) (lf 12953526441)) (lf 6510321749) (lf 3195157)) (node (node (lf 6510092319) (lf 8264952079822667284510) (lf 6510092319) (lf 6510092319)) (node (lf 141300197744825) (lf 8560172030501967134728) (lf 141300197744825) (lf 141300197744825)) (lf 7315726437) (lf 3539279))) (node (node (node (lf 11074084997) (lf 774706001822973982) (lf 11074084997) (lf 11074084997)) (node (lf 11745452171) (lf 7896071250339426730030) (lf 11745452171) (lf 11745452171)) (node (lf 112713566560397) (lf 130852890460196) (lf 112713566560397) (lf 112713566560397)) (lf 9298240007368015970476)) (node (node (lf 3154370575) (lf 1080969471201927232) (lf 3154370575) (lf 3154370575)) (node (lf 1482805) (lf 963875879145553984) (lf 1482805) (lf 1482805)) (node (lf 103367511432038389123694614) (lf 7969885260326791331908) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 1024123)) (node (node (lf 118208171532423) (lf 8264952078723155656732) (lf 118208171532423) (lf 118208171532423)) (node (lf 1564843) (lf 13153894427) (lf 1564843) (lf 1564843)) (lf 16980353229) (lf 3260711)) (node (node (lf 99517413531813) (lf 8265105202209998159902) (lf 99517413531813) (lf 99517413531813)) (node (lf 97926681079912863791333380) (lf 9002749775282748817420) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 15369543845) (lf 3391835))) (node (node (node (lf 4765048839) (lf 1008913529518686238) (lf 4765048839) (lf 4765048839)) (node (lf 1062952877763674276) (lf 131953073193006) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 12322920488879339913230) (lf 108862791794726) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 62129856913457)) (node (node (lf 401423) (lf 116553870327875) (lf 401423) (lf 401423)) (node (lf 9002857885867424645268) (lf 131954818023496) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 53332287348821) (lf 135253218738246) (lf 53332287348821) (lf 53332287348821)) (lf 17248936159)) (node (node (lf 118759605059720) (lf 112160655638556) (lf 118759605059720) (lf 118759605059720)) (node (lf 12953559213) (lf 76974940848136) (lf 12953559213) (lf 12953559213)) (lf 1826975) (lf 3506487)) (node (node (lf 88859811120685952352403462) (lf 105564391079976) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 98531217785703672605851654) (lf 9529851918) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16040911047) (lf 3309929))) (node (node (node (lf 11342520453) (lf 954857684640227372) (lf 11342520453) (lf 11342520453)) (node (lf 131403384938639) (lf 12080234548) (lf 131403384938639) (lf 131403384938639)) (node (lf 102762974726248130400632852) (lf 1098979471933243440) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16443662515)) (node (node (lf 46732801122309) (lf 15033172035) (lf 46732801122309) (lf 46732801122309)) (node (lf 9076653869361651925158) (lf 123159530176596) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1008925627905638600) (lf 140753461313646) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 17248821441)) (node (node (lf 990895282651873428) (lf 92369580261406) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12953575607) (lf 7969741112153366380552) (lf 12953575607) (lf 12953575607)) (lf 1892581) (lf 3293509)) (node (node (lf 26940786663433) (lf 7527082324569524437036) (lf 26940786663433) (lf 26940786663433)) (node (lf 57730333745221) (lf 118757188632596) (lf 57730333745221) (lf 57730333745221)) (lf 1049465172316979368) (lf 3187075))))) (node (node (node (node (node (lf 548871) (lf 3441021) (lf 548871) (lf 548871)) (node (lf 31339370061861) (lf 7822239236948668891180) (lf 31339370061861) (lf 31339370061861)) (node (lf 128107668906183) (lf 828744798566744086) (lf 128107668906183) (lf 128107668906183)) (lf 15906726091)) (node (node (lf 1138699) (lf 11543273516) (lf 1138699) (lf 1138699)) (node (lf 1071961176664227982) (lf 123157382692916) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 117112149942421) (lf 972886377069330480) (lf 117112149942421) (lf 117112149942421)) (lf 2007157)) (node (node (lf 14295408787) (lf 16107462768) (lf 14295408787) (lf 14295408787)) (node (lf 31339772813353) (lf 138552827412566) (lf 31339772813353) (lf 31339772813353)) (lf 1827037) (lf 3162371)) (node (node (lf 86441664369572064459407374) (lf 8264916051025648255006) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12819292319) (lf 891787497708060680) (lf 12819292319) (lf 12819292319)) (lf 1925351) (lf 3342663))) (node (node (node (lf 1089541) (lf 1008895937198424092) (lf 1089541) (lf 1089541)) (node (lf 128105521160329) (lf 9298113870836938735660) (lf 128105521160329) (lf 128105521160329)) (node (lf 13758980235) (lf 11006246948) (lf 13758980235) (lf 13758980235)) (lf 132507057823917)) (node (node (lf 95118293049477) (lf 12080144436) (lf 95118293049477) (lf 95118293049477)) (node (lf 7583703081) (lf 138550679928886) (lf 7583703081) (lf 7583703081)) (node (lf 48934106587159) (lf 7305793459875714990136) (lf 48934106587159) (lf 48934106587159)) (lf 1684411689229664342)) (node (node (lf 10256777044239291965446) (lf 6641602571436743295004) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1007677) (lf 11006148635) (lf 1007677) (lf 1007677)) (lf 8389369941) (lf 3440925)) (node (node (lf 303139) (lf 864777995108745246) (lf 303139) (lf 303139)) (node (lf 140750441922744) (lf 129751499767816) (lf 140750441922744) (lf 140750441922744)) (lf 7852564517) (lf 3359063))) (node (node (node (lf 11074183301) (lf 819744752982736926) (lf 11074183301) (lf 11074183301)) (node (lf 26941055082509) (lf 8265060175009817395246) (lf 26941055082509) (lf 26941055082509)) (node (lf 1062970472097464516) (lf 9445777891021384646692) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 110620845065368920025317422)) (node (node (lf 96217938911367) (lf 963880277192015939) (lf 96217938911367) (lf 96217938911367)) (node (lf 93091568025198314593337380) (lf 8855401031261475225664) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 119311441649815) (lf 129755526299716) (lf 119311441649815) (lf 119311441649815)) (lf 114852675792889672121417788)) (node (node (lf 12416376969) (lf 100066027552796) (lf 12416376969) (lf 12416376969)) (node (lf 855787295240175770) (lf 1098986069003108379) (lf 855787295240175770) (lf 855787295240175770)) (lf 6510338135) (lf 3457327)) (node (node (lf 125906229436549) (lf 7895981175048344272936) (lf 125906229436549) (lf 125906229436549)) (node (lf 117111478853765) (lf 1098955282677366796) (lf 117111478853765) (lf 117111478853765)) (lf 7986864231) (lf 3318163))) (node (node (node (lf 10134610055) (lf 1134993975838007326) (lf 10134610055) (lf 10134610055)) (node (lf 1433647) (lf 8265006135112823734324) (lf 1433647) (lf 1433647)) (node (lf 16309199059) (lf 134151559610406) (lf 16309199059) (lf 16309199059)) (lf 13577380161132188991536)) (node (node (lf 1204243) (lf 138546787237955) (lf 1204243) (lf 1204243)) (node (lf 30239992635415) (lf 117661435084876) (lf 30239992635415) (lf 30239992635415)) (node (lf 1549287205854937160) (lf 130856380121176) (lf 1549287205854937160) (lf 1549287205854937160)) (lf 135255903944894)) (node (node (lf 1302683) (lf 8855392004271011168284) (lf 1302683) (lf 1302683)) (node (lf 16980091061) (lf 6125057697579801018376) (lf 16980091061) (lf 16980091061)) (lf 141302345490649) (lf 3506491)) (node (node (lf 6715398561535624495238) (lf 8855446054063609479208) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 963880284776317062) (lf 108861181181966) (lf 963880284776317062) (lf 963880284776317062)) (lf 1908841) (lf 3375473)))) (node (node (node (node (lf 1204357) (lf 3383707) (lf 1204357) (lf 1204357)) (node (lf 57728185999397) (lf 7822284272944942678060) (lf 57728185999397) (lf 57728185999397)) (node (lf 119310502109321) (lf 101165136543766) (lf 119310502109321) (lf 119310502109321)) (lf 1941613)) (node (node (lf 11476770955) (lf 819750800632234030) (lf 11476770955) (lf 11476770955)) (node (lf 3288719405) (lf 138550545711156) (lf 3288719405) (lf 3288719405)) (node (lf 119311307415701) (lf 14496235568) (lf 119311307415701) (lf 119311307415701)) (lf 139104664576213)) (node (node (lf 14295474325) (lf 16912449603) (lf 14295474325) (lf 14295474325)) (node (lf 1405158271937331240) (lf 138554572243056) (lf 1405158271937331240) (lf 1405158271937331240)) (lf 1827027) (lf 3416479)) (node (node (lf 999903581552459918) (lf 8264925058224903012382) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1564831) (lf 1098953083654111240) (lf 1564831) (lf 1564831)) (lf 1990891) (lf 3457357))) (node (node (node (lf 2483134469) (lf 10940022812) (lf 2483134469) (lf 2483134469)) (node (lf 8560118005452542083208) (lf 123156845821996) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 59928551661581) (lf 101166076067876) (lf 59928551661581) (lf 59928551661581)) (lf 139104127590605)) (node (node (lf 774704907278172292) (lf 918839882200670272) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 3691421747) (lf 918839882334961728) (lf 3691421747) (lf 3691421747)) (node (lf 65426915254295) (lf 127555697705016) (lf 65426915254295) (lf 65426915254295)) (lf 1684411688424226870)) (node (node (lf 10671546503) (lf 94568469331996) (lf 10671546503) (lf 10671546503)) (node (lf 417819) (lf 91269867372582) (lf 417819) (lf 417819)) (lf 15101305045) (lf 3178789)) (node (node (lf 1400995) (lf 109961766567966) (lf 1400995) (lf 1400995)) (node (lf 614467) (lf 140746616209416) (lf 614467) (lf 614467)) (lf 15638241477) (lf 3490135))) (node (node (node (lf 1105927) (lf 918821190502998046) (lf 1105927) (lf 1105927)) (node (lf 90673421238059478307651620) (lf 8265096203806836424750) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8707854107422429315212) (lf 11140464678) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16040943791)) (node (node (lf 95668115988618) (lf 954875276826345539) (lf 95668115988618) (lf 95668115988618)) (node (lf 101716973625493) (lf 9298167925027583557696) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076798002144061571270) (lf 140750642741316) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1153060609204256988)) (node (node (lf 14563844233) (lf 8265006121918684200988) (lf 14563844233) (lf 14563844233)) (node (lf 8389140541) (lf 15570526312) (lf 8389140541) (lf 8389140541)) (lf 6376054815) (lf 3391797)) (node (node (lf 8412526037914533249156) (lf 8264925063722461151272) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8412670172896167502018) (lf 134149814779916) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 7986798631) (lf 3490145))) (node (node (node (lf 13355901063) (lf 1080956280485314600) (lf 13355901063) (lf 13355901063)) (node (lf 61026049777679) (lf 109963242962996) (lf 61026049777679) (lf 61026049777679)) (node (lf 1744981) (lf 9445777892120896274470) (lf 1744981) (lf 1744981)) (lf 141303419347177)) (node (node (lf 12013723795) (lf 14227767363) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730989123407855638) (lf 138552156323916) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311441764553) (lf 130857453863016) (lf 119311441764553) (lf 119311441764553)) (lf 70926889394241)) (node (node (lf 1946329101) (lf 117658213859356) (lf 1946329101) (lf 1946329101)) (node (lf 9298023808193998979228) (lf 7969732104954111623176) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 1153045214564942040) (lf 3408193)) (node (node (lf 8486322024707295297670) (lf 7084333445201925619756) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1646665) (lf 134149948997646) (lf 1646665) (lf 1646665)) (lf 13282128667113555558440) (lf 3277173)))) (node (node (node (node (lf 1204359) (lf 878296495806578716) (lf 1204359) (lf 1204359)) (node (lf 57727649128457) (lf 105564659515436) (lf 57727649128457) (lf 57727649128457)) (node (lf 972888033719779464) (lf 6789149506826970382372) (lf 972888033719779464) (lf 972888033719779464)) (lf 68726792233005)) (node (node (lf 7453250302387237781643) (lf 11678277678) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 62126769446959) (lf 112162400469046) (lf 62126769446959) (lf 62126769446959)) (node (lf 134704470204565) (lf 16375513136) (lf 134704470204565) (lf 134704470204565)) (lf 139104664461493)) (node (node (lf 99516339626117) (lf 7822131141761518780444) (lf 99516339626117) (lf 99516339626117)) (node (lf 12416639145) (lf 10402988040) (lf 12416639145) (lf 12416639145)) (lf 1728667) (lf 3547567)) (node (node (lf 6509813789) (lf 7527082316872943042590) (lf 6509813789) (lf 6509813789)) (node (lf 70922862534705) (lf 7305793433487435923464) (lf 70922862534705) (lf 70922862534705)) (lf 1990819) (lf 3440975))) (node (node (node (lf 4630814725) (lf 1135014318951071772) (lf 4630814725) (lf 4630814725)) (node (lf 3154485291) (lf 8264952088618760306734) (lf 3154485291) (lf 3154485291)) (node (lf 12249124504285601153036) (lf 118758262374436) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 9298240007368016167116)) (node (node (lf 7527046286980775231620) (lf 963875879145463872) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 12282388627) (lf 112163071557696) (lf 12282388627) (lf 12282388627)) (node (lf 103367511432038939215151126) (lf 135252279214136) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 16577781943)) (node (node (lf 14429642887) (lf 95667980976156) (lf 14429642887) (lf 14429642887)) (node (lf 1548459) (lf 1269808) (lf 1548459) (lf 1548459)) (lf 14832804045) (lf 3309861)) (node (node (lf 88255274414894044227608610) (lf 10603839518) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1663171) (lf 78074720927756) (lf 1663171) (lf 1663171)) (lf 15906676901) (lf 3293529))) (node (node (node (lf 4764852231) (lf 963857187447791646) (lf 4764852231) (lf 4764852231)) (node (lf 95119232770189) (lf 8855446057362144362542) (lf 95119232770189) (lf 95119232770189)) (node (lf 12322848423038629232654) (lf 101166210285606) (lf 12322848423038629232654) (lf 12322848423038629232654)) (lf 62129856946281)) (node (node (lf 3288457229) (lf 13690830915) (lf 3288457229) (lf 3288457229)) (node (lf 9002857885867424759956) (lf 13422411848) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9076798002144061472918) (lf 129755660517446) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 1139544861982818492)) (node (node (lf 118757323341960) (lf 7822338307344378200092) (lf 118757323341960) (lf 118757323341960)) (node (lf 8389107757) (lf 1044953871208480856) (lf 8389107757) (lf 8389107757)) (lf 15101321375) (lf 3408183)) (node (node (lf 88858040197222780681601030) (lf 8264961092519480180776) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8412670172895966150788) (lf 90169483231246) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 15638257863) (lf 3178857))) (node (node (node (lf 9740205152082650513412) (lf 864785697394393132) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 96218744414351) (lf 112162266251316) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327135043605) (lf 972878680487821360) (lf 64327135043605) (lf 64327135043605)) (lf 7986913395)) (node (node (lf 1220629) (lf 1135024762163740739) (lf 1220629) (lf 1220629)) (node (lf 135801968418967) (lf 1135030259721961550) (lf 135801968418967) (lf 135801968418967)) (node (lf 15101272277) (lf 135255768875116) (lf 15101272277) (lf 15101272277)) (lf 17249050817)) (node (node (lf 103914386137229) (lf 131951865233436) (lf 103914386137229) (lf 103914386137229)) (node (lf 4228309039) (lf 747672308155727880) (lf 4228309039) (lf 4228309039)) (lf 942181) (lf 3178821)) (node (node (lf 22542605918217) (lf 8855220876281263800364) (lf 22542605918217) (lf 22542605918217)) (node (lf 57730333745223) (lf 9932505108) (lf 57730333745223) (lf 57730333745223)) (lf 132506789159081) (lf 3309943)))) (node (node (node (node (lf 1335435) (lf 918820090991370268) (lf 1335435) (lf 1335435)) (node (lf 128105521160359) (lf 112161729380396) (lf 128105521160359) (lf 128105521160359)) (node (lf 1044953874296242312) (lf 9002758795676143108132) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 139104127639757)) (node (node (lf 5167751181) (lf 98961281540148) (lf 5167751181) (lf 5167751181)) (node (lf 62125695672361) (lf 12214452278) (lf 62125695672361) (lf 62125695672361)) (node (lf 9002984002601856041108) (lf 1098997064119550000) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 1135041812513849524)) (node (node (lf 47832447049751) (lf 7379454319987958022172) (lf 47832447049751) (lf 47832447049751)) (node (lf 864792845495992488) (lf 828747553117241358) (lf 864792845495992488) (lf 864792845495992488)) (lf 6510321741) (lf 3277077)) (node (node (lf 532509) (lf 98966650126366) (lf 532509) (lf 532509)) (node (lf 141300197728441) (lf 108860778528776) (lf 141300197728441) (lf 141300197728441)) (lf 7852597349) (lf 3375445))) (node (node (node (lf 13221568645) (lf 783715955963707422) (lf 13221568645) (lf 13221568645)) (node (lf 15772016811) (lf 8265006131814288850990) (lf 15772016811) (lf 15772016811)) (node (lf 130305886871693) (lf 134151425392676) (lf 130305886871693) (lf 130305886871693)) (lf 9298226494919463764140)) (node (node (lf 5301854223) (lf 12886237248) (lf 5301854223) (lf 5301854223)) (node (lf 31339638464533) (lf 1008911876090347584) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311441748167) (lf 8560181070686570725444) (lf 119311441748167) (lf 119311441748167)) (lf 2072701)) (node (node (lf 7896026205551422750854) (lf 8855247889082935050268) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1564827) (lf 13154607172) (lf 1564827) (lf 1564827)) (lf 14832738461) (lf 3309863)) (node (node (lf 95119098552453) (lf 117658348077086) (lf 95119098552453) (lf 95119098552453)) (node (lf 97926681115941660810297348) (lf 747674507178983436) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 7449944167) (lf 3440987))) (node (node (node (lf 9597689991) (lf 1080953531370700830) (lf 9597689991) (lf 9597689991)) (node (lf 1062944631225090188) (lf 138550143057966) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 100949364644899552838074382) (lf 118758396592166) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 62129722695729)) (node (node (lf 106505) (lf 117653516173379) (lf 106505) (lf 106505)) (node (lf 1499191) (lf 138551887888456) (lf 1499191) (lf 1499191)) (node (lf 48934106603593) (lf 140750776959046) (lf 48934106603593) (lf 48934106603593)) (lf 140753999085790)) (node (node (lf 118759605043336) (lf 9298077833243826683932) (lf 118759605043336) (lf 118759605043336)) (node (lf 12953559197) (lf 78074452492296) (lf 12953559197) (lf 12953559197)) (lf 1843297) (lf 3178809)) (node (node (lf 100617059377319) (lf 109962437656616) (lf 100617059377319) (lf 100617059377319)) (node (lf 98531217821732469624815622) (lf 972855590743572494) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16040911015) (lf 3342697))) (node (node (node (lf 13490004101) (lf 963864884029186092) (lf 13490004101) (lf 13490004101)) (node (lf 855780147877691534) (lf 8265096207105371308084) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 102762974726246480931749908) (lf 1153022668266995760) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 16577880275)) (node (node (lf 10182981046450943836164) (lf 15033983072) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 9076626847213796245654) (lf 131955623329876) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 778333) (lf 140753863966836) (lf 778333) (lf 778333)) (lf 141304224686273)) (node (node (lf 990895282651873420) (lf 6420241643651337650206) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12953575599) (lf 8560036922513145774088) (lf 12953575599) (lf 12953575599)) (lf 1925349) (lf 3162439)) (node (node (lf 57727649128487) (lf 7822230229749414133804) (lf 57727649128487) (lf 57727649128487)) (node (lf 48933166948361) (lf 127553281785876) (lf 48933166948361) (lf 48933166948361)) (lf 1080992019110232232) (lf 3219847))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3473789) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26940786647049) (lf 8264961094718503436332) (lf 26940786647049) (lf 26940786647049)) (node (lf 119310502125705) (lf 10066722838) (lf 119310502125705) (lf 119310502125705)) (lf 16040943819)) (node (node (lf 2885804043) (lf 1135001672419401772) (lf 2885804043) (lf 2885804043)) (node (lf 8781505959233624260750) (lf 9298167918430513791028) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 121510599237829) (lf 1044943972181000240) (lf 121510599237829) (lf 121510599237829)) (lf 68727329169461)) (node (node (lf 117108525670547) (lf 16107044931) (lf 117108525670547) (lf 117108525670547)) (node (lf 35737953558569) (lf 131956428636256) (lf 35737953558569) (lf 35737953558569)) (lf 1810643) (lf 3187075)) (node (node (lf 855771350710796430) (lf 94568603549726) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1564855) (lf 9127198728) (lf 1564855) (lf 1564855)) (lf 1990887) (lf 3375437))) (node (node (node (lf 1409359877) (lf 1008913529384468508) (lf 1409359877) (lf 1409359877)) (node (lf 828755251310133384) (lf 8265105209906579554348) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1053954476615417994) (lf 1044925280483147812) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 139104396091597)) (node (node (lf 112710479093893) (lf 1135006070465912884) (lf 112710479093893) (lf 112710479093893)) (node (lf 7583834161) (lf 7527172407557188288576) (lf 7583834161) (lf 7583834161)) (node (lf 52232775720983) (lf 107764488110136) (lf 52232775720983) (lf 52232775720983)) (lf 1684411689229664310)) (node (node (lf 10671546515) (lf 7822194192156302082076) (lf 10671546515) (lf 10671546515)) (node (lf 516147) (lf 11007123492) (lf 516147) (lf 516147)) (lf 6241820701) (lf 3490077)) (node (node (lf 319523) (lf 7822284265248361283614) (lf 319523) (lf 319523)) (node (lf 140750441906360) (lf 130851011411976) (lf 140750441906360) (lf 140750441906360)) (lf 6778560549) (lf 3408215))) (node (node (node (lf 13221666949) (lf 864780749256523806) (lf 13221666949) (lf 13221666949)) (node (lf 59926672416805) (lf 9298077843139431333934) (lf 59926672416805) (lf 59926672416805)) (node (lf 990904631520952460) (lf 9003074047650059616292) (lf 990904631520952460) (lf 990904631520952460)) (lf 16175194347)) (node (node (lf 783713206178758790) (lf 13422362691) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 93091568025198314593337364) (lf 117660629778496) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 135804250415255) (lf 130855037943876) (lf 135804250415255) (lf 135804250415255)) (lf 114852565098911132447113276)) (node (node (lf 14563860617) (lf 7379562406379015110684) (lf 14563860617) (lf 14563860617)) (node (lf 1548349) (lf 13288824902) (lf 1548349) (lf 1548349)) (lf 6510338127) (lf 3506479)) (node (node (lf 6641602578041397330052) (lf 8264916056523206393896) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 125907571875973) (lf 108861046964236) (lf 125907571875973) (lf 125907571875973)) (lf 7449927751) (lf 3375457))) (node (node (node (lf 11208351879) (lf 774711505823563816) (lf 11208351879) (lf 11208351879)) (node (lf 26941189316623) (lf 8855301945472603127860) (lf 26941189316623) (lf 26941189316623)) (node (lf 14295916691) (lf 135251071254566) (lf 14295916691) (lf 14295916691)) (lf 132507192107241)) (node (node (lf 1543675923) (lf 1008922871206674499) (lf 1543675923) (lf 1543675923)) (node (lf 34638307581975) (lf 8855446073854818779212) (lf 34638307581975) (lf 34638307581975)) (node (lf 1549291054346977352) (lf 134154915053656) (lf 1549291054346977352) (lf 1549291054346977352)) (lf 2105473)) (node (node (lf 1269907) (lf 116558702215196) (lf 1269907) (lf 1269907)) (node (lf 12684992669) (lf 738665108900970504) (lf 12684992669) (lf 12684992669)) (lf 141302345474265) (lf 3522875)) (node (node (lf 8486322024707362447522) (lf 123156577386536) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1035937878814244998) (lf 118756785979406) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 62129453998121) (lf 3408241)))) (node (node (node (node (lf 1335429) (lf 878288799225069596) (lf 1335429) (lf 1335429)) (node (lf 57727112224777) (lf 7896071249239915102252) (lf 57727112224777) (lf 57727112224777)) (node (lf 128106595131529) (lf 108861718052886) (lf 128106595131529) (lf 128106595131529)) (lf 68727060930637)) (node (node (lf 13624254603) (lf 864786796906020910) (lf 13624254603) (lf 13624254603)) (node (lf 62125695688749) (lf 8265006136212335362102) (lf 62125695688749) (lf 62125695688749)) (node (lf 134704738771093) (lf 15570108464) (lf 134704738771093) (lf 134704738771093)) (lf 139104664576181)) (node (node (lf 12147925125) (lf 6641539521041959993372) (lf 12147925125) (lf 12147925125)) (node (lf 1405158271937314856) (lf 738675560167014408) (lf 1405158271937314856) (lf 1405158271937314856)) (lf 1827019) (lf 3449251)) (node (node (lf 8191210140077751713934) (lf 8855220868584682405918) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1581121) (lf 1152996279987863560) (lf 1581121) (lf 1581121)) (lf 1925315) (lf 3490125))) (node (node (node (lf 4630618117) (lf 10469531676) (lf 4630618117) (lf 4630618117)) (node (lf 1044936279962468488) (lf 9298167914032467279916) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 12249124504285601153092) (lf 8560118002699601379364) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 139104127590573)) (node (node (lf 918820095354028164) (lf 105558351306816) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 12282405043) (lf 7822338327135587500096) (lf 12282405043) (lf 12282405043)) (node (lf 65426780905495) (lf 129754720993336) (lf 65426780905495) (lf 65426780905495)) (lf 13798700558169410289718)) (node (node (lf 12282224791) (lf 7822203199355556839452) (lf 12282224791) (lf 12282224791)) (node (lf 94905178124558540946620442) (lf 11141341222) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 15101305037) (lf 3195173)) (node (node (lf 1466531) (lf 112160789856286) (lf 1466531) (lf 1466531)) (node (lf 680003) (lf 8560262102494514708488) (lf 680003) (lf 680003)) (lf 15638241445) (lf 3178841))) (node (node (node (lf 2617319431) (lf 86866653634590) (lf 2617319431) (lf 2617319431)) (node (lf 90673421184014633310388236) (lf 116559910174766) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1062970472097415308) (lf 1044926379994775590) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 16040911023)) (node (node (lf 95668115988614) (lf 1008918473160097859) (lf 95668115988614) (lf 95668115988614)) (node (lf 134702591025317) (lf 131954281152576) (lf 134702591025317) (lf 134702591025317)) (node (lf 8191327264458147414166) (lf 8560262135479863541828) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 1153060609204256956)) (node (node (lf 14564139157) (lf 105563585773596) (lf 14564139157) (lf 14564139157)) (node (lf 4094074925) (lf 15838961772) (lf 4094074925) (lf 4094074925)) (lf 6375989279) (lf 3424565)) (node (node (lf 8412526040113556504708) (lf 8264952085320225423400) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7822338331541218279556) (lf 140746884644876) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 6912794663) (lf 3514795))) (node (node (node (lf 13356032135) (lf 11275624488) (lf 13356032135) (lf 13356032135)) (node (lf 91276186993368266130636814) (lf 7822338320538517733428) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 64327403610181) (lf 882806686598234160) (lf 64327403610181) (lf 64327403610181)) (lf 132507124990184)) (node (node (lf 14161207443) (lf 1135023662652096579) (lf 14161207443) (lf 14161207443)) (node (lf 101717107957911) (lf 14227767374) (lf 101717107957911) (lf 101717107957911)) (node (lf 14564384981) (lf 134155988795496) (lf 14564384981) (lf 14564384981)) (lf 70926084087873)) (node (node (lf 4093878293) (lf 8855446047466539712540) (lf 4093878293) (lf 4093878293)) (node (lf 4362592311) (lf 8560027915313891016712) (lf 4362592311) (lf 4362592311)) (lf 140752589668572) (lf 3440961)) (node (node (lf 1384489) (lf 783720898397323308) (lf 1384489) (lf 1384489)) (node (lf 48933166964805) (lf 140747018862606) (lf 48933166964805) (lf 48933166964805)) (lf 13282160193960348811304) (lf 3162487)))) (node (node (node (node (lf 1335431) (lf 783715955829489692) (lf 1335431) (lf 1335431)) (node (lf 57728185999369) (lf 7822338316140471222316) (lf 57728185999369) (lf 57728185999369)) (node (lf 1044945627757707400) (lf 91270471270436) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 110016382146554406048989228)) (node (node (lf 1155085) (lf 1135002774548742190) (lf 1155085) (lf 1155085)) (node (lf 7583703087) (lf 9298077847537477845046) (lf 7583703087) (lf 7583703087)) (node (lf 9003002018649834406084) (lf 16509747248) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 139104664330421)) (node (node (lf 117108525670533) (lf 8264852999531353325596) (lf 117108525670533) (lf 117108525670533)) (node (lf 12953526453) (lf 10403020812) (lf 12953526453) (lf 12953526453)) (lf 999920077649821850) (lf 3383707)) (node (node (lf 532511) (lf 810734799580200990) (lf 532511) (lf 532511)) (node (lf 8657575993) (lf 107761266884616) (lf 8657575993) (lf 8657575993)) (lf 8929278100447367282850) (lf 3457359))) (node (node (node (lf 9463472261) (lf 756694358199435294) (lf 9463472261) (lf 9463472261)) (node (lf 11745468587) (lf 98967723868206) (lf 11745468587) (lf 11745468587)) (node (lf 12249124504285601103884) (lf 127554355527716) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 9298240007368016167084)) (node (node (lf 918828892453707908) (lf 1008911880586788928) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 16308953267) (lf 9298077853035035983936) (lf 16308953267) (lf 16308953267)) (node (lf 103367511405016791359471638) (lf 140749837434936) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 16577650871)) (node (node (lf 14429905047) (lf 7084360458003596869660) (lf 14429905047) (lf 14429905047)) (node (lf 1548443) (lf 127553751547952) (lf 1548443) (lf 1548443)) (lf 16980353237) (lf 3162407)) (node (node (lf 88255274378863047984037892) (lf 7896161313535881281566) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1728707) (lf 738667307924226060) (lf 1728707) (lf 1728707)) (lf 16443547845) (lf 3342681))) (node (node (node (lf 2617434119) (lf 1008895937332641822) (lf 2617434119) (lf 2617434119)) (node (lf 130303739076749) (lf 123156980039726) (lf 130303739076749) (lf 130303739076749)) (node (lf 12322920480632667160590) (lf 8560118003799113007142) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 62129856946225)) (node (node (lf 122889) (lf 1135019264605519939) (lf 122889) (lf 122889)) (node (lf 9002839869819446395028) (lf 116561655005256) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9076798001593970114710) (lf 130855172161606) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 17249001711)) (node (node (lf 118759605059732) (lf 7896125283639350624284) (lf 118759605059732) (lf 118759605059732)) (node (lf 8389107741) (lf 1099005862830047336) (lf 8389107741) (lf 8389107741)) (lf 1827031) (lf 3424567)) (node (node (lf 88859811084653856798556166) (lf 7379562412976084877352) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1630279) (lf 91268994875406) (lf 1630279) (lf 1630279)) (lf 15638257831) (lf 3211625))) (node (node (node (lf 11342520455) (lf 864785690951942188) (lf 11342520455) (lf 11342520455)) (node (lf 131403384971407) (lf 9298077846437966217268) (lf 131403384971407) (lf 131403384971407)) (node (lf 102762974726248130400632900) (lf 1044936275599491120) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16577896691)) (node (node (lf 46732801122323) (lf 1080987068958376032) (lf 46732801122323) (lf 46732801122323)) (node (lf 135801968320663) (lf 16912449614) (lf 135801968320663) (lf 135801968320663)) (node (lf 14564368585) (lf 140753327095916) (lf 14564368585) (lf 14564368585)) (lf 17248952545)) (node (node (lf 846763051944411276) (lf 138548935098396) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4228309023) (lf 6789149491433807593480) (lf 4228309023) (lf 4228309023)) (lf 942183) (lf 3195205)) (node (node (lf 57727112241189) (lf 95669054717996) (lf 57727112241189) (lf 57727112241189)) (node (lf 48933166964745) (lf 1153002877057630228) (lf 48933166964745) (lf 48933166964745)) (lf 1080992019110461640) (lf 3342711)))) (node (node (node (node (lf 1597579) (lf 918841536836894748) (lf 1597579) (lf 1597579)) (node (lf 128104447402121) (lf 9298077842039919706156) (lf 128104447402121) (lf 128104447402121)) (node (lf 1663051) (lf 9445480653445977653284) (lf 1663051) (lf 1663051)) (lf 139104127639725)) (node (node (lf 42334217805837) (lf 963869282075697204) (lf 42334217805837) (lf 42334217805837)) (node (lf 4362477613) (lf 116560447045686) (lf 4362477613) (lf 4362477613)) (node (lf 9003002017000365523092) (lf 1153040260453302320) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1103514964915290292)) (node (node (lf 10256632915856606773254) (lf 8264898035527627112476) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 516157) (lf 882786895388696596) (lf 516157) (lf 516157)) (lf 8389402717) (lf 3162391)) (node (node (lf 794653) (lf 9297969747952281223198) (lf 794653) (lf 794653)) (node (lf 106115624304824) (lf 7969885227341442498568) (lf 106115624304824) (lf 106115624304824)) (lf 7047258181) (lf 3391829))) (node (node (node (lf 10000375941) (lf 878297595452440606) (lf 10000375941) (lf 10000375941)) (node (lf 8633859947400709554314) (lf 8855301942174068244526) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 130306960629957) (lf 135250937036836) (lf 130306960629957) (lf 130306960629957)) (lf 9298240007367613317292)) (node (node (lf 5301985295) (lf 12885450816) (lf 5301985295) (lf 5301985295)) (node (lf 64325255864357) (lf 12885540928) (lf 64325255864357) (lf 64325255864357)) (node (lf 119311441748119) (lf 9445624786226239815748) (lf 119311441748119) (lf 119311441748119)) (lf 70926889558125)) (node (node (lf 10134659209) (lf 98966515908636) (lf 10134659209) (lf 10134659209)) (node (lf 1466539) (lf 13154345028) (lf 1466539) (lf 1466539)) (lf 16980353181) (lf 3326247)) (node (node (lf 125905692598437) (lf 123155906297886) (lf 125905692598437) (lf 125905692598437)) (node (lf 97926681115943859833552900) (lf 828739301008605196) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 7986815079) (lf 3473755))) (node (node (node (lf 10134560903) (lf 10940039198) (lf 10134560903) (lf 10134560903)) (node (lf 1062952877763674252) (lf 8264961099116549947444) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1728595) (lf 127554489745446) (lf 1728595) (lf 1728595)) (lf 70926084186161)) (node (node (lf 3288440841) (lf 123151745400899) (lf 3288440841) (lf 3288440841)) (node (lf 31339772698647) (lf 8855392030659290234956) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332287348809) (lf 8560262136579375169606) (lf 53332287348809) (lf 53332287348809)) (lf 140753999085758)) (node (node (lf 237595) (lf 954848888547295260) (lf 237595) (lf 237595)) (node (lf 16980123837) (lf 9002650693891923230728) (lf 16980123837) (lf 16980123837)) (lf 6510338137) (lf 3211577)) (node (node (lf 127005338443943) (lf 8265060171711282511912) (lf 127005338443943) (lf 127005338443943)) (node (lf 98531217821735768159698950) (lf 1098956382188994574) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 16577781959) (lf 3244397))) (node (node (node (lf 110512261111941) (lf 1008900880973979692) (lf 110512261111941) (lf 110512261111941)) (node (lf 1071961176664260774) (lf 116560312827956) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 119311307530437) (lf 13153894448) (lf 119311307530437) (lf 119311307530437)) (lf 16577880243)) (node (node (lf 10182981059645083369476) (lf 1135030262339436640) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 9076653869361651826838) (lf 138552693194836) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 761931) (lf 141304224555201)) (node (node (lf 8117414155484147122316) (lf 6641602572536254922782) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953575583) (lf 9002758780282980319240) (lf 12953575583) (lf 12953575583)) (lf 1990885) (lf 3211591)) (node (node (lf 31338833174537) (lf 8264952087519248678956) (lf 31338833174537) (lf 31338833174537)) (node (lf 57729259970569) (lf 129752305074196) (lf 57729259970569) (lf 57729259970569)) (lf 1080992018976014504) (lf 3375485))))))
set_option maxRecDepth 524288 in
private def p20981 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x110622183d08877110421d85169c6b11d461e4e3382da254a1f5c4a307d538c60d581ea8fdf1fec3f74e2f8b5a17ea716c1a7009e370e2e68dc29c570bc40f54e298c061942713c3930619389633b86c90d311ab61348c248d53132c6004577847a0d12246c6ad0aee1aa2015c1a70b9e0762013c30d07263092012c0250056009c5f88c31091a0ec42d6840b07a5388e13d8c3a9c430eac2e584a907b9387e1c6855b1b1936fe0d38dbe9b2f0b7c1608d971c0538763e2873c9c3705440a58c3517e212ac0738e0e9c33143c222459b8b3617b270bc0e31849385613481d69b5b1b2c1a244d58766100c6d644d389a6143426a4e1380de355a708c4ef08c61342706c6770b6e165a6fbc471077936be7068df70245122e2db848b1b5d34661d88d189c1f0eac1ee81211bef37dc3c04e0d8b9612bc1ee42ff8bbe018c1f442fd85fa0ce417f4e0b806e375a704c05103060482703c5ab0bf5381634c82b30c7d380e0d38dfc9c030e046844dff898a0fa26fec5c300ae07621f1c3b307c537ee0d380e705be07640918df98e7637de3f0872085b701a41f342d785b60ccc16b47a580de1e926fac1310ab213426f9c10d0a72126a350c4c307c51a760d48041038d18fe350857f0d3918ee31f857d0c7537c635d8529013a364430a82511bdf201c3a0c7eb0e8137b62a9856a9bd717042f64dbf8e6e1df40eb80bf1b7d37a62dd81ce890b121428b470d85421c326f3c08b0159379633b869a9bc719dc2db869a9bc30e0c17c4ddf8f12200c3c94ddd813a25626e6cdcd176a03845ed4ddb8116032a6ecc08b018d375e04580b09bab022c01146559922324c32a8c8e83db17840f64d4f86fa353a2b9c3b10a5a14bc1ea45718ae614142b84767865e1dcc3b347578ff21d5a0bec16302f9374e2aa856a9ba3068c6e7c19f129d373606d80d31781372e04580ae9b9305a40b180ae8d0711943414dc7811603226e2c1ad0472008a6e1c2e103b137061be839e9b7f173c1d583da9b7b021406547ed8fc21fb238cc2af068912fe067871881df03bc25f846a9b7717ac0eb80cf0fa936e63fd874a9b6f1df43fd87189b6b005400d80c89b6711dc6d8c8050f431fe43d04d118d7634426d7c3b1081a36b601e83d29b5717442fc4da986e20e626d3c34d0d810eee1d483ba9b4b1fec3be41b7834a06da360c6bb0d81368e06e80e31781368613e86509b3f1aec1a886c09b3b17442fb4d9b8ca208dc1a246798cf2145a6ccc59f07f617b26cbc30b0e6e1fec3ae4d95826215640c740b78ab60e3437140b38166002c05b4d1d870a34726c9c6930d1a165a6c8c3550c2a1b126c6c165031513fe1c085530df61b842ec835f0a621b4c30183a6886f154c6c64433886613fc21b4d8f8a52183c6884d8d8df6362e1c086e29b1314ec36943a78da21b4c33b85b10b2d08860d4803b0b720b3c11081cc874b0e9c19883a49b0f011c1e74d858c0e109a6c1c06d0766132c6c0c5df07d535fe2d683cc8b7b196c2de85ee9afb120c24885169af7175c0f5470b85ee359a32cc5bd0cb217ba383c75d0ec21c1c38587ef0fb21aac2ba85ec890f11fc24385169adb0adc1a24a1d8a6a112a3afc72f0ebd000e1b28369039d000600180011ada0c2a4adca1d12b602744964d798fc21d826bbc3b1035201240114d7588c6145a6b6c0ff1ada1d7a6b9c46d09c935c62d9843f07a935be11b82589adb1ff438d4d6b8b7601241e84d698f8a1dea397c7fd0e5d359e33b86b89acb17546ae409582d202526b1c093019135861608a7e9abf0ecc1f24d5d87660f9a6adc5db0bc609fa6abc3b31aad35660f685dd0bc21b926abc5e307cd35562f081ea9aa706ac0f64d058a66341208bc36702f5041e08b8107004504160828111004535462c6869a9a9f08dc141417b8a7205ea6a6c5350931352e1d983ea9a930ecc2f183ea9a8b058c6a24d4786ba0e8a6a1c35f07451fc629c810d09411f7e0b18d428f2320343c847ad8fc21c723d4c7f10fbd1d4633b86988e2b1c543a847a58bc607aa3cbc80d0f491c4638887968e1f1c3c3d4475b8f5a1f3c3ad4d3b82c634ea6a2c53d1a870d740be4d418ef61f1439a4d3f86b634a2683c53d1a0d34ee29f8d3a9a7b1ddc3fe87d69a770dac0be4d398c0618da69bc74f0ff2201269ac23704fd34ce2e985f68fd308dc31881bf04b517fe2d5869b0b0e17da2fec5fd0af617fa3f3c7110fd10d4e1a987e69a630d6c1cf4d2f86360e7a684c3171a1134b6053817c9a5706b40d783449a5308dc12f4d1f86de347a38bc71707310636062818c8e9b200c3a64d27876a0edc28b4d0f88c212d2332cd0f0cc9200630882508fcf14ac30886c48fcb08dc1b083448e2f34343b6470d8d760d5430886630fca1f9c38b870d0f22200436284fd1a1534961b18d2382163402690cbbf01ba2e0a68fc2ad05d934760b2812f0315346e2d585f69a3316dc1e94d178e5a033e3fd8736819b033400980ce8ee31c543b847498e2a1d223a2c7eb0e89345613987e50e8720343a140e981d2008a689c1650319344633186c51a1f1f9c686c80310011cae406872a9a1713fc22c4d0986b20e7a683c163015634161b3817c8e4f151c2a489b48e271c4c3934a1d8132026c50e417b82c604340bd4d038b1a16140b2818b026204bc35c4d0182c605ea67fc08102b9) (ReplayFast.packedGroup 6 0xef61d483bc83b3069c0ec4d61834e170c72649d38086274a61bc643187617647144b6b80d606ac17b81ec93a70ec401285c11bd6166c2cc8e4b187116f62de87d90fc21d8471348b389560f723f1c1a71c291ab60348d4a8cc316746f546458bc238aa01cc03901cb0094330865b18821b5c61d40398bde009661b80390baa0ecc01283ed1c2e03945b544cb87da3572228c06d1bfd0f7e1d9806d09960fa2091c3b301cb018c1f340398072013461983ab186e385c5b5805f00c201746008c1717aa069c2e781230ba2174c61d8c3f04da114425782e901c9048e70b8b6b024630dc0128c33044a38bc61883ef02a230d2091ce1716d630b4612803900c2305c02f8c011ac230ca072c1db1c3a0f7a01ccc33004a30dc01c8645186a0fdc1f780e516d630c460b82251c5e069c02d85cf0ba2174c0a2814b187630fc6008bf10952039c17481230e421f8439d86ad03b519160a887848b4309242d0842d0c2d00e66198d7b004a30d41fb8b6b0072305c6168c251ac2300409f8c2d0072305c61b8c2503f2016c32285d3187e0b844e98dc28c8b3094322874b81b62f52322c02507da30dc61a83ef186216b42fb8653185a00e460b83f716d60ec401e83d307a230946b08c0103f214d41c980e11772110461c8645187619ac6208571074a158456546458116173c02d81a704d218040eb873f0e6e1da43fd87e30e96191415483d90482371c0568131024e34041ae88b3004535860fc805b1ac135ee6198e1716d6051c6bd4dd58dee36be2a9856e9af700e460b8c2d184a07e402d8c011ac30b7c17989d38e6e1fec3ae8e268073039401c8c349327051c60040e5804a30dc1fb83ef16d639446184039804a30dc61280e500711d8e35f8ad0807300e461b85d7035600941f68e3716d6087c2fe81e903d6381c1c18c3d18022f546128c2d164e05340c38bf105ae060c1c982c113261c6e37c83a481cb03942d68c3107e6051c5b540e5986e00941f685d70bf6087c0724275901a1d8c1974039984a30dc2eb81ab185a00941f680e5043e39442fd81e91c0e30c42d48275187a30e44e98039006e2fc416b8bb904ba1c6c160842d049227ec4fe8535089d274e01283ed010503960718b6a804b0394012806316d601a471b402581ca30dc61980250f0a018460b805d00be01345ea8c010b9e3972438c3810df20e8a3c2ce1716d51c6e2d685ab1c6a30c2012c02500c2017c03c8077182e30b460082df13a5171e1c782bb061d009601280651c6e2daa271c58d0ca100965b58c33004a300225fc4af05c636ba012c15b185a013401284e3182e07fc03a84bf05e5138e0338e3685e70b7c01540e5986e385c5b58d7b186e385c5b580e5044a05140a884e30106103c17944e39c2e2dac61b80e5028a054401e82f389c630c2092c0e11771039661987850822103c040807d01ca04fc61a8c3117e2049460b85cf00b611c42e384a905e6174c61f45c787560f743be87fb0f5e1392179cc2d186a30c45f88125182e128c2548c3f0b8e19dc35c812905e630922e3cc3518622fc42388c2d187a0b5c24e8d608943278472d892285e707e407080db10e221bc5dc8dd517a904961d581ab0bae07ac16e82f7187e172c254877e81cb30b46198785010230042508411186a12ac02c840f186201f41d5871b17e2039460b85cf07ba1df43c087fb0fc21ebc390812502eb066427340e5980230cc61a84ab0356175c0f481eb070638f426982f3184a06ac02c8c2d164e038406d839317722f54045827504f60d1461d81750b8e379c69888c1129e008c0c880e49c7b175c0d581eb03d20e0c4f18c2505460a6c5638d311451128616e82df09411e163c28c01028e04fc61a8bf11c7a020c01e8037186211c45f88bb902da2c9c4a98e5b15ad38f63c28c01028e30d409f8c2d03de087c60b8c250e46038406d8393187e2ee45ea85d3011638f416e8e490cee1ae409880c89c932fc46168c3d05ae395a71ec05b00561cdc3fd875d06191e166168785010600dc5dc80e118491e1602c83ab03de087c60b8c25034e173c16f81d90e7e1cec3b487e10f0a1c841ee84ab186a05345f880db01c2039c5ea8bb91c7a047a6bdc3b30baa10241f347b583561e92250cc17035635ea24ec49d0a0e12823bfc471006613943d887b50ffa1f143bb87f5077a15d4355472380b6392238dc0e708e2048c27287230ed21eda271cc351c2e2dac6198c011cc2173c25583ab00b20f743be87fb0f5e1dfc3fe871b0296386c5f880e7006611c407e819509c539866198c35180212ac02c8c371c2e2dac11283ab182e06ac2eb81eb02960b741788bf1187e039c6d7402f805e039c238816d01f9397e1d883d29cbb060c70d4e5b8a7205e272cc57d0ca1394e2e985f893a7305c6168c2503f20e4c4e98e5313ad395e1608a6c9b7336e439b4e55866a09f2729c37b05f20ccc1cf4e518bae087c717c40f1c5d393e019847101ce0ef409187750ff61c7a726c2df03b1392e22183d488830ec402184409c93388470e8dc281cb03947074e478cea1a9a6e1c1a71b851aa617082df0d5230fa722c77708e21ff43d884e88c2f180430b4e4384ca06046ec4e418cfe0d1271fc0e7024538f60c08dc69bff17541d984051bfd38ee2c4858b00450bbe17783449c7309940654e1d9c3a1e0a71bc0d717a9)) (q (ReplayFast.packedGroup 6 0x101c6ae4005800e1e1410d81ab1802009c02c8c330f4a0b7403085e3000a03ec61f84ad02962fc46ae80250b7e1e141f684030efe30c2013c0070f0a086c0d580390f4a0b7403085e301f630fc60084ad004a052c5f883db1862100c6ae40079802305c013802500ae00e43c282ff080630c41d483ed02ea30d403183b30b86069c5948b2502962fc40738471090600cc3bd87750ef21f143fd87e10e7a1c1438f871d000e00bc07e8085177205c40b7808717aa022408f82e91b0230fa08fc057034e076c721811e8113128c09081810191021e02b81831c120224043811f094e129417282e70a060cbc0f587c085ff05d461a878500ae00e4031802505fe052c5f88c2503fa110402b81a71c7e37e46fe444185d230fc2ef8d5c87b70ea42cf83fb1c9d05d63c28057007200942e183db187e0ba461281fd1c061cfc3b487dd0f0a05d401285e90cb6124461d42ff87660bfc3c240279802305c61682df004a080470187370ff61d7401340f781ee30d4600803907661e140128c2d0882305c0d385c304020b7c6fe873f0ed21edc3ee8d990bda30c42cc840309aa11b427282ff894612b417f8c3e888312843c28441007112866168c25007206ac3c280810f4a0b7424a8c3b035600e42f1878500c607a413d874a892b009410985bc87d70fac27244838066352207bc785007200940ba83db187e16fc2488c3b0906305c61281fd01ed124620380630917176c6ae4483880e11060318d5687b7101c1d984c305fd0f4e301863484f316cc22041eb8f9e1d920bac785004a16742cf8c3d091630c207dc06104361912072c7690e7d00e601c8025186617041d5878501ca30d41fa814b027e30b460084ab07ba1e0c3e2873d01f6305c1008d6081f71e1401c80e5186a30cc09f8c01095600941fa85c107560f743c187c50fb6052c61681ab184a084c1c98d99095e30c461f83b1004a0fd42e08deb0cc2166c30e8599187a30e42ec84951c4a1962072c785029a00e60128c3301ca0fd401c85c107561e140a28c010956386c1ee877d0ff61ebc0ba40e58f0a039461a40f7834e09a432d8dba81cb054401ccbf1004a30cc2e08c2d01ca30d401c8c17040217ac0128c2d040230d41fa8723187e17041d580f707ba1e0c3be87c50ff61f6c3d785ed0cc2166c27284e70b3230f461c846d0ac2389462040f7804a30b41008c3507ea2fc40f58279004a17045f88c3507ea08040f68c310e4630fc2db867701ee17bc2cd8653187203ec1e987e10ec21ecc274855d0ac23104364869b0b8e1c0a1e9c653034e00942e083ab0f021cec1ed8c3703ad03ee0128c3507ea17042cd8c390f0a2fc40f68c31007a0ec4593846d13a635c45dc817902da248a07bc025186a0fd42e087d50ff608040d3873703ae09943ec87e10f661e1402f8bf103da30c43918c3f164e03dc2748561188227846df819f0db2120c2488bd50942145c04780ca81ef009461a83f50b820eac3ea87fb0402069c39b81d704ca1f643f087610fae1ff438481ed186216dc3918c3f08da136c1e98c41072e0c3c6df80f701f62f546de800687a719dc34c86f313cd07ae3c2805f004a30b41008c3507ea1c8c61f8bf119fe07ac13ccc3d0cc20b0423987d90fc21d843d9830f034613a20f5c785004a17045f88c3507ea07b4618803d076216dc1e9846d0906124413c8441187207ac2cd427997e22c9c5dc8e5b1c6507ae0d3802507ea170459387d50fb21fec3f087370f66075c27482650ac231046df86d917aa145c04980ca807330cc0728025185a30d41fa8bf10b820eac3c281ab00c200e460080e7095609e41ee8c3f0efa1e042f087fb0fc21ebc39084e51c7e11b4239847105ba30f461881eb0b6e0ec401e808107a500e661980e5004a30b401c84bf8426309201cc78500c2009461a83f50b8200e40c58c3f095238843c187c50fb61fd42f685750d4900e63c280250b822fc461a83f5185a07b4618803d076206ac67f8c25072604943838c3f0bc22dac01c87d90fc21d8418782c1187a16dc70684bf07a21104211823d0c151c1e01283f5095238843c1877d0f8a1fec3ed87af1ae6274a2f5cc01095637ea25fc3b10c9a38320f6c0331b3234f46a440e5985a2fc40128c330f0a03941f683f11862122c61e82d7058200946168c330b8207b46168025184a084c4e841ed8f0a00942458c3d0b3a07bc6128393061e1d843f087d90bd2197461c85b308820492072c78501ca264a0c5c1ab05ee3552072cc2d17e230cc3c281ed182e01840c580e483db009410081ec84f30eac25f40e597e230b40128c25042607b460b81ab0f0a0e4c2578c3f0bc209e40f5840d05ba30c42cf80e50fc21d8418644af8b820b8c2578707061909e60128c2d184a084c4ee41ed804a1e146b08d970e7e30f43b4848b0fba30c42cf8dea81cb00942e087d901ca17aa0c5cbf1004a30cc2f28c25045204943a580e70236022c6be81ed04f22c9c064855b031507b60d580250b8207b46ec8c3f030212bc7074d7d83ba376a322c1ab0c891a862ef86a08f3f200c3cf4d498752167c6fb46599882196461d48b3875622ca178c5e105e2359a000cb2708da00041608d7d1879124e0378d48890b124c242461d808e00942f6859b0b32167461c8c3d0cee125470683d50c3a1a6261bc265186d35ee0d3826d03ad) (q (ReplayFast.packedGroup 6 0x5da5b5c1dd04fd2ca637e83a4964f16e42da86d4964b185429481b493a70dac36949938a52120a459c36b02f52036210843488f71e8423d462583c2378230dc6250c36165a2f7c37b0bdd200e1a8868707d52006297856a8ffb06ec16847fb8bae17da3fcc5b31cbd1d6e38b83ea85db1d6c17647f787aa10ba39bc5330e6d1fd637b85708fe7154c379856c8e6f071c680803f01421cda3f5c2ad0f5f0d443d783ea8fc717740c447e18c960e2c13f806705051f760668bde8fb707d462747d99a1a0faa3ebc2590fab16d40c047d386b61e923e7c31b00ee056a3e6c38106b61f1637a83a28f87042c16a47c183760b4a3dfc35b0f311ef623184ce85d7074c17547bb83322b623dcc55109e215b23dbc42108b11d660c889528e8b1d143ac47b390120f7c2b147b18aaa34723d7cd37058d1eb616c833f04b51e961c086fb07451e6e3d084768f330df41d144818902145a3c7c5330af11e361568274813f0d3c291809f01f205ca3c4c31b07491e1637d87838702351a3a4c7490f350f561ea88088f0316e40ba40f7808a03da3bfc71108a91df629987de8ef714cc0be477980da357a1eec37b06260e8203ac04f07ee173c03a8db707b900b62d3802c894f1024253430b8d8a0afc18540e980ca03a23bbc5cf03ad1dce07580fc8cb3019c32c47698aa61b82245c069091512fe03384be8ecb0d741cf44e38b0e138a2ddc04102e113062dd84c08ec300240c0467b8cf603f23afc7a709611d7602181248ea716ec0248120839f023c0e7474f8c12063a260c0491cbd12f626084bd0a2d03fe07f81b88e9710d439fc3d105711cf62e487e28e6f040401146c5857e1b12394c06d1ac91b162d281b886171d7c18540ff8d8a03fa202c5d5080a17ea016c02d048a06da019c033057a06e20ecc05705be0762391c7a105b51c862dc81808e3f1414268471d825603ca385c50d0ad51c2602d85cf0fc5140e2e885028e0f16ec0c047058676097a36cc5bb02e11b3601d80f68d8f018c20480828d8b1eb439946c3807a103c04146a982160d8c352c53d1a01113e381839b0dc911262248509089d19be0678e3903ad1986315866e8cb309ec2ee8d52897f09ec25f405980b222ca30ec5e10e1517be189839e8bdb0abc168423d847a165a046c08d031d17ae1c083a28bd30dfc1d145e38ba216a433385f88bb714f42bc45c7870e0d122e1c5310d990f9e72283e68b83176c6a545bf8a5a12622dec38d0b43156c689459d84ce075a2cdc5d30bf515e61ae8d008aeb0dfc04245038cd617da261c4c3185e30540fe8c2089ff14f40bc44e98a26111a273c0631abd129e03184a689cb109404a44d58e020e92265c5551a25132629981788987130c61381f91835130e1008213182512fe2ee818a895f178c08f44a78baa047a252c6bb1b1d12861aa8df0892b06ac6ac449186aa2002246c6570b410bce02d82f289071aec6c8446b89fe10da220c53d1a5906d635d86c6834b06940da41b9834a06e20b9c15f02e50efe1d483be884f0c0c68f418582c206120edc1a703b507560d381d487bb0eac1ee41d7834e075a0c6c38903190d4e35d835287d71aec36143e98d761b121f3c3fb09050f963b9872887bf1f3c3e643db8f9e1e621eac7cf0f1d0f463f5878c879f1fe43a7425d900609721e6c8030f11098e4068262865f20343a942ff8fc21fca173c7d30af10b963e1850285b71ef428142b98f7e140a131c7b90a0509763dd8502847f058c72d41ed8bb60f8a0f5c5331ba500ae02d802a83d30ecc16d41e7835237a2077c3b701dd07960b28d94839f0ed46c241cd8762361a0e5c37d1a61000e0d4800283930ec46bf41c782c63412079c16701e5063e0d6823e831706ac0f441898356079a0c3c3b5084d05de0b1817682f3058c0bc417f82c605fa0c1c1a9039d06060d481cc82eb06a40e441718352072a0b7c1ab03c904961d883ce82430ec41ea411f87660fa207ec1af057103ee1db846a81ef06a40e3408982ca0622043c165031d02160b2818680ab0ec41e8405187620f3201cc06b031500962ef83de800f0ec46b54005867e0cec17d40018f0a00140128145185a12fc3c2800500be0004619803900aa2f5402d8c17004a04fc5f88147186a17041fa81ed186200f461283b103560494003808b005f049c01140078f0a00140008c33007201545ea805f1b8e0492000c02f0f0a001402f8d570f0a00140008145185900060288c17005e0ecc3c2800500be0f9435480250402131461a8007000a1e1409f8bf1005e0ecc02f83e502560f9c2bd858b099200f426a83d1004610940004051982e00bc1d98785000a017c1f286a9004a08042518d83187e370c39f87690fee1232003cc3107f6001a017c785000a04fc3c28407186a00bc60b85e3004a100c61883ed0766001402f8bf108e2120c3bb87fd0f620faa017c785080630c42038c3507da001e01285c3000a1e1409f814517e230b410081ec800b1e140038061180200bc02c8c330bc635740428c01005e0164619878507da001c0288bd50bc630940028c2d00c206ac04084951c4607a2042cc01005e01646198785000e0b7404087b4805f00143c2800700c200e407b85e30995009e12e833504c500160178785000a30d40038061180201640138c32805f1e140028c35000e018401c80278bc6) (ReplayFast.packedGroup 6 0x5ea075c2cb01d51b6602486d8895f14fc6b2406f80de12ba0f3c04903cd2cce2ad80b7090a34742ec86b8965f0dfc1294b2d8716193c0ef8d349657155427a856c964705f409d80b0964307746f0473786ce1cda58ac6f91b152c4e38180b696230cec198825a8c630d8c0bd46218aaa1c042b7459f89b6343a242c55b071a1b821c2c12f070a0be20ddc33f066606ec12d4047808e12143fc45118c663622285c38b0c961b7a21fc38d010910e621c843f0a2d0c961928323057110362a584611afa12ca075c0eb0cf50eee01a85a707790cf60b381691625095e5888257162909e618d822684af2c5c6df8b4f165a095c1f68dc9088605a40b180ad048210a40c58b3d0776000212bcb171b7e10345a7816302d202b4596827904820cf4590804d00c60184000850b1672174412b450b82d2058c05682411b9210a40c583bb16790cf65a78dbf02d209e4596840d02ce14442858631067a020c2cf83b31b32008c114831b0ad62c8a2cfcdc9169e05a40b180ad048210a4596840d03162ce42cf8b2b16860eee2d383ba867b36fc6e48b4f02d2058c056862104822ccc026806100ba0cf412b4631969e36fc5998dc902d2058c05686310bed2c8e2eb8d76881b35042068063080e36fc5a5440d964610345a78165162e09e43ac8b4707e22cf2591cb2f169910365978b35081a36fc5a68b41169e058c0b48b23162d2d0658b83ed0316167e0b18169015e10a40568241167a167c00083bb806a0eea59acb2f169e2c5c20b85b30086110c27b8120965f2c44597841116292cbe5a785a916821fec5a08b4f0b52367458b8b350012058c0b48b2f048202b2597cb4f166a0024026827904af062c5a7816302d202b412b8001167a2d5439680cf165d35065888b1496ab00d42d381b6966b2c4458b8b35169e2d042d48b210bed2d065a78b11162e2ccc59ac03716292cce0b18169015a2cc631580ae867b0d0c19e8da0965b058c0b48b2384ae02b258ec0671b8d0eee1dd8d41036d00ce2d38032962706a402080229623038c59a418b969e062c0f78b1700822c420c5c18b162a2c4c0004b1b8b5236ea589c20716692c3e5878b2d164607d45894b19815a00246e34221826e055a0c5c18b0442017458c8b3301b62c7258cc22100c2017458c80db16692c6658c81f916352c462da825702e1088658b803703de2c4419e818b066e0e7c0b381691682008c0d58b31010610441104b41867a062c19b839f10b52cde59b81930336209a59bcdbd1035216e0b181651b2d0686425880f0342216a110c16702c61444285816902ca15ac2eb8d7700462d5442d418b83de144428a816502a205141108b37035619146db84d1031637ac2578b409bd706ac0b3816302d2059403e8b21004638c41898d9796aa212c0ce880e96ab06440cb881a8baf058c0b2891083170d0c19e81650bae062c2f18b171b8e0a0a59bc14502a207bc2888515166e2d542d484091b2e129a5aac221166e0ecc5aa8b309aef058c0b288250322215a59bc22103de35dc6f5807d164216a40b18169166e2c5a6f5cdbf010535de11081511bd6059c0b48d77082537ae0a8822102ce05a40b28759167235de6bb8b308443059403c875903de054403c806100c637ac004814b0a16145459c8b310ff2088424d4deb8b52178c2cd833d0a221b92588c257162136fe01b8b169b2b059c0b48dbe966f17e46e4862b01592cc65988b371b2a2cb22d2c5d90ca103fe2d282c301fd37a61a1833702c605a405780b30082096a6ecc037010536660b38169035601bc0114b5582ce05a46cc4b5189f213c41f14b4b96423572597cb3516a21cf45974b498a560d5c1f44075895601d25a0c75916732ce45a583f107f62d2259ccb3916860fd45a04b4b96aa2d2a6dfc5810b06008a5aac3ef16a92c4601d8b109b7b065445c4dbb8cda17e26dbc16702d20ec401e80229b3306a401d8022962f2c5c0708b349b2f166c2684d519aa218da6cac1f716452c860b381691c752c460b3816902e206a42c08022961f2c3c0f8820716212c3e59081fb161d2cc6598820903fa2c82598cb2b03e22cc2488c1a312211dbe0ee8315045d1d5e3ab876e827734ec01f8d3c827304e409d80229b2308ec1414d8f87620ed422246238c4618642cb4d878d1e1a542cb4d858b0e15ec34f4d81883a10542ea8d4a9aff0e1409780848113156409880889afb11546b9c7110f55094e2ac81311b19093e1298321049d24460cf8199122135c66618ba307e6334a6b2c36b0da1274e29f89d29a7b14fc69e4d558a7e3552142c5570dc10a06142833b050108fe086823e8e930d8c3a444838a3a1ecc24147598eb235945554d6b8dee35663258d589acb065c4d6400587060774002827e9ac304d40ad4d5987161b8a6abc5331a4935560858d3c9a9314c42a986f30add34f61b58d009a6313d46f64d2d8aa213c42b54d1f87021bec61b4d058bc20622620c09702ed128611a828d094130fe34382c6987b1b9c1d247bb820211a40794759935a1d643dd4c3b86fa34ba3acc9ad0f0a1d6261cc35d0bdd30de1ac8317074130d6033816e88f711ec4024c338aa615b2618c3810dea0e823e2c3810f891d26085817681830304139874908b130b61be8d08984b14a41f44c178cfa03ea600c6fb1b5d2fc62da817497ab14bc6ea4bb981ea)))) (q (q (ReplayFast.packedGroup 6 0x16824b9c0ed1afd25be4f2891713ca25cc4f28485016e156c68e838d04a638344b785d91b2e18446b28d030d72328c2bf8636959b27640ce891e92e725cc0ce8acc9c1b28440ce892a9bf70c640e0807b044d25be564819d12dd35fe33f80fc93cb1e245a689e5070230dc05b855b0b7a363425f83a5028a2ccc2bf86df02ea37ea09dcd3d020204ec6bf4dfb8fb6279a5a6c971032226fa4d4c197137d253629e8109169904a60948e9a922f25340ce8197122d25364a68191135124ce4c68191126537de1b38df69b230c245654bf18406314a3c0c78117e21b3a163c349058d2d360538178827704ec6ff4b29869a1292591cd3b02762c8c6eb8d909613143c7064aeb86362ca20dac35103692b9e11a8a2c94ab0d742f44a2f94aa2bac51786131611295652a860f1bf529565738a2a8a230da428847e982ca0e2c11b87e891ff34ac1b488fe947b29547528a3c8c3f051c6c6432b803a005c063426f8c3e18bc5a641d186560aac0e8826e9d83006c00a80ca9d7f0bfc3534ebd87023a7a3f4c7e906893abe1ea880c8fd33abc11b8e43016e1214326867f0b2e03f43f481bf0036003405782588f1b0dd43c64e118d6e384275dc68108d203f275cc6291d161b3a74ecacb1d3a2a8275bc2b705f53ad615682c49d6707741c18d349d6332645e780df17593abe2c9802101f93ab600d800d015d3aae1a88b429d5301ec1184ea7835206ac1144ea594aa0a5c5644ea3806e02ba697c37f1a5d3a861bf8e9f86b60e8a74ec30315093a6e15a8b209d33119c23280fc9d2f0d143a7c2770e9d3a5663d8d5118f13a4e68185a49d231be471b4d518b623542747c2371a523a3612d80411a0b16bc0c04a8f8b5e009a3f1cd050fc61b92383c12701f90126024870694bf16ac34d4307860e297c1848a8e860f0c141838a649d17097c12d80410e413a263788e36986319346184e87869609426eecddd17812c761418b1d04fd3a16009800901613a0e00f801101591a5e1b286970a6e1b52740c389074539fe1b18e7e82e305c401d82d09cff042c2dd87489cfb0d646e04ae78c2a2b9a272c23b01461392121c2430d8139ee2d785ab05ad365e6cb8a1105422b222c2c58d0b0a1ae273cc3c11a9939de2d8863682e30b4473881709c6300fc02082d693cb38c44e382a113c938c614d82a514551776141827d0bba38c273ac55b1c4135966b28aca9aeb14d46ba4e73871a3882725c009019537766ee892b0136286a3a7c0910e9d03465c38bdb01a22f02724c53f02c6274c7258603016d377604c8ddc85f30d8c08a8e4883a3074417c48d182c6349c29e88d08b7739c42dd82d09ce30b442dc82d49cdf025c6a247c38f860ce461b4d53845208c40308d5296832d045744e45821e3912736c3810df230da735c53508892d061aa8b251bde2d02734c37f1a11396e1068c4e87430e041d04c279b320d125b2cb7716ca08345be43a18df20e82612c55b1a4d304e2e88e5a96cf30944ec82a515911f6e5b38c270fb62e2a5b3cb670406083c609462580ba018413e413382661892725c485016e156c2ec8e4a939b27344ec829114792e3e5c78c5303ea30aa5b3cb6703ee2dd2733c50f01420252732c211042a07ec62b4da1845219b41d24bb387e22e725c0cb81171e07f45d9405f80be3682598cb3104b1398e6c680651a2539861b08115014a05da72ecdab0bf2396e2e986e48dbf17e46d585d30dbd39661c083a09caf1f8c68286de9c37156c70d4e518712192c7218dea9acb359458544958ab60e3424a4e4f869a0faa726c13102ad392e69383a69c9307041684e4583820b5a721c38b0c9e09fc71fc5e11a8136263138d889c7b19043518d409c7705246c644d3826a0f842694433877210ca71cc5070a2611326fcc1af1bf138de32580b69a470d841c487491a4602840528505031a059c011402f825a00ba71ac05d010509363088235049937de0558df69c670e3405c85a09c570f6422a47e589de118c6f9416782ce0ac43f24dff818a37fa713c1c3021e0b5a712c703090930d64c983d516952f665ec8c351891388e3a48e219a26022c6dd4e1d8ab634722a0c5410a2d386e1a28e179a2602446dd4e158d320b526cec5351b39383e1e08448969714a430a8b4a9c1b10946dd4495892a019c2d04a5585260a9c52a4e098af63962701c1d3060e312211ec33f066a0d0c11e4dff8186008a6fec2d305aa01140b84dfb8c22286a6fcc2b1004537de29e817e9be3024c0458446969b1ad45a64deb84fe37841414dc99a0237240be423d9a5608f41a249a186e60dbc4d04de180ce38c26e4c03f016136fe159834488270ec41d984129b7b15fc2bd86b89b7736346898065019536de0218120939b0a8c14989cc8cfb19f42cb4da180ba10fa6cec3c108893666048818e9b2f0a9c14f8a2a9afb12142d280b69aef0f0427b849c9acb1bac5834d418ab60e343724d0f8a4a18441f44c318c9e165a612c2a3054e27925a6c6b10b2d2d2e04e880c968318545a04b478c1e19945a1c60f18492d0604e8250967b08dc12d4b33965e2cca1f3c3fb07cd167e2a2859e8f870d8c3e147c186c21f022cec0530b391dde02d8776900714944014b3986be30c2592c35516491fce29887f28c3b131c30e46a187661a8259ac37f099511060b18440831b05940c642cb86ba) (ReplayFast.packedGroup 6 0xfdc20083fd1979365e2ab851697370fbc1fa8b9a97672ecc5d083b3076233041f98cd0919314bc6c74413882623226c4c3ed19fb16242c085f6976733f41d983b11b110ffe1ff8bb29b132e5c690c3ef173933f61fe8cfc8e4b1c943d084789a2f154c6934cfd87660ec41fb8cb899bf144c7354bdd86ba1e6247fc8ff17ba035c5c44ccf86aa184428f83e88b6316c43648de4997726f426e89b8996f32dc4bd4b3784122cda65bc5e713812e7e296856a966f0ef41068c72877b32b41028c8e83432cdc0d042e793ce2c1c2f38ad883ff00d41de41db8a622e7a0d3c1ff1c5903960d3867505d20b9c07281da8bab17541174ca3832e06444a749179222245a262c4c50ef116762e781f10b3a345c5aa4b9f86be2e7a0dbc247036d0866009818680c3018401d8219010531ae61b811898bf0d740bb44e98a6a13a424f4c2f8aaa0dfc6c643d787ae3372154c05b04d21cf46dc82a887af33a41eb8c2e989f07cc6294c4399520fbc6534c2f999a0fbc66e4c1b857e332256fc53508992886510861515bd30665b78dd8975f000467e82bf196d2e7e37f86d097330e242ad85bd1b1a049c6ff47c386be1bf46c4476186060e621f1c5d507c518b631686930da911ee401868708f506260c4816f0af61d821bbc3170f8504761bb811c82530c540944b9386323912595c52d16550d0e1a182570c1a0cdc12f4b7d805200025bdc20903e2317a234c10308d12dd65c381f51899035606880d901aa2d6a5b7c013001202b210bc443042d133601c84cc91ff23fc5f34b2995c62e645948bae96db0ce419882d296cf07c41038b7896cb06a45b249818a7e1b52109c21313012b8e5718ccf07e6337a5b2c1ad04b52ca61f88b9e95c70fe41ff8cba8e3b38c46eb45b78c1a095a234c4690e39073612382451795001e0038051039a16dc16b4acd970e07fc6264a3d8b5a397a4d8c9b909b626f208ac363022a010c0bb42139cca26c40fe821316ed26c67328b7d03f22e4a4aec53b0889251e29e84448d6306a4358463d8b06164431e471d85621c72348c51f0a4214744ae44898d2237f2240c4890901246e0d1819f128d1eb60d1819f123500966a0838d004a3632358c1ab044d171e6688ce107f22e822d9c3610f59085e2d98db6841f0e1c3588eb684170abc2e342038416085c10181f7041e2d9210bc20b042e08045b2420396d2080c60a420b936228f40f9820b16c928f662b81f5172526c66178c1b03fe2dba47bc8f7136207dc1078b7a93632db41018c1891ef310c5d781f518d522e645c88f6930326046248c4f042e2dd24c0c981171608045c14981840607fc63b4825904a2b1a4bec51f0a3a26c24b9c4a1135d240e1468a3a91ff03645d048f793020a344c448d18b0e15ec34c48b9853e0a4c4be42eb86ea0baa413c51f0a3a146c571482589b62b0a3f4c2d50cee39c470a46df8a8a12c2367c0150012046208ec54d023a061234fc5930b021a7a138c289046a09c233ec5371b261b420e1c69d01ee05da001c003038616d2304c17b0d3d000e3c180028bc7193c35c45b98b721a6a2dac9a91595168634d857b1acd14461ae8e5885eb06041a241c38006121405b855b071a19042ec8a5505ee16f46c6851116ce070c6b28d1d04a6049c35c867f05ea0d8c74e831d18f90c1e18389d5139e0c0c4ec42f582c634ac1a2860905ea1d3a288c38d0ab636342de800305ee295405b848502c6144451e8d970c9a09dc1b38d071a560d140c080ed1cc206ec69085810c69144600182f714aa359464c42f7871a058c1b58d2b1c910bd6690826f814a04240bb41c391a2240c47b88b91652240c47b86eb1171060617a89728007000c33e8917090a02dc2ad838d0b7a36342ec8d1d04a61964093826f05ee14445668b671a061ae4690857f0dbe06044b7831d03861f6a0c0c67d122e0e34288800304de0bdc5668b670ab6347424280b70bb2094c35c857f0dbe19dc2de8d8d024e340c6908e271d3a06046b28c7c8a2319f417b826f122e0e342ad8d8d024e347405b85bd0cb2094c24285d91cc6000c68186b91a4215fc0de807b1bf608a41158e3b0bee16943f483691aca36040218eb0870b368c5ad80e1170d0bde412819d116d09be413819d117106061c681650d7a23fc1b481ef090a02dc17b826f060e312463b81ef03ee080c6108b8300760602137c51106d202dc24281ef025e0e1421f833f04de096c2f185a084df0da40c08011008209bc12f41818e4206042da86ce8b431f6c12c80371b950bde2ec838d0ab6168425f82f7010d27960058e4a92df05146c6467d9d7a000a0bac00b00120322063c01b002a031a025cd270cfa145a001c96f13ca365c48b8e0d0b7a059424280b70ab60e343a785d91a3a094c0018acd0d7215fc33f834506ca0c740ba8ca3060e06cc610400393ca245c2de80b70ab6347432c838d1b1a049c12984850bb21d3c0b28d9712de340c35c857f0b26165433f834506ca3a7400181451a42012c0208da3170d012e4f289170b7a121405b838d0ab636340938d030bb2347412986b90b261654690896f1b2e19642bf81650e9e19fc1a283651d3a000c0a281411c76398c11585f71a963a6c02583c31bb93a6e02184149a4337fc2d240038452000c03d80411a4108a61148227010217da651c93b033a29922d0c38d1bc2)) (q (ReplayFast.packedGroup 6 0x16760088df88b2f004433e402f802200ba09dc0110275164e0088c308b1f00446ff423d802208f22c4c0111a45160600887368acf004430d4139802204e2082c011020913ae0088622898700446c341078022041a24bc0111b89123e0088d9288d7004423543a780220e9a23dc0110b2d008e0088022889b149423d4413882611344fd860f1401113630a861114e5104e53b8a030c262a2a1ebc46309d6125a19ec1b3049d0c3e008833d162d00ce08587fc802300cc18780108067104c01943bd8f421e2a1dbc5530db90ed61c386e2806700cc460417386ae05ca069c55b055100ce069801191fa004401942a98dea362a102c4c30552081410481f118ad0aa615481f31cb500460088d410ab60ef21d8c31b16710c363d98cce848b092c1228c9081a7004421b40b5829e0e9200fc30d0c6900660008b6716e9004606988fd061e034c47e8019076a0ec4008852f1192111c3158e828023006406988fd0b3a1c0475e859d0022007c05a801901a623f438083d7074a0ece0a883848743305461081fb16d10aa662481f718ed0a0619c8d0883fb141426b41a19856063e62281fd183d034e1408018805b0a6c0d98bb680430d6c6974019805a187c00c802101a606840c785890b020ecc1d88553074213e42fb87590ade14bc1548cd5198a0fc467543a18a62216c19b86d283431914069c0210032187c01686db01a6159c47e866f0346067c40d40d38742349c0b18b4f1b1e0aa437981a08043006430f858f0b0218dc01083a101a6063e41f88fc81a7183412b885a8043163c2c08b370c71006630f818f091e164c00c835f0bd500662c785810c6e3a0c1da83b1076e23f42a980210032349c22682a9169d00662c785810c6e3a0c00c801f0a5e0aa45e580c901a62fa2010c38100220084635858f0b0218dc1d0852f05522f2c5ff816d1061164e0c786fb10a223f2247c18f0b261b9c37d86f50c3e163c2c0863711fa1904741848f05521a7c0cf882a8d3f1a7c0cf88148d3f207c34f83550542344234fc19f10690aa615489091112184c46c4593831e00b41db84f511f9123e1da83b115bd0ede2c98b33101d063e30f802d0b1e16041da83b1031e251c60786370db612bc24786a90d3d063e187802d031e0b2c27d835d0b1e16243288557005a0ecc1db87991b821b5c44047a586361d920c7c35d02c60e0430f802d0b1e004400f80b116e21e941a28c3b031d2dc61ae85890b020ecc1d885f9082e05340bb47a586ba0e045b8461f8c3e1e941b383810b1e16243288163046e0d145b8c0210b2617bc68480fc891f123c69e47a58b1e162430f830f11fa19bc3d28b710ca11e9630f830f0cde19162ad86448c3f20c461287a50b1e1624328801f002202bc1c5802d0032154c1c28dcd0c3e0322612c19f11f9216e2988d168f4b067c47e852f1a2e0cdc3d2885a96e31efc41f466f8db619bc381483f834620fa59bc53b0c6d203e0cf8199101d21460cf883090970e0437a8d42907f0664425483987f22e5a140c1a30501191624283bd9a3a2dc21d0c16518490a0e59b83bc8503006400f8c4319fa0324460819910a220e4140883f052202fc5ed42818df20e04325850b05060a043228335074133f6460838d0ab6007c37c8e371b75310e60e88c08c4f189c4e94c1d8df21e22607c1630a7a349a40fc5210a3a207a5f3c0fd1d2d0a0e3258282976718a459e417f86d605fa5b8c5890b261ae4469c38d04a522060a484d690f330a460e81fb16e1218e18b83a48eb70d343ad471786a21c5c40147c18a6e1262337c1630a7e349a0ddc1bb0f81199e16c814f05a5168e216847502e50f5e01685710e020f5c299859d9182104e0ce883087af374c431802d0ae21c040cb88c0861f058c2998d16861b341c31b402d87660ec41868415005a16042c480810bf10c3667e802c85530aa4469861511010aa6307861110f100b601684128447154426740338332218a016c3d7076600b42ce83ef07f6334a016c3d717660ecc00883b1003e0aa41f78da303de088c11280011886320c2d38035061a2d54019802d0d8a06e41208bf9178e336415d80ad021a1a7a186cbb307ae168c15483ef1b46088c00083b307620894621821f18b607bc3998d79061a0c3c16f82bd181e04fc5fc42a987660ec465c82a91766368c11285a31bb90aa61f685890b0217ec1d88d890cda33143358cc70ca62ecc63f85a303de088c10f800118b2091c15445a387ae199c2ce83b107660fb45d985a318860e4c63f45a38b1216042d1466787ae0fbc1d986670726320a333c3d707f60fbc5d983ed0b1216041d98cd31952168e11285fa8adb14cc2b641b78b4606da2cec3b3076232e41fa8cc287af0ec466083b11bb236dc1f685890b0217dc6ec859d19c62ecc6dc83b11b6e087c62e805b0446000401a85a7044a32ac64681ef076600442c9801f0ca619b433383d719ca0e5439e82a90e720904122872f17921b140dc80b119ce0aec3138a5e8b3b37645d98db9076236dc10f8c5d0b9e016c1118001191a07bc00c801f1c2a1674396866f17cd38561238b548b3b091c2ce4e0d8712094a6fec5051a0137761d288c09bb30ecc66841d98b9207626dcc3b319a20fb42c485810bf636e2438c35b10e136e61d88db799820fc46704da387da16242c085fa997b3afc39d4ae395c6) (q (ReplayFast.packedGroup 6 0x1fd2204c0e7081208a40f7858b0b06092c27c85fa8813039c12cc24b117a154c2b6881083ff08a40d58c5103e631ea073cbf7045206ac0d48b8f049206846298c2b03de162c2c185fb1c5e0fb420884091902327c64581ff0b9e1dd46d28059028a302a018c03101cd08a611481a304b108a64378229105222f212cc25910de08a447c8533106e0cc4680883d029e07aa41ec1ab0352089c0a681ea906f15540d581a91b1a374c71d8147044d096643782291052096442f482d8a6634b2414c0c90c7a0c6c064835b16ca06ac0d48da08453204443788bd063621bc40888bd019206a4415858b0b0606ac114481f89ea2e7a40dc1430991205e308851f1a210c2618488a28da7147c3d988028d67155434d8dba8d4b0e2c42b43a186c6042c352874884971acc12588b6840f06ac0d483a1040e1b4a0dfc1bf1679205636c8045093913363da84cc8f1f14ec36a46399bfa363207fc58d0c71039e07380fe85cb14a421082e48d830dac4c0467f93b6248c0c9897a8c07155c3014245848a2f0231ec591103d181626d86048c0704dc708424d851e0932027c04f0c05143e378850e88f706bc23d40df8716037a1ebc52d07ad18b629d862c8c5716ac6f2423d867608f2074c43d01d10c9e3748cce83a30c9c0e846238a9638aa126c355049900962ad80248723155c1af838105531bd433f82a8865704346fb42c78a3e27aa13cce21047d06b63798622815f16440578883035a09e41ad836710a109e613c885b112909e64148b650c1a09e444b888f032e068c41e88910f62045c2998d57111a340444580f50c7a0b1a13ccb650c1a095c13c8835071234aa13ccb650c1a20a408b82590a66355c680883101ea242c13c8383071221144208847058f0e443608805079e0b1a13ccb650c1a095c6954259832e22f20d6c0af1106207c12c81ad10b6224c40b82a5032221a4697883c835b09e40d6425986b6207c42840af91060a4c05788bc835b20544088846815f06b40d4835b16ca096440d862b001e007405782650522036c07185b706fe0cac3c78bef0cda0e6c753478f906e0664435878f09aa1c040a58b6090370d6c2c8881f052e0a4440d8d2f10d91ff60d681af07020d12319c38b06890e7e1cf88bc841313e42b841a1835606840f88c5303ee32820f8c1f1041231b2103c1ab03520e840f8820716ed16de2db80c88b2320b43fe86330b220e3441a42c786060ab4163460b835606b4305485d86d22eca319c63307021ff242dc37d0b6d18260d581a9176e2ef40f98bbe8b2320b41b585910b0616546ab860890af154c371483389e23932319c633035a06a41af8259019120b6419885f032220b2419c85102ca20ca428c811117918ce007801d015a18cc0574835906a211c0d18856906b06640cb88b68c170e2c30548138dee1212408c19d10591ac629684f51ba51a6e2a98d6a8ce70b0c209427982ca09e2305c64b04fd09ae136826b1899164637984ae873f242c375890484f30e34695424b8c1623e20bfc53f02fd09260d581a91856313c63e4195836630a2064c381019206b40d7835f04f103260ca824b073e0d741ac814b110603242c1859502a21a6c12488310b221272124c5830b2a1a6c00781a9003a02b41244591873e092c1ce819506ba032418d858b1c5e054430686730ae2241447c819f10250e7e0d681af04f320d41a2424b91060e7c064835d1216184448284d50b21092613c824b049230a213ccbbb048e2f120cac0c9032a1ac41ac82791022160c0d5859503521a6c0fa886e902306ac0d48883102221bc5c7824716e607ec60f48118d7e242a358c3a3032b03240d681af0d620d140d481ab161e058c0b28279106e20444398867032a184447c870110d91ac635881a903560062418c90b0c7a228a358c39d0d6221ba0fac879106231440fa8b8c834306ac0d481a0907f0e84369cb8303ea312231ec68711d509e60d581a904f1032612b8d2b06ba03242c8c8f9033e20b2064c00f003a02b406486d301c22f2a064c5910b06005c00e86370c7a14bc31080c91b991b4e007801d015a1b4c5e14835801e00740b180ad162d16de0d681af06b62d942db83448c6718cc1b48b6490670dfc1af8d2a9063081c0f88b7e90570d6c414c00f035a06a400e8b3116c90ca6403880b0e821dc474383290731207e2c885831a0e0d9c31a8b64902720cc3088812903721740c88828901f05842a7880e902b065c0c88818901f10843a547fd82c60dac69546a5801e007405686a501611b4e416809911051ace45e860b8dda242a287c6190d661b8c282850f0da60cd430546b386620cec36985090c15191635986448e6f01ec0de822681bf192c37240d58b1e16f2068c0d101aa2d7406f8bb48dc32b8c5948d2117362e5236ec013001202ba355c6bb0a4a0972265c38909951a7e1ec845a80230e24008428b851636a233fc5a70dc119f61ae85330ef63404617803f166919be2a986fb07021b820c6c555031919162ab86dc8023155426580111b19188e2a985310dc2169c37145d38a6630ca23dc5d30cfe11ea30fc6c50cea1cb43f786aa8c3701f403c80228c0707ec39e403f811600fc00845a78bb21b4c30183a683ff169c23881fe83cf11240f380008c0b11842a284b28417082c35c40e98c0a023c0c34011802203a22f5c0111731) (ReplayFast.packedGroup 6 0x11e4017879d0aea1e4405c84548b1306641dd456791620e7c44c44b7871206a4042448f8a4a123a1cfc6bb07520ebc1d685250d0e0e7a221c023096e1b9c31380030dce189c2a28443117e1bbc48344438dce274c1d482cb1a7a34ec07a844316762cfc20488ec896f0ea41d784b7059634f407a83bb0a8a23b428d84790f3e1f242b1440987520ebc1d6851b081112de01184b711f512ee05184b0896f068c45f44b1805e387a22ec41110a5092e1bf824a88af1b9c52a400f8ab6003a229c64b1d6510461bf824b0af10ef605b8641090a1a8c01183af07560eb446f854b09621eac3888e3308b90eee01188fa80a3387c69d8d3d007e16f2011c4bb0ace008c0288785104507ae1d483af075a0ef2028c58b0b1212ea011c0510ace07ac25b88c5082212dc22980510a4e0ea41d783bb0045114e25d80510ace03e468f889e8047008c25b8567097610dc320879311ba0eac1d684570a9e02e42de8854804712dc2b384bb004623d421b864102be01441d783ab075a1aac3c9845311b912de25b85910a9a0144293815f09760ea41d783ab004619bc35184b109d61e9c35d879f08f2347c07c88a68b2301440f584dd118d12de0f588c700a212ec26e859109762cd405c805107560eb4617811b081a149c1d483af0cde1a8c25b87a70f3e11e407c8d1f1139164621b866f0c821a8c2c1884e8b1f1c1474f458b8b1613642b8458b8df612ea028c051117e23b437d852d1b5d162633786a3086e19044718583875e0eac1d6854b08a635cc25844eb875e0eac27543bd8a4610c41de84788acf13c42b3458187520eb429487f71325159e02888bf0a871bec2b844bb80a222fa195cc130bed00962de848b0049064e082801707921262028c05111aa064c2aa852f0ade1bdc19543a180863462195c90700a207ac1d783ab075a064c2aa88c711aa238c1c685bd1c3e234c05c811b11e6152c31187950e1e12ec25986a309b2137424286e50fe623b43738641121a1c34442819d065620ba028c3a1120e01443fa44fd8dee174a261c4cf0bbe07a2008c367038e028468080a50021123e1d483af10061a1c6d9441189ba23ca0c9c19710c10146247882f09ea1044261855309e210a40f583a90756064c70f8d1d102613f40a48dbd00a232fc1cb8ca48327064c43044fd8d42204a275c25d0ebd130e1d086f7120d123e1d08249120d10461d0890688131c8c23c43a19a9224341d483ad07410a5614a834d0dd6190c25243ed89f21fd21d0c34d0a52183c37583a083d713e40f543a18fee2d0a0f5c3a103d606741f641eb90c207ac41743ed917e1bec10443bb8f3e11e21d0c3a109f21fca1d3c73f08610e8627c83a1074e15c438088be874f24341d084f9074e154c40043a787da05841d783ad081222b4465841107760e9c355879287db153c457878507d9102635d816107520ebc1d6852904c61e1c21784310c1e025c45d877d08110e8627c8571121a0d3427c83a9075a1b9c1d0854309fa153c40088cb0dee23845a1860f0fed0e86373890d0d7613e40b083af075a0e8413187ff1c9e1a1426188ed100622946ab848e89872e7c2868df3091f064c417446b884a0412208c2cb0813102429585291039102635d8161075e0eb415c871107760fb60c8882087770eac1d680bd08a90e9e35d8161075e0eac1d688cd11b614a42a780bd0efe0ae21d0c5191bd90e7e3cd82da873715643de43918352021a184c23706660ad412d8d290082005a057c539015e127a169c6290de2274a12ec3ad075e0972122c36b0a7e2c8a0e6c1cd04890aa65428afb0d0e2c2a007c38106be14ec007429986ce05f2007c00f05510a260078390807f003c01f4229801e186a103c00f0b4d00460078010835b003c0d640d5801e03520ffc00f0cf907ce00785ea8097003c02541af801e165a017c00f005d04ee007813a8357003c2c941a9801e163a0c5c00f0b1104e60078566820f003c09c4105801e0412073c00f09d5032600784c2815f003c08340ad801e160202cc00f091d008e007846a803b003c1d340178046003e07386e7003a02bc0d582290352062c10281ef001e005c2ca8591015a297c06482071842312463d86c70d86020c20881f318de0fb463a85cf08de0eec3ba8da500b2301409f849d1061032600e8309045102b6056801d06c20a22056c0ad01ce1b9c00e80af035608a40d4818b040a16542c88a5f102205ec0ff40ad8352062c2c18595035e0b4416981130b221a6200ec01d117a06ac11481a90316081407380c906b618f43368b64803b062c00e81ab045206a410281ef0b16160c45e882b0bf10076114800f003a032443a80ad10320a6c04c860885130e84408418b8512062c45e428981ce0e6c2db42599b3a144c73c418b835206ac0c580190451092e2828d8c831716440a8838f01ce062c38188110343154c299856a831705141c780e70dee387c41a40af84520a6405740e78b2208a407380c906b62d94306818b0ff9039e07381a1073e092c45e8811049314cc6ea41a1845207bc2c58583015e068414c82890bf2182c44740e78492039c11481ab0352053c0a58259171d09261148249035608a40d4820503de162c2c1824b041217ea0f9c229035606a46118c4b03e631c20ffc83103fe30a2073c0e70812092c1cf8229035206ac3ed820502a2))))) (q (q (q (ReplayFast.packedGroup 6 0x35fc247c5870b1a19446a0447d8216055a23cc109014a317a239c2a716050046299801081cb1bac58140238046039221ac3c509390c7e05f8643063d0bbe1be835b046e0bbc0e543218c1e10d2128c235051a094218fc60f052e12943318321063e345222ec3551a1d115e5078abb08ab190c05f870c888706a427244318526294a175c2ad05d510be1aa8816841736fc10544118a8e26ca206c29f120510263748b0287d328a414d89e2877b0ef44f8829b13950ef6146829113890eee4c1828d1315034e1c6816506be034c37a8b330e9e3904242408d811a0d121d7c3890996363409381a8875b39843a4808b005d0c2609c8308835b0da40d643ab8a5e18821d4c6f914a90dde2ef83768047008c0cf83ba87370d7c37383a286ef352c6c1834780d210fa192c35f0dea1b42191c6470a1d05f66a084630ab610fc1bb84d08047008c0be88fa84bb1c0c001410780f604a403b8016810f1564083808682fb05f4417418b864617e20bec17d0316097448683ab0819029e05180a7002d081e36b8206864716ac2d486c081ab387c2de812d047e253406a8dda84c305ec198825284bb062c459890c836b10fc1cd8069012606a4065418b8346147c1d683af0d7605f42af81b50ffe098c0b0818b08120b2c11f88ad1092253425d41b58316158428f81b5059605ec086834707d61a143f281a3115a22d46bb84df115506d60c581a30811062e2b0855f0a3e1aec1d483af075a06d41f4860f04ba062c13187870862025c208418b8316157c2b0825d0a3e0fa430681b50852058419283bd02c20c943a9856104c2010c05083230962214a191c51f0ac20c8c1f586851006229408585b2877b21ec41d84db11a621f2192c1170596068c43b418b8abe158412e851f036a1aec26c83a9075e0eb4217809708621e1c1e88263064a0fac34287f1075205841de810b1a4a2c7c282847310f6214c050838d031636ea1dec3bd11d910be2af856104ba147c1f4860f036a10463a483bd047e21ec47488710b1d097628f83e90c1a06d421486bb07520ebc1d687ff100e098c1e881610862025c11f874904c20974217885284bb0ea435e825c84c308fc3a98749047e058428f8261085e20ec421836717721042217c38d04a61032130c23f10f6214c1b382611c3e05dc11c8109005d10461d483af0d0e200c6d8847c8813103446984090a922182204c8bf11a623b428f86bb07520ebc1d6886111aa058429e86a904c615e4452879d0811103647984db11d9102607a868708f90fa61d483af075a10bc1e88807064a0fa21dec803114906d630a8580807f351401f857882fb05f40da43ab8756014443043ab8a7e0a240cd88be873f1bc44e984af0c320164324864486ef135c276848a836b06d4479432d8a8e120a0dac3bb033206d212ec8a50c7e1a1c5a2424b87021be46a341b5836a22fc597886083d7037c38141b58046068c0cb88f111a621620bec82f0776110c0be81b51a7a15141d483af01ea04342b388cd08f21e7c3e485630dce068c0cc824b115906d6221817d1a7a03d40868d3b012e07ac476417d82fa06d419683bb0a8a16241d483ad034622b412e816106ee158c24187c910ee0f341b38c4108610dde42486e70a3a1a8c05b88af0c82160a12ec5450d76097427587c90d46158c0cc851c865b0eec0da8c5f059605f42c486bb065a16241bb839f033221321cfc5790a0a0eac1d6841106fe344c08d80b9081a232a1bbc54518be025c35d83a9075e0eac1d684310f0e1e2c1e6879704c61e843e4860502c211dc2b1811b0d0a1a1c373841106ee210a196c545012e0ea41d783ab075a233421887870f2e098c2598161023611720dac17d0b121aec1d483af075a03d4086810b073e06d404b83bd0a8a0cb446684310f0e0f3413187c902c2158c22b8852865b0ef42a2835d0b121aec1d483af075611e4204879d0f3e0c8c19687970f921b7c3028563075216241d784790f461c5437383dd03d622a444d82e3187d0ef601188e703d6233a1cfc10b021a008c22a88e71142123c37383bd10b205842a6839e88ab043408580f50b12151422a858b0b1f068c458458b8a8a0ea41d783ab08f21e743cf87970f921b7c35185630a3b1b9c3768485109106d6085810d01ea05f435d8023036a233c466889b0a8a123c20486e702c2092e52a884c836b0d74085810d01ea162401183a9075e092c47388a108f2123c34387a10dce201459281b510fe18342c7424b8fbe1414125819910c1092e1bf8d8d02821d920bec02307520ebc1d588d71202151428e858b01ea0434477847903d61e7404b809d0f2e221c25983670236068c0cc817d1186092c432458b804624042c58c5f0b21162e01189010a3a15141d483af07560eb404b84310f0e1e5c259811b03460664461841110c91626011851f0a52233a2b3c0230ace239c29188ce8acf146c28e88cc873f008c473839f114111560b0819b0acd110e22183bb0332115416583bb0b12068c4244589929a12ec11f44558776162429e845510a625340d188b109761f7a22ac3bb0a8a16242c5851f0a8a14f41d483af07560eb4354894d0346164c44c88430af21f7c07a80a308aa22722c9c545073e1a1c31f8b528b172194477858b0b23068c461458b929a146c29e83a9075e0eac1d685790fbe03d405188e508ab) (ReplayFast.packedGroup 6 0x16961af86f50f31168e05e8abe8a8f0e0c38c442f92f606cc4c342898c860a3c217427186ea074c13840c1851e08d41bc84210c860302135c09d013624b2134c53f0511099e133826b17b609a45eb42679926318c1338bea88d7151c55f442f8dd210ba190c52906410b9635d82e480af0e34359402380ae008a187c30f08d511f618b847c80670c6401944eb8c0a35921a5c36909d50ca61a58328885710ac2d140238b9a008a1b9c37106e626422a3c6ed15ed0a2e1a5828a88d711ac51f82a113d911ae14b828d14250d0e5608aad0942282a187c2a705260a7c4fa417f9cf617e2022c183008a01040bf41e1846e0782184c25706120d0a0fbc1f7000108566bf846a803b361400e41fb842a07ec63642b78a8e1eda0fbcb7b189a07dc64742858b4a0a120f0c1e1056e0c3c1a24087846e0d6c04343098c1a37a215bc2b703c60c222eac4630f8116de2d48a8e8b67141470c4201840231322cace130b29048620a841b008617cc09045958baa08bc2db822684bf08bc11385af0a05021e69f85b304b5006e00d800d1d82021a108ce8d04bd07e62ca8acd042207e2305cc53194207dc615405d80ce01741174607846e0d6c3eb8d3e8a2b145430346098caa1824675865b19e1182632b865d19d907e60fc8b788c0f3aec1a2409584720252302c6050dde1bb45864605959e1ba456845df8c0a177c4d24605817a02fc4c445fb8a36259a26bc4d7138517ae28f852112a1177e05d8a388b9f144c4ae44c3826215642618df48b6f16bc2fb45b38082372a2d3c3c50831165e11b86328b2b2e4462a81fb18e5164e2bd857f0afa03f46cd459184560c722c7c6070126061a2c6c2a70526263a2c5c2a70526296a2c3ca6915a21a1c56145838cd235022c0c5070e3d1586682844780921062023c447008e112a1ffcd7107fe20e465c439187120e42284c0a1025704d409540a581420292275c6291a51134e27984d289ab04d43e743bd8332067c46983bd123110c67478c1316350ef61b3817b077a234c0cc8431185a13543e689c289ab0df40cc82370d7a18fc26a84d793721a1c4ce44d5992a036c07080e317da2f345d486251b8d04ae0958016877b234c21883bd10e206643e684bb93861ba44e04497825604040ab43bd88620ef4730863106ce34946aa810b062e11a43a485070a0a028400b813502a6018c26b828185021fa21dec4310f9a0ef222bc4f308ad0ef60cc88d31386066468388d3135e10c4165819911a626e40cc88d313220664469899d086221c40cc88d310061ffc3c889c1077a26d2235c4970689115e00b82291ac110c646983e983460a660cc89aa812b028404a8509053100ce1b3803281ff035406e86ff160213ac05ac0d508ae037469e83e9086202d42b840eb81d61dcc360857f01fd115e06a80dd0dfe0fa4218c9bd03322c0206ec45701ba0fa602880d4848b12bc3608669048909667078d9d04b22dbc23540a5814a005a1dec547017e0eee32187b681ab2c1406a83bb077a10c425d84d506360fa225dc0d5077a11ce51482a1160510c62c18ac6881b0e0c5b543bd87761f4c1de83bb0d3603542398ac6877b10c406a43bb9602035420684bb077613ac1ae8c3b07d10eee1dd8a27051a29421ddc3bb033e24a4146893087770ef41ae8d2f03320eea25dcb01097613ae0cf896c89772c042068561081a0b2c25d84e5185a06644d989b7133226c42a386d2897713ac25d840c8ac31b9c75e440d881a2b1c2c081971375103620685608b070a7c5144561958e068c0ce896a886310c4563440d81aa103414f8ac6881b103451484e5871208dc1b3826f094a12dc0d4802f1cce344a252c127020218e2206c0d5086203542068a0f06ce156c70f8e7302ee04fc1c244098b0a169206acb050b161024272855501aa13d440040d5894a161c06a45499c760e92272c4a50ac205ac20480d50df6347c3df8b2b09c912962b08583081212942a480d48b1313e440044a5894a16242c5c5830ac1162620480d50e0215840b5837f1d422cac61b84e58166139428e863f178912962b084a50b0706444de44a5881203541bf84a48ac325b4204878501a915261bf83ab094b155421b8e930cdd03961e4849c81ab102406a80e508af129456340e5958e067434d81f301ca25344b640e595ca03945788c3512da004451440d5958e067456380d5081225b437b85d308ae12960cb89bc88af154c1c68e1f1c42206a06ac0d501bb2b1c0ce896c81ab03540728ac681ab10242528457032e26f42a98d57071a387c73181270ac2029c06a84c90c7e147409f8bc501ba2e3222bca3b08ae2b12252c5530a66341c14c84a5032e39cc4de44a59aae28ec5628a6315620d442a484a488132c040cf896d0b060e3c20482cb0b0f0df4684863f192a147628e8a828b072c042c0c1a3158d041e2f881070edd09be1b3826e88132b1c2048b0089230d4c6f784908abf074c0d98bd28813067c4b68199137a06642af83a906fe156c70f8e63024e10242bcc0a71a89159e24780fc881310242b0ca5315ca1284514455f937a12ee438835d097515263218aba8a3b1a1c57c450f8df23562208c549082113b61bf876489d706644de44e589ca027404d892889cb286404c89568977387c093837f0ab6398c2de8e1d02ca11e41d684971c420d1462f87730963)) (q (ReplayFast.packedGroup 6 0x11e70f8127071a156c73188d300a2059429e80f31612029c036851709fe1f7c60b8143027e12146a087030cd6106c023417f953230d4502413b8b3a30d455c410f93fa29e45378c35150103ae079838902ca34f429f813b06d604046e4823b068a19ec12280ea81e725340798127088600ba079c389096e363408084a50a1a03ca00cc0dd01a60352007c19f021e1bb4007895512be006461a80d312d1043e0cf88d30a8e043c069817e80bf136c21085630f8e1e443cb84591c7a167a007c521033e156c2de8e1d11a602e4007894312c600642a280d312d2196c493830d12ca143c58a892f12be190411a828d00bd003e4698547001d0706351859f031f1c3c3e58562801f234c007817f81aa1514006893f0da625da007c00f021d05c611484fa821f068c4a7405f86ea017a081c303051503262718be680bf0f6c1394019833e068c4a5400d8dd20aec2ae8019001a0d8c6aa8631021634943a485050e0a0a241c482531a3a344c0f981eb1b7a010402f87510daa0acc16c405f86320be45c9865d0be23812006c0190dd20aec48882890712094c06e864b0b7a07cc70e8d4101860034087805f0daa032426c84df123608a4081818f033e151a064c2bb12220a242de8e1d0712094c0f9864b1a82017c36a855b1a0636f470f8d83021e00340618e890bae15740648e3b12de05fc0b8818f859e10d20b8cc1702e105fe3d6817f0db20f0c2cd88f682ff105448d859b0dc105c60c3854081930aec48882890b7a38741c4825303e6192c6a0805f0daa1eb408780c90c9635046de855b07123944159833502e209dc60982128193192c6a08dbd1d120f1a02fcb931bf6077c6b3401985761a6437481990aba0e2c00c83631aaa1c0c37f8253041616f200cc38b0aba244412985bd03e6387406487ad0daa006438181eb016e36f46d581fb0076063a00cc9110b7a38742ae80c90daa1eb40f9810f0716094c2ad805f1c7625bc00c89111c3e01b42ad86d9038a397420d86e11235017e36a855b0716017c0bf40c99c3a07cc1c582531726032438181eb016e19dc2f140c98b7a07cc03d8319020607045c9810f1c3e156c1c5868f0d2a06ac6a08d030192187411647058dd20fa237fc1a313551bb60cf89268dd30aec61686988dbf0664361432d865a2ae20b4c31906c60abc094816902660be400b465d83823aa22ceca0d09b6283a2a3c65b12d90d9651484db14450b5e00081cd139105a60b4854680bf0d94061805f07121b540b8859d056600ec34a82d68c4b051c70f40c986ca156c1c48c1308f6032221ac55b1b7a0ddc2d38c130b36359c21a45a781ba169c31288f709be19740ce89528c4b169c31286b989be171a167c2cf102918964eb819d1239040e06180c502050f1e3a883c71ca1182e1ff89dc83d7156c0f584848823151420841f19b7a18da0c7c60b031e07c4305448999be127a19fcd5b0d5907ee5c081fb17e2328216ac6250bb9082e1c48165041602da13bcdbd09121ae2105c48504ee193c10542b3867e0acc0d5827e81930e240b2857701920b5236ac27b1c7e3782036c06d0b811b464e086ef13551a6670086988d8f0c5c59c46c3833e2462359c08b002d1aae4d586ed13851a6614483e88d0b0a240cc8990833726440cd8a408207040c0ae468394821bb452e428983460a2451b8e69148112c63748a8c88130d7c6974289851210240d184b114d20d6c2b3ce1d1c3e049c1c6855b1cc616f40b285f913ca0d1410a856689630a244388698851310240d1868505121acc0698683033e1aac49242898d0a156c1c68409034605940288d1d1c3e049c144835d0cfa0d1425880fc851327e45338a6b05122982342c4090d8210240d186848d031a0407e46c1833e24fa359c19f126d1aae4a0828912711a662048697834629a2342c3a914d11a0e0cf893c840b081436682128b830ddc2e08d408cfb16f42ad838d1b321d3c6818d40881339a4204466f92ea2584496828912ed10260d1855b071a388c6e743db87b61d1a142c55b071a059405b8485050a102232ecac709be2aaa1edc3df07b6342c2b1465b89b6259a211c4db09be2aa2142cd7508460a122fdc0371bcd148629085fa8cab27946eb46518dda25da1a7c6a90e3a1d2217ac165071a02dc24285bd05ea387a13ac6e71c6d090e156834f0eda090c3a68eb4832714d40c942438d761dac3b682751a1a090a322ce290af634e2079c33301e504f60068009027918ce1b6834485eb1d3c17a462d9746171c1fa8b9c8873261421c899a8a7714dc319444b8dfa218a224c4f30c89034e06985bc887306cc4bc42078892112c1e48425002d06be316853b0c9a193c10381ab035e016423286830db61e3c24f8341087101161b5853f164e0112311c3110c45191618c8cfe8c470abc73f454f9b22279a081c103021e005a1eac60f1d5614a4757434d8842188c6ef8b4a86430d3419083d5168503062a780c08c7b014412e46398e023a820bacd4f163a05d4303463386d21b5434b8e8a8c5f0da431785ab0da9189e0b183670b2d09c63a28270864f1d5c213429d8c220c9c6f7829c8c4b08ec00b4621860208b230cc61912e9186e37387828c331ba44bb4605854228522fcc55b071a385a0bfc213182605fa2a3c23b0a8d0f1e19f833505a90a7614e833c80ff0f1c03f85f30831) (q (ReplayFast.packedGroup 6 0x6e00c801b001e0b2c069819f00bd006e00c8059001e0b2c05985bd1c3a034c1c6855b001a143c0f9863b070a25bc03e807b007617f436a820505ad00661c6855b001e031413c80c5015e0e342ad800f02ca003400c85bd0262180c23184cf003627940be8069036a35fc0658d97012214dc319401980b20064072800d06da02cc06280c90b7a3b044f28e1d071a156c0b2849503f612146a0805d0c9219ac3a7834501fa15fc0c181f7020a25bc2c841059aa60b5a064c00d01ca0db406280af071a05942ae830f191a32642de8ec116261b5c0648c97025e12b460340e5818a016405980e50de2040e4ad8bce81cb02cc187895b17810316057855b001e00342ae80c51166098429c810d1a3a07cc11f8043093a126423285a103d5031646981030ab6037c2de80c5001e030c08280e5001a02bc0968e1d03e636f401e8de5093904b602c811181660e12081c1af01cb003c0728103078a07ca081c00f015e16f408184630985040e00780590a6e039474485bd0206350406285c1022200f471a81a900aa04a46de4111815e00646a08e1d1b7a34cc35c891a8207156c0b2858f0a2e119c23281a9079606aa072c00f0a6e02bc07285bd0186031408285d5093204b46c040e5801e02bc02c8e890a6e02cc00685bd0186031408285d5093a12642e086930d1a119c0d581a9016e35042d88d3301ca00ec0008609039a28c2072cd41016e34cc006800f093a16c40c9860915b502be02c800f0b7a02bc32a823f00b2003c27b855b071a38ec08180af09de006431285bd02220394006836d03c9039626c86910a8a158c3e387910172156c0b284851a821904335848b0b1e039424383fe81cb2b5415b8ad2815f040c00784ef003215142ad838d1c7616f431284d900b20594006855d03d6030c06286a301ca08fc29c8d1d1c3e07cc68180411b7a046c02181871bca012c0578c130bc2117c1168203096a0b1c0c740e580b20392088c55d0ab60594006863b0e0604ec67b80b70186104c2c78eb1090202c40208bae8207016402880e581660236312838480b3016470f81270ab60e3473185bd1c3a034c597800f011a059400680e502fe144c2328b330df2040c0f98de7143a19146a08d0303e1040e2898111079212746a88e6a81cb387c0078535071a156c0b2814301ca2c247108517090211fc27440e580b2387c0a1855b071a38ec00784f70c4a2cbc03685bd1c3a034c29a800d0a1e07cc1e480e51a0636f46f28637091103962428d4104f6097c0fc85fd0c150166007855b071a023402c81030b79023611f80f31c4101762c1848480b3387c006800f00b20db4072805d02ba02341c68165025e049c0fd85bc811b0e342ad84851a82191c334808d1c3d057602e80e500b20064007855d1c4a0c3c1bb8703050a322c64f812f0956302a02ec0e5001a01641b6838d0ab6003c2ae85bd1c763b044f28de70276079429a84851a8219a4335820703ce01740e68283139104ee187870319310396006805906da0e342ad800f0aba07140f58377038238dc072843f0186031408281df0c5619dc6f18de50b7216c46de81070276082c60c8de702ba0bc42d341c183d60db41c6855b03810716006805900321514007855d09b216f406180c503d6041410981c50f8d084e2b181a30bd504b62338228811b14d40b2812f025a049c0bf82071d320232105ce391a9907960f28e1e83f716146bf8c2683cb0e340b281811c35077e29a849b093a119c1e4839081cb0594097812d030236f41a28de504760414072802e838b1e5c70f86a30a6a046c097802f096a36f41e4845f1bca127a0e0ce1f0a6a05940968127030205fc2bb83450a2608ec082802f0792127473b8444835f00341b6855d0e060bd2087c12f0e0d016670f805906ee003c006812f030216146de81af0a6a0e342ad8165161236ec02585d9021e02da0d7c127025a3a242ad816503e604441e481af02fe12742898465035602dc364895c835f189427b891b032734cc1ff4059801e003402c417f8a6a145c212819280b312143788d41071a156c70f8e1d024e01646dd84e301fa043a02cc4851a8214d40f9864f0c9a04441e48059035e127c36585ce8207040c27784630ab204c42678535098601a406583c11be1040e27784630ab204c4267838903ca130c03480c3020504ee27b8258821f10940b28d131c4202446d68a1c8207041473c40a7995e091c639405f8cde24d2007c00f11a602d42a280510aba011c413805f014e040c5278ae1021e20241ef856309420d92081c05115fd029e081800f11a601442ae804700be387c08d8e1d001a2bfc570817f014e0d7461d81c30002288c0d989e0814f043c3ff832f0aba07ac3518427014d043e4c98a22814f04ec053410380be1574007804700a2003408740a7865a283202fc55d001e011c70e88d3014e19f405a8e1f023616f405c838d00a2156c0b2800d1c42017c1ae83a918be0d143b98181091d017e14481c100be068c1a1405f89b6151428d805f0205070626d85450382290c4f784831495070626d85450512146c02f86d3148d040e28d85630da61f4450f8ab7152e1dc408140a78aba003c0238e1f0236234c028800d03e602d408484db0c7e029c1ae83a9187618ec0e1800109da05245fd8ce30ce6339a053c4db0a8a146c2ae81c103d5) (ReplayFast.packedGroup 6 0xfe006805106a21af435d80a90576387400180ab0dce00fc1ae82cb0c7e0aa40b88567145e18ec6cf8b590ffe2b9c3c64171801a000c3738aa315260c7c54d41039c3e040c2de40e78cf2039a05ec297159d014602880a91c3e16f405e810389fa015c0a1808b099102f605480510946024e70f8127071a16f4299855502c638846dd823f0126145c60b848f01f502ae006863c80a302a40068051161502a60ba85331baa05c40ba80a9015613d408b85d30dce27044c8898708aa26d2055c171017a16340ba85530152128c4e08373132226e437584610e2e02ac4d68589020626ba055c9b91006201c3a088050f4214943438cbb089a11dc07a82bd0772132412689af0156261a0bac00d137e05c60cb80bc82af1af412e40bd82ae09240ab824b01f102ee00680bd017629220b3c00d14ad055e0ab87851482055c3c289ab02ae1e140ab85331a6202ec0ab80a90d7a0aec2c3863f02ce0c3c3ee416795862b3c076c52508c2071c04b8d070d762ad430780ec82af00344df800d14ae003400186e70152055c1658ac9022e059a0abc1570151059e50884551579055e0068379017615340b080030dce0d4435e86bb0576128c0b18acb160e2bec154835d052e149440183810ffe2014405872b0e860f3c08e81851542046c18981d10ece08cc11a8345145a0ad468387a502ae2ba44f380f5168e1ebc10682c882af0b2c62f815702a602840b84139801a26a2098c523101904be0cb89c2815304bc4e18197015104be6a4800d135202a2082c00d15f503e60068aca81db203c55f40a981da0d743e280a881db2b440068d491595032e006800281531e1402cc00d1615006e37e844b0035007611b83831ada34d40f181e10272096a007c367014a34a2006c0a9003a0034065838d00b20a240b3800f0b7a06a47308dd08197003c1f440a980b2003c34b405981520164007805107d1016602c835101f20aec00780a903460d9c0bd801d077a03742a2851f104a161c3d983ea8153003c6e8405d846e0e2c3258b1c80b3003c0d18ad0801f016461680f9001e016402e84e50d81017602c8c2d020a003e02c80cb07020aec00781651096387c2de80f906b6072c2cb82ef030203b46a081a90b260514272864d00ba18d4043405d81520e12007c0590b4a0074097800f077a10440cc897d0d86045c4d885630f92343402e89b8825f03e468386de807f16f429e803f1c3d04b611b817480b3212c02c8289057603e41ad80cb0702043e70e8e1f024e156c73185bd02ca17e44f28345042a123c087405981f21b7c1658381003a0ef406a854500b206644d889b90da634244ce40f9803a003a065c01d10e2003a00ec0f90196066400e86e70aba13ac17b86d081f3032c00e812c8197068c00e812f0531007600e86c701f100760658199097603e41ac801d0dce3a0414440f987020e6c065801d01f1032e30d812f003a39b4065412f803a1b9c71b828880373a7c3c4833b003500b604c802c819305941b38e6304de129410a401d803a1b9c2ae80c909d604bc17b812d833e04b2097c01d01920664368412d92ea1bbc4a740c9803a1b9c0648a551096067c30c40c9909600740cc84ba803b1b9c06480b70c8212143518e37003a0ea44388e1f033e24d40978789125a248c4a2827102f103260cc801d10e20e0415d86e7136a261c0cf891906ba2f7428883dd019a264418d8e57134602fc4bd81c30abd007637380c90346007417b8dce803b032415d812d06461b9c0cd89111166142c29f836b003a12ba096c2650346032406685df0332244416988b917b5032615d86e70aba175c0cf81a30332032435588d31c6e156c24280b7071a38746dd8e211c3e16f42fc80d50d0611ac3518641092a2a440be8dbd001608fc08d818101720d141568375008e2b0c0968367026217d404081830c4105f654886e71c6e1a0c23580bf05760c744ed829103a60c145ec4179860a0baa07bc69d01ee05e20aecd851c0d04ee09587bb002d04c6176859e81f312c454440859abe1de40348084813f03e41dc8725013d04b62a2812d0f561c4415b845b07b22a9a096c4230a8a12e42cf83d91551043636b84d082070a544da40fd8a961a7a078c27509d50396375832081a70e3c2a740c98ca2253a02fc34900bd03163428a34815f03c43404045871610c200dc3691d71003e0cc80af001e0b2c081400f8332003c4c3819900360114072824b015d01660cc89c2808b066400789c1001e02bc0728059001a146c069835d133a011407e84f301920c6c61d8497132203144b940c98c7e0d740e1897b01920a74737863a81fb03544d88545061901660228058818b25346a280a308ad0116057800f06be03f437e87c301ca34ec5758bdd07ba3a140b78199001a01144ce842f12f6264406289a281fb003405780d301fa0392082c199133903f61d880fc8207003c36140fd9a7634f429f86f516720c944e9814f0296361410b818b0839034e00787590332003406984e1001e270c4ce87270da5034e05780e509c2157413484fb01a5039600786de81a71bd467440cb8332067c48740c99386270421789b90c221a1c62340c583a6307a057c1a3001e0a62048c68715d9017e1b7876080bb200c4e14059801e270a00dc00f1371006665b89ac801f006400d86f9001e016416580b30205)))) (q (q (ReplayFast.packedGroup 6 0x4b60068a708253003453e411f801a299208ec00d150d045e0068984822b003450d410d801a28aa084c00d138d041e0068978820700344ec40fb801a24aa07ac00d12b103ce006893a81e3003448f40ed801a2bd2074c00d1489039e0068b0681cb003457940df91a2346a069c02707a616a411540c787161da2031c063023d02c60068971033a2b2a056c54b08c213741ec84b2806700cc01080ae815702ac05640af801a2d32052c00d126501de0068970806700fc00183190066042c05a82b10e9209bc05080a5025601dc0a940ad971a035c5ef40a98a66000c69680b4811f02a43028ace80f3155c1cf80e680bf003421c405d801a2b6201fc01108f2000c05a8b2f06ce00fc11b837d187630e43df85150c0e0284095805d025a155c086405d802200fc1b38c3b000602d416584f109e6017a01fc003016a20b4006808f015a00fc0088003016a0b2c134805f0c7e0aa400180b50d6e155c00883810fc609a423c8d07165e0d9c0b18ebd0eca1b9c180805d042a031c64a80db17d90176006813500ba01e40aa81f501ea277c4ea89cf13d214a43f5408f815a004423c8003016a2cbc3d284d50672023a056c011000602d416584f3015a017e006826910e218fc154805e811f023c09d40ad80220e043d240ab81c6036c5af4095826a05340318d010a0e07f201fc00d002211e400180b5165e0b2c134838110e218fc15487a500be13cc269803f0202005c047c0cd0129017e00682e70bfa33ba02ec3e100f2158201fc26f06ce34040bb85090b01004600180b5105a004200fcc9d01c62ec2008c00d000602d446985b48007000c01f8c2d001a017c0018d57007e007c02e836302f602ac3a486a9071234942828d131bae010408a8e0b1d0a004408584a301be17046818dbd0ea20d3c16c8e3b08f610643708ad880bf00340018d570b6901760b48622803f00440018d57007e13943a4805d01d500466aa800380061e14008803f01e6007a008c003007e1a6c0088005000614cc01f8d490aa629a42b786e7032e023c0f981090992025c02f408f933e25fc4cb8c351329017e5468a75151229ec21080e48023000c01f8011003f001409c8a68802b15541d74005800a1b9c001800b8a6636ba002c0030f0a000c01f869b000614cc69880031a92001401f800b002a065c00f8a9f13720c0c27280f31446040c570401f9006202c3b8801f09ca03cc047805f01530a9c14f8a30811f282454a8c351539007e4d189c1054e017a00ac003000a3524005803f1586200c3ff8015135613940798a15156a30d455f40158e562a442d1811c801700fc5688349154a2bfc586830306de0a9c1cc876d079a065c4e184e501e628cc5768af7013a184c09840058006001400f80030f62002c0cb89c08017000c005801f1a9218fc00a87b10a660a9c056819713721a1c04780f7085e30a2047c7b10c22154c01f83830a66128c0b181dd062a02a428b808f06660cd417d81331ac60a1c36b856e815b065c4c340158aa600fc1c187b10a66128c0b18367046e02b40e38d071ada005407d8517039e2c7200fc003000a000c3d889ab0a9a0584567800b0d76154c6a48533007e128c0b1863f1586161c00f84610a4a200c50a87ff0542098c20f8517015203dc0ca89da815304a40ee8315041e03ea047c5330ef634040478109016210f4679401f838e341c0768097155e0f5455c400b800635243d8812f00063524568400589ea0682001c00d150a0014125800d00061af400282cb0c7e0aa401f835d1876002c0e1801d001e0a6c0ca4003801a001402c86f50005002e006800b007e00141ae8c3b06fa0b2c0b182371a0e11e427281cb0f7e181c18086e7068a0aac05787cd015204b415483510c9a1b6c0e785170a320fac40283cf058a06c412d801f0b2600546da85dc81531f3402c400f801a279a005cc39000b003407c80e9007e002c00280f31351002e00686bd0015001600680051d3a03e407486bd001e0aa45748103022e28b2007c00d01d203e40028e9d007e003c069800d0d7a387c0f5811b0d4603c414f810301522a4a078c00d06a2281c50d84270a521f643aa40d3801a0d444d0801d053e040c3ad839915261404121400f801a001474e800f01f203a401f84e506ce0d4431382ab00ba35bc69481b10c1a0b1469b8da6800b003401f800501e616d2002c005001a03e407486bd007e002e07889a8800b003400780f901d200fc005801d000a034c5748103853e185404e8329132500760068a2c8017002c007c00d02ae03a2002c64b0716077418a8005041e09fc35a823b020e08f2005c03f0c96058c1b3823709ca189c229801d00ba0ad43f0800f00161f546b740eb8e06032a074c00d007e032427280eb1615039e29f8163095e274c6c280e901cd02a6193805e808f00344df403f81521e1405484a3008e02a401f81030152355c01f8139832e2672081cd5714d102a605485bd1c3e040c3548749075a1952081c00d007e2a12064c00d0b6902a601f813901f20e046848093801a2a12028ca210c22183c50b403f894602a401f80478206024a01fc00d14ae003401f80510d7a02a415d8e1d0ab60e3414981710dce121471080c9047e28b402382a9046a2d020b8c00d05260e3c15d8e1d1d3a0e342ad83710e2e09e4082403f801a00fc05483a91595) (q (ReplayFast.packedGroup 6 0x196439b8dfb045638ec0a085ff022e1274098804980920a9c2c3413b816a04ec3e9803b8d36023c706818d0aaa00ec2c48d5f0a5e0e246c68015029617f46e98147070a010c04f414b8df61e2201dce0d0d3611cc0ba80b30aaa0e246c6803b01c3051c1c2403b802a05d4059855507123634070881f070a2f2401d807d028a01ec00085fd021e0a0c4f0413b8296004409d414b959e0a944ed413b854e0a8c0ce892081f300cc07c4137970e017463f40098012397a09ac21b043a028208bc5ad0a050396072802d0df604d200cc019022e06444ba413582a215c401641178032045c0c889228233064408c41339296065c48a40eb994603aa098ccd9199203f467340e58022328c072801101d5046e4d2819d122504660ce89a681d724640ce89aa81cb051470f4085813603aa016c179001e005c0728317002e1b34042802d062e052c1658d3d0c7e00346144085862e0212016c017003a0c5c00b86cd001e051403b8093005a00dc6f38575015d0306060813680bb0ff402e41178bce017208ac3fb00b901ce039805c821f137402e410b87f20172084c3f700b9041e1fa805c820b0fcc02e410387e2017207ec3ef00b903b6200805c81ab356c07e406188160182060c38f0021014e02981308163130404f4089951206ec509406189ea072201fc01d027602c40448317007e026c03080d5018239f40a640c18036030407640d5862e30f430a83170136000c06a8749012e0d8c08586310942264c4038d091cfa0f4419c8135086616ec224805c8163022401f816b0309022601f80c90136000c06a87490112383432a403f807e02c207ec4930d5a09f2078c3d900b903a615082a50211039614d801c8173155471d8dd2816b1a6c056ce9102f1028620d819b00b9027e20b83ff00b9026e04d8e690229026e6aa80ae812b0ee402e4085802e062c007405d80ba154c3ac838d010a2aac37d85490ae102161c7819d0022254a03cc08b0709019637380ca808b090430882a11d2900ce00e80178066003c042801706fe00cc03c806506b61be407382a5021e0dfc70f85bd0ab6067c597835b046e072c022833f1c7625bc22387da810b005c0328b2f00660dfc04280ff0df2039402e80e70bfa0f640c94017802e02ba03cc017007f39a4057401788f20b2c1ad803f000635540858749062e02d405084690256005c23e815305020252032c0651d4202ba032c863007d00160328079000902460ce8966800b017c57f800d0e02024426b80050a3a1544278856d01350016002809b8322259a048c70104122b5c5978639166a0eac57c8a2301722b841a68aee80f30034380820900be1a1c56e807912ee149c0c884d7165e18e41d580d51466024423084dd013d01e629980050f722c12032c1970b0d017e0068a8d00be14cc0018d2d0a39017e02f84d7032224fa02fc00d0aaa29fc5468065071238342658d8d14f6147405c811b02ea152c230893f013629d403c805e81370d5c0af85250d76026c21082e50e960e9c1f2842a80f315542c48a6d01fa190421b4065801a155453f8a8d146e019459a8b2f185e02e428e811b00f229d41d58589151229b40998a7a80f301940be893f02be0034617811b151a2cbc28e8b35017229ec53f8461151a149435d800d0842152c15c82db0e221c3c1dd80ad009229b4380820880cb017c008893e80bf06742c3404995122c343438afc8083387c03285bc8037016407381a30342017c00d80e700b2068c0d081ab00be00fc02481690696217436e8ead0082372c16a8389122d01260d180e700b206840d5805f007e040c0d180e700b206840d5817100be00fc31480f1004e0d2c03c804903120c7463c8c6f085a03a2078c1710c520da436e8ead01e2217412d816f04723a8c18e883e81e305c4314804900820954390853b02320c745f98c6f18f611d40824079863a2efa02fc1790356017c03c892d06be1bf42f48191022d017e0d58079013a02cc37e835f0f0203c414d8bb70bd2017a078c1ab02f201e4078835f0dfa17a408341ab9aaa045437e8c3706fe02ba0d0c0e700b21f0c0bc40bb834203e2023c0bb008d068e0738059034606ac575891683572bac00841a982ce0a3400e41a380b210240bc41a18526059a08acd5501610276135809d022901861888060827308c43fd8226823b04744f540f581ea04ba08ec9e10d0e274207ac11d0c222a2204ec09d013203d2098c5c91af503a609880e91c0604e20cfc039097e1b920cdc62d0b8e10041fb8cd28333101c27341958a0e1c2a0c9c5e719a5063e298862e824b1fe40928d190f1d04ce32180fd815a35cc07e405180a22892094ca89023a117409440f381e6064409940fb822e064407d405f80be064407d81b301e5062e00e81b301250616023817d00ed060e07881078322041a0bfc665169101e637e80031a7601e405a417d965e05ea086c297051a04320bdc003016903de16680f6817f02fc072417981f2065c058804702ef000c46980b4826f067403b4061855e000c08583630c62355405a85ed0fd204dc11082fd02a613cc030410382060674078417583fe0042006c00d055105c6006830682d300344e64161801a0f9a0abc00d13e50556006898c829b003452c413b801a2ba209cc00d152504d60068a4c826700344cd4131801a2aca097c00d13fd) (ReplayFast.packedGroup 6 0x31546328c0318ce0b8c185402b83aa075c2e68cb505be3042011c0150b5e000400985ad0b5617cc2bd859903de00ac09181e907c61ca406d84a30046031c02e805317c22fac0ec8bd080bb31546328b7918c6300c02e8c5d0d42319c2e282e30c3d014e0298ba71962069c02e8cf90d423392063cc59198e014c5f140238e721cbc0dc80c70e721cbc0dc80a7196631545c88cb117c2303402e860104da008c65586a11969029e15f80aa805716bc00080130b5a16a42d581ef00561ce439780a718fd00ae00985ad0be607bc013cc7318fe313464180fd00b60bcc0158c8d1b86301c16e8c97098e36f200ac0210b5e000400985ad0b5216ac2f885f30af616640f78247044e048c069872d019e1fbc06a802704ca099c00a80cc804f07bc12380d30e5a033c0138c550eee32a2013c1ef048e034c39887a90e5a033c01387771972336466b82bf00a6195c246861717ca2a245e3842903761c72013cc5918b603f40138c5c81ab15ec0918e090dae099406a8c5518b2319462d8c6701fa172c33a86a718ba0b8c0a38c0281ab1ddc66d8ca919b20b842e68e4681a7029c0d280c79836329a052c2651c1233c2010c5ad0b5216ac2f885f30196170c010821f1c2603a404a80a50d7e02dc32f8b0c816f046c63f40a581a63332010c1ef0be617c400980b70b5216ac2e185af000216b42be857b0aa6008406c80c70246035439680cf014a38246be86e3019a2c44133830f0eee320a063c5f1018e154c2d485ab0b5e000400985ad0be615ec2cc81ef01b603e41f18d5d0e521a841eb85690a66056436782bb16da06e4371872d1c12033c05240f98be2031c2a985a90b56004c2d785ad0be615ec0f780d101721cb406780a51c120ed42788dbc81b3318463286bf15a22c341538c4c81ab07bc0538ca7198a31fc664865f048e0e5415f8088814f00d45aa80a70d8a32541238cf281a3000406d80e90d8a02ee6538ca9020a2e42052c2650b8607bc3bb80bb195233540528cd88177048c2ca40b78b5e00042d685ab0af616646668c69175e00d40dc872d019e031c05b8e0904ca1ddc66e81230d42035205bc6a5016e33ec066805317dd02961cb8762809f1c0c052800c8093004407540319b860b842e68675197900861d280138026009c01840138b5e08942d680db000200c410e85a90b5617c42f9859903de02ec024804f174a2e840db846f0e6a35a41df80130041013e05d80b900ba317467181b70e5a033c0278ce5091623fa05dc0b9198a2e5c62c81b70e5a033c0278cc7091603645f140b9817233045cb8109197102e605c805d020a334205ccb9d01fa2e8204ac1131989021e07c8cc6806308942d785ad0b5617cc0f7800118fe325409b8c8d023611446038031029e2fd2018c4750061014608c813280932ea402e8ce6802710a410e82250b5e16a42f885f303de00040288241061216dc5aa872d019e01240438013012a38241c581bf06ce02ec36e80b91b8d004e2be857b07c635742a88013030e12f42b540878b5a15f42bd8137191a2e1c0828c8307c6357410c84bc809317cc2f8822500a2063c2db84290af614cc29686dd1aba046c2f985f1085216ac2d682250af616dc36e8d5d01d207bc2d7800104822d5439680cf043a16a404a8e09037e0d8405d80870091025604a8b9d16f21c245d34095820a03e40278c5a80a316bc00085ad0b5216ac2bd811701f610b4214809501a204340598051048e046e5c3810519050146214805107ae05ea068c1e91aba3a14068411799222e9408981e901b22fa2089ccd5020a2e92086cb5b020a2f1a07dc6f30b85031e1db80c71c1103e60828cd681d333645d481051991037e2a887b5099a088a06dc00116fa00d45cb40d599d2333402e8bac8137026c02c406d80da0d1c2e040d3975a041466e40c38542198a05ec099046a0a3c24840bb8662395204ec079002e02cc04e8bc0800b001426b40a59a120d6419c8b6d05a2044c06f4079807602bc03c803305360d740698c3b001d009e01d802709f213cc0bd80ae804f01e405d8017017a0d7405280e7004e30ec07440a580f202ec05280bd01c6194c00d86bd0186034e00b81a881870d74165837d1b8234240a8800d0c7e2ea205ec03b015d029603c80bb002e00ec1898c390bde0e9407d8333066a0a3414d80a503060774590840d028e097a05dc4f102f601e405e8151017502f606d80e300f200ec05e8701070a2d74066808b0f7e2c6205ec0e3007602f42fe8019174502f60a5807881771bec1d240b19996336c0828baa80df08bc118806f016102d6354803e80ff07b404f4079802200ec075404b8236065c0c889488077012c312803b0fea0052025c03b002a015c03c85bc802b0054025858b017a2902025c015009601fc1468297146101fe52d82a113ed012e3e9803b802a00ec00b80ba807700540d4402781ce04341508156802b02d400a802181ce0a8415380f8802b04ec01084f90712094c01d823701aa005403f85550b1206f403d84cb01861ec405a8165165a06b40698585030e18d402580270a5a0482069c389035a06f46a086591d36034a010c38904a600ec11b80d5002a04ec0de807b0aaa1ec405a80211b7a34cc09c822b1c7604d2010c03b071206b4129823701aa005409d81bd004201ec2aa8d8d09961ec405a80c71a82))) (q (ReplayFast.packedGroup 6 0x62004c005007e005400880090042004c6a080ea8013008c01f8028800f01340118149007e011c0028007009e0e1c018802700de0062003c007001a002a003c03f000a007c01980230292050c013803f009a027c0338007001100ce011803f09890026035863f006a0022013c1470045009600a8048804700540088094803b0054075400b803a002a00fc013004201da005c015001603aa00ac015014601840328071001a044200ac023074900160478033000a0ecc002808d00f605ec04e400999de33640858ba8800b0174004807b02f602cc002801501d6006e04585bc800b307403c80270009005603d817b00ae03aa004c0150036002400f801b00f600940138068804b05ec01280ea803f006c00a807b0331006e00a807b02f6006c04f8151028e1c6c04a401b808a017a00ac07b02f601fc00a8091008a014c04b4015810e00dc03a8a3d002a003404d85b300350056043803700ea28f403f807b02f61b740418c1d012600ec00f8015009501d603a807b02f6025e04b801e810f01fc03d80a1003e009c05c8043147a01d40bd80ea80ff01ec0bd807f16de357a03fc07b02f6029c0f683e30cc101a603f867080c3021c0bd400586b60e941d1833b10c6084407285a9003e013401f8061080a05742fe8069000a03a2035cb911952042c656406797fa02945fc401981c200a402680430eba0e8472f857f01de0064016843a8033013472f8147098205941a08163066e3654092866700d60524101811d00322d5a014c147098a027a00ec02900390026023804d00ce357c2bd8008814b042c5b14045808a00343ae400f814a02a4084800e81532e140838b8a814f1b746af40a599362e240858c84802b008c07f817b014a03c400a8cd0814b011402980ea813719b400f409181360242049c0931919028e18d80e480f7011c04388d300f603aa00cc0eb0e36006204ec71b01d500ce019801e8137026c66180fd19a5026e0488107022a32e204cc201191d025e01380ea812b387c0754093990603f463f4091998233440818ce08003037c0004007800e0002005c00b0001023e1f68000811316fc000406180c20002043c82d000102160ca800080f7150c00040798c72000203bc3b70001015e02b800080eb1ac4000407390660002038c7d3000101a60ed800080cf2d4400040659802000202fcdd5000101765ea800080b737b400040598ae60002029cdd30001013e2b28000809b13d4000404789e20002022c52d000100fe27c800080671bdc000402d8aa60002015c6f3000100a62aa8000804f1c0400040238df6000200fc571000100762b78000803715ac00040178a620002006c52f000305e40068017070a0004056837f1ce9000600080ae802f0004057800d02f2000404e80ad02ce006c03c8179002e00045e085fb017e2f6a00dc179002e00ac00e4001804605e400d8001059618fa000c00102f205f400d82cb004d00060bc835d1b82008c0bc8001003601e4165831b0051003e0768c86801b05e406586f5001a007c02c8077013205e41c080cb00f2003c15d806501ce14ac1a986110922201c404825704661d043f38713067a093c0b982bd0586011418d839d03060d14061855b1c3e0604320844e803f00cc0bc400d80f205e400782bb0196000437a82cb001a18fc1c08b8d0eca0c6c016400f803e021400f8017016a01dc0c8803f00ca003c07380bd003900fe18b8e691cfa055200fc00f0d7a030403280e7023e01e400b812f01ea007c03b80f3017a0d4c04c837f1c3a031440384910e821f9c119824f018606c40bf864103e6390c2f28deb00f60c6c118401f801e1af4060811f002e03d4097807900ca0d7400082cb0252201c3a0801f018a0df461d8765005300b4006863f1719007e00b812f06aa1284128802b0259003e04d8092800305ec06b80e317b6000400f84f3015201cc007401f86ba05f461d80cc800302a400d8001059601e400b803f001a18fc64a40019a8a028c1ae84410bb6341c29e80a900e2006c16586a900f20404095857902b6135407b800d0c7e000460480ab003e00a4033806903ea314403a8c8880370d7437a86bd07460dec02380cb0ca6006a023c6f50015009e0068026806b0b0402f40138bfa004c69940318656004c2fe402b812e02646a28076804f033403c804717bd001e27c84f5000d008e0bb86a9007e005c06440218ba217f400985f6802b043c0488ac2802716bc00085ab0b5a17cc00a8e13043e03a400980bb057e16a404a80b7048e00842f8802301621b5c013865701ce1bec1c98088804f021c5d340238b5e00042d585ad0be60054709821f01d2004c05d81ef01a21ccc3f685a9016e00842f885990cea0afc345868908da1af402f804f03761bec0474015804216bc00080130b5a16a42d585f30af607bc00a8caf198a33cc63080350d8a1cb40678023024607a45d28be9034e014c36b8cf48047004c2d48015195e16ac67985af000207bc2d68cc5006a1b1439680cf18c217c42f98cd500b61ddc013873d0149005601080130b56005401186d7005631cc6268c9503de320c64b805b006100ae2f880231c12099401086d70b5e000400985ad0b5617cc2bd859903de048c0f483e31aba1ca406d84a3009a017401587390e761cbc17f81b9014e32cc6068cb50b9a19d417486ae80bb) (q (ReplayFast.packedGroup 3 0x6c0174001800e02140088c7300c2003404080030012005403982210002026433f4013800e323403084a9192e00e404c8922801b004c006800700b5004e0018009000e01ec6468c8f0016041c01e8055190615ec0314011828a008a001c015000601ec06e40038006007400380110b5a00f402c80528023128c25380070126128c25380030012001c00a80050102103c6468c7f17ea320c23884a9010a325c0448e531b7a3874028400b991a31fc647816117e9002609f8022800f001c0158007002e002a003c023007e01340238005000e00240088021002628f46a0813c8023008c01f804d004e052400484c10462) (ReplayFast.packedGroup 2 0x12838d000e00ec469806d0002001402085bd1c3e049c6c080030709001601680050062003a001c0430d65000600380090002000c0054001801a100c641800917ea00446398007191a018403e808100060054011800101ba12a40098c9702da00e45e080990cfe))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20981 : (runProg 6 (evenMask 217) (s20981,get4 s20981 0) p20981).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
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
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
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
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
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
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [12] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6537 := (m.poolC false [33, 39] [12] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [12] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6617 := (m.poolC false [39, 57] [12] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6677 := (m.poolC false [53, 57] [12] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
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
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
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
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h40 h60 h76 h80 h88 h103 h104 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u12 := (R u76 Z565 76)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s20981 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3874,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z998,Z5439,Z998,Z998⟩,⟨Z1838,(R (R Z7312 u40 40) u104 104),Z1838,Z1838⟩,(R u49 Z2682 49)⟩,⟨⟨(R u76 Z187 76),Z4356,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R Z1197 u88 88),Z5636,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2165,(R Z7651 u88 88),Z2165,Z2165⟩,(R u113 Z2939 113)⟩,⟨⟨(R u76 Z486 76),Z4703,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1413,(R (R Z5854 u60 60) u124 124),Z1413,Z1413⟩,(R u45 Z2301 45),Z3310⟩,⟨⟨Z724,Z5211,Z724,Z724⟩,⟨(R u127 (R u93 Z1583 93) 127),Z6817,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,(R u113 Z2509 113),Z3647⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4159 u103 103),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1029,Z5490,Z1029,Z1029⟩,⟨(R u45 Z1873 45),(R Z7501 u88 88),(R u45 Z1873 45),(R u45 Z1873 45)⟩,Z2770⟩,⟨⟨Z281,Z4451,Z281,Z281⟩,⟨(R u8 Z1217 8),(R (R Z5699 u60 60) u124 124),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z2188,(R Z7677 u88 88),Z2188,Z2188⟩,(R Z2998 u124 124)⟩,⟨⟨(R Z534 u12 12),Z5084,(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u29 Z1470 29),Z6350,(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u45 Z2333 45),Z3427⟩,⟨⟨(R u16 Z793 16),Z5253,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R Z1655 u80 80),(R (R Z6856 u40 40) u104 104),(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u49 Z2528 49),Z3710⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4202,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1095,(R (R Z5539 u60 60) u124 124),Z1095,Z1095⟩,⟨Z1968,(R (R Z7545 u40 40) u104 104),Z1968,Z1968⟩,Z2787⟩,⟨⟨Z320,(R (R Z4544 u60 60) u124 124),Z320,Z320⟩,⟨Z1323,(R Z5730 u103 103),Z1323,Z1323⟩,⟨Z2220,(R (R Z7741 u40 40) u104 104),Z2220,Z2220⟩,Z3180⟩,⟨⟨(R u76 Z594 76),Z5125,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u93 Z1494 93),Z6542,(R u93 Z1494 93),(R u93 Z1494 93)⟩,Z2381,Z3531⟩,⟨⟨Z923,(R (R Z5307 u60 60) u124 124),Z923,Z923⟩,⟨Z1749,(R (R (R Z6974 u40 40) u88 88) u104 104),Z1749,Z1749⟩,(R u49 Z2578 49),Z3739⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4243 u60 60) u124 124),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1146,(R Z5600 u103 103),Z1146,Z1146⟩,⟨(R u45 Z2084 45),(R (R Z7607 u40 40) u104 104),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z2858⟩,⟨⟨(R u16 (R u8 Z367 8) 16),(R Z4635 u103 103),(R u16 (R u8 Z367 8) 16),(R u16 (R u8 Z367 8) 16)⟩,⟨Z1369,(R (R Z5799 u60 60) u124 124),Z1369,Z1369⟩,⟨Z2253,(R (R Z7797 u40 40) u104 104),Z2253,Z2253⟩,(R u127 (R Z3260 u125 125) 127)⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R (R Z5169 u60 60) u103 103) u124 124),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1531 93),Z6747,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u16 Z2454 16),Z3585⟩,⟨⟨Z979,(R (R Z5400 u60 60) u124 124),Z979,Z979⟩,⟨Z1800,(R (R Z7120 u40 40) u104 104),Z1800,Z1800⟩,(R u113 Z2616 113),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3878,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1002,(R (R Z5451 u60 60) u124 124),Z1002,Z1002⟩,⟨Z1854,(R Z7340 u88 88),Z1854,Z1854⟩,(R u113 Z2720 113)⟩,⟨⟨(R u1 Z207 1),Z4364,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1202,(R (R Z5647 u60 60) u124 124),Z1202,Z1202⟩,⟨Z2174,(R Z7657 u88 88),Z2174,Z2174⟩,(R Z2968 u60 60)⟩,⟨⟨(R u76 Z496 76),Z4716,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1424,Z5864,Z1424,Z1424⟩,(R u109 Z2315 109),Z3319⟩,⟨⟨(R Z772 u80 80),Z5224,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1593 93),(R Z6822 u88 88),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u113 Z2513 113),Z3672⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4174,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1037 u88 88),(R (R Z5496 u60 60) u124 124),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1924,(R Z7509 u88 88),Z1924,Z1924⟩,Z2775⟩,⟨⟨Z292,Z4479,Z292,Z292⟩,⟨Z1223,Z5710,Z1223,Z1223⟩,⟨Z2197,(R (R Z7697 u40 40) u104 104),Z2197,Z2197⟩,(R (R Z3022 u60 60) u63 63)⟩,⟨⟨(R u76 Z541 76),Z5096,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u29 Z1474 29),(R (R Z6371 u40 40) u104 104),(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u45 Z2337 45),Z3458⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5263,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z6860 u40 40) u104 104),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2549 113),Z3719⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4211,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1111,(R Z5561 u103 103),Z1111,Z1111⟩,⟨(R Z1973 u104 104),(R Z7567 u88 88),(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R u127 Z2818 127)⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z4580 u60 60) u124 124),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1332,Z5743,Z1332,Z1332⟩,⟨Z2233,(R (R Z7745 u40 40) u104 104),Z2233,Z2233⟩,Z3195⟩,⟨⟨(R u76 Z601 76),(R Z5140 u103 103),(R u76 Z601 76),(R u76 Z601 76)⟩,⟨(R u29 Z1501 29),Z6574,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u45 Z2386 45),Z3543⟩,⟨⟨Z931,(R (R Z5324 u60 60) u124 124),Z931,Z931⟩,⟨Z1756,(R (R Z7009 u40 40) u104 104),Z1756,Z1756⟩,(R u49 Z2588 49),Z3759⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4258,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1155,(R (R Z5605 u60 60) u124 124),Z1155,Z1155⟩,⟨(R u109 Z2122 109),(R (R Z7611 u40 40) u104 104),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2868⟩,⟨⟨(R u65 Z434 65),Z4659,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1380,(R (R Z5808 u60 60) u124 124),Z1380,Z1380⟩,⟨(R (R Z2268 u12 12) u60 60),(R (R Z7802 u40 40) u104 104),(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,Z3278⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5176,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1535 93),Z6795,(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R Z2482 u104 104),Z3613⟩,⟨⟨Z985,Z5410,Z985,Z985⟩,⟨Z1815,(R (R Z7147 u40 40) u104 104),Z1815,Z1815⟩,(R Z2650 u60 60),Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4126,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1006,Z5459,Z1006,Z1006⟩,⟨Z1864,(R (R Z7375 u40 40) u104 104),Z1864,Z1864⟩,Z2749⟩,⟨⟨(R u65 Z232 65),Z4402,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u8 Z1207 8),(R (R Z5660 u60 60) u124 124),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z2179,(R (R (R Z7662 u40 40) u88 88) u104 104),Z2179,Z2179⟩,Z2982⟩,⟨⟨(R u76 Z500 76),Z5062,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u76 Z1442 76),Z5978,(R u76 Z1442 76),(R u76 Z1442 76)⟩,(R u109 Z2321 109),Z3335⟩,⟨⟨(R u16 (R u8 Z779 8) 16),(R (R Z5232 u60 60) u124 124),(R u16 (R u8 Z779 8) 16),(R u16 (R u8 Z779 8) 16)⟩,⟨(R u16 Z1620 16),(R (R Z6831 u40 40) u104 104),(R u16 Z1620 16),(R u16 Z1620 16)⟩,(R u113 Z2517 113),Z3680⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4180 u60 60) u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1041 u88 88),(R (R Z5503 u60 60) u124 124),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R Z1946 u40 40),(R (R Z7523 u40 40) u104 104),(R Z1946 u40 40),(R Z1946 u40 40)⟩,Z2779⟩,⟨⟨(R Z296 u72 72),Z4527,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u93 Z1286 93),Z5719,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2210,(R (R Z7708 u40 40) u104 104),Z2210,Z2210⟩,(R u127 Z3038 127)⟩,⟨⟨(R u76 Z545 76),Z5109,(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u93 Z1484 93),Z6426,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u109 Z2358 109),Z3491⟩,⟨⟨Z883,Z5283,Z883,Z883⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6866,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2553 113),Z3726⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4224 u103 103),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1119,Z5572,Z1119,Z1119⟩,⟨Z1996,(R Z7575 u88 88),Z1996,Z1996⟩,(R Z2836 u103 103)⟩,⟨⟨(R u8 Z354 8),Z4604,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1354,(R (R Z5750 u60 60) u124 124),Z1354,Z1354⟩,⟨Z2238,(R (R Z7769 u40 40) u104 104),Z2238,Z2238⟩,(R Z3207 u125 125)⟩,⟨⟨(R u76 Z611 76),Z5146,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨(R u29 Z1507 29),(R (R Z6614 u40 40) u104 104),(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u109 Z2409 109),Z3570⟩,⟨⟨Z936,(R (R Z5349 u60 60) u124 124),Z936,Z936⟩,⟨Z1761,(R (R Z7060 u40 40) u104 104),Z1761,Z1761⟩,(R u113 Z2602 113),Z3764⟩⟩,⟨⟨⟨Z141,(R (R Z4304 u60 60) u124 124),Z141,Z141⟩,⟨Z1170,Z5620,Z1170,Z1170⟩,⟨Z2151,(R Z7634 u88 88),Z2151,Z2151⟩,(R (R Z2891 u88 88) u104 104)⟩,⟨⟨(R u65 Z452 65),Z4675,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1395,(R (R (R Z5825 u60 60) u103 103) u124 124),Z1395,Z1395⟩,⟨(R u76 Z2275 76),(R (R Z7808 u40 40) u104 104),(R u76 Z2275 76),(R u76 Z2275 76)⟩,(R u127 Z3292 127)⟩,⟨⟨(R u16 Z684 16),(R (R Z5184 u60 60) u124 124),(R u16 Z684 16),(R u16 Z684 16)⟩,⟨(R u29 Z1555 29),Z6803,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R (R Z2486 u80 80) u104 104),Z3619⟩,⟨⟨Z990,Z5425,Z990,Z990⟩,⟨Z1821,(R (R Z7207 u40 40) u104 104),Z1821,Z1821⟩,Z2667,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4146,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1018,Z5475,Z1018,Z1018⟩,⟨Z1868,Z7494,Z1868,Z1868⟩,Z2762⟩,⟨⟨(R u8 Z261 8),Z4427,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1212,(R Z5680 u103 103),Z1212,Z1212⟩,⟨Z2184,(R (R (R Z7666 u40 40) u88 88) u104 104),Z2184,Z2184⟩,(R Z2993 u124 124)⟩,⟨⟨Z510,(R (R Z5070 u60 60) u124 124),Z510,Z510⟩,⟨(R u76 Z1453 76),Z6118,(R u76 Z1453 76),(R u76 Z1453 76)⟩,Z2329,Z3351⟩,⟨⟨(R u16 (R u8 Z786 8) 16),Z5241,(R u16 (R u8 Z786 8) 16),(R u16 (R u8 Z786 8) 16)⟩,⟨Z1628,Z6841,Z1628,Z1628⟩,Z2522,Z3686⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4192,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u93 Z1076 93),(R Z5534 u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1956,(R (R Z7541 u40 40) u104 104),Z1956,Z1956⟩,Z2783⟩,⟨⟨Z300,Z4536,Z300,Z300⟩,⟨Z1304,(R Z5725 u103 103),Z1304,Z1304⟩,⟨Z2214,(R (R Z7733 u40 40) u104 104),Z2214,Z2214⟩,(R Z3049 u124 124)⟩,⟨⟨Z551,(R Z5119 u103 103),Z551,Z551⟩,⟨(R u93 Z1489 93),Z6534,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u109 Z2362 109),Z3500⟩,⟨⟨Z907,(R (R Z5295 u60 60) u124 124),Z907,Z907⟩,⟨Z1723,(R (R Z6951 u40 40) u104 104),Z1723,Z1723⟩,(R u113 Z2557 113),Z3733⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4235,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1142 u88 88),Z5579,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R Z2001 u40 40),(R (R Z7589 u40 40) u104 104),(R Z2001 u40 40),(R Z2001 u40 40)⟩,Z2845⟩,⟨⟨(R u8 Z359 8),Z4616,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨Z1358,(R (R Z5780 u60 60) u124 124),Z1358,Z1358⟩,⟨Z2242,(R (R Z7773 u40 40) u104 104),Z2242,Z2242⟩,(R u127 Z3243 127)⟩,⟨⟨(R u76 Z615 76),Z5160,(R u76 Z615 76),(R u76 Z615 76)⟩,⟨(R u93 Z1527 93),Z6677,(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u109 Z2421 109),Z3577⟩,⟨⟨Z960,Z5368,Z960,Z960⟩,⟨Z1770,(R Z7107 u88 88),Z1770,Z1770⟩,(R u113 Z2612 113),Z3797⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4336,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1191,(R Z5625 u103 103),Z1191,Z1191⟩,⟨Z2158,(R Z7638 u88 88),Z2158,Z2158⟩,(R u113 Z2927 113)⟩,⟨⟨Z478,(R (R Z4698 u60 60) u124 124),Z478,Z478⟩,⟨Z1407,(R (R Z5840 u60 60) u124 124),Z1407,Z1407⟩,⟨(R u76 Z2286 76),(R (R Z7813 u40 40) u104 104),(R u76 Z2286 76),(R u76 Z2286 76)⟩,(R u127 Z3299 127)⟩,⟨⟨(R Z719 u80 80),Z5203,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1567 29),(R (R Z6810 u40 40) u104 104),(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u49 Z2505 49),Z3637⟩,⟨⟨Z994,Z5432,Z994,Z994⟩,⟨Z1828,(R (R Z7257 u40 40) u104 104),Z1828,Z1828⟩,(R Z2676 u124 124),Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3875,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z999,Z5441,Z999,Z999⟩,⟨Z1848,(R (R Z7324 u40 40) u104 104),Z1848,Z1848⟩,(R u113 Z2708 113)⟩,⟨⟨(R Z190 u72 72),(R (R Z4358 u60 60) u124 124),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R Z1198 u88 88),(R (R Z5640 u60 60) u124 124),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2170,(R (R (R Z7652 u40 40) u88 88) u104 104),Z2170,Z2170⟩,(R Z2942 u125 125)⟩,⟨⟨(R u76 Z488 76),Z4704,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1414,(R (R Z5857 u60 60) u124 124),Z1414,Z1414⟩,(R u45 Z2312 45),(R Z3316 u124 124)⟩,⟨⟨(R u16 Z729 16),Z5216,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u93 Z1590 93),(R Z6818 u88 88),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u113 Z2510 113),Z3649⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4167,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1031,(R (R Z5491 u60 60) u124 124),Z1031,Z1031⟩,⟨(R u109 Z1905 109),(R Z7503 u88 88),(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2771⟩,⟨⟨Z282,(R (R Z4458 u60 60) u124 124),Z282,Z282⟩,⟨(R u8 Z1218 8),(R (R Z5702 u60 60) u124 124),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2189,(R Z7681 u88 88),Z2189,Z2189⟩,Z2999⟩,⟨⟨(R Z536 u12 12),(R (R Z5085 u60 60) u124 124),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1471 29),(R Z6354 u88 88),(R u29 Z1471 29),(R u29 Z1471 29)⟩,(R u45 Z2334 45),Z3430⟩,⟨⟨(R u16 (R u8 Z797 8) 16),(R (R Z5255 u60 60) u124 124),(R u16 (R u8 Z797 8) 16),(R u16 (R u8 Z797 8) 16)⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z6857 u40 40) u104 104),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,(R u49 Z2529 49),Z3715⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4203,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1102,(R Z5551 u103 103),Z1102,Z1102⟩,⟨Z1969,Z7546,Z1969,Z1969⟩,Z2797⟩,⟨⟨Z340,Z4547,Z340,Z340⟩,⟨Z1327,(R (R Z5735 u60 60) u124 124),Z1327,Z1327⟩,⟨Z2223,(R (R Z7742 u40 40) u104 104),Z2223,Z2223⟩,Z3181⟩,⟨⟨(R u76 Z595 76),Z5131,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u93 Z1496 93),Z6546,(R u93 Z1496 93),(R u93 Z1496 93)⟩,Z2382,Z3536⟩,⟨⟨Z926,(R (R Z5310 u60 60) u124 124),Z926,Z926⟩,⟨Z1751,(R Z6977 u88 88),Z1751,Z1751⟩,(R u49 Z2579 49),Z3741⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4244 u60 60) u124 124),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1147 u88 88),Z5602,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 Z2110 109),(R (R Z7608 u40 40) u104 104),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R Z2864 u40 40)⟩,⟨⟨(R u16 (R u8 Z370 8) 16),(R (R (R Z4639 u60 60) u103 103) u124 124),(R u16 (R u8 Z370 8) 16),(R u16 (R u8 Z370 8) 16)⟩,⟨Z1370,Z5800,Z1370,Z1370⟩,⟨(R Z2264 u12 12),(R (R Z7798 u40 40) u104 104),(R Z2264 u12 12),(R Z2264 u12 12)⟩,(R u127 (R Z3261 u125 125) 127)⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5172,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1532 93),(R (R Z6756 u40 40) u104 104),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R Z2456 u40 40),Z3589⟩,⟨⟨Z980,(R (R Z5405 u60 60) u124 124),Z980,Z980⟩,⟨(R Z1812 u103 103),(R (R Z7129 u40 40) u104 104),(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R u113 Z2617 113),Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3879,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1003,(R Z5456 u103 103),Z1003,Z1003⟩,⟨Z1858,(R Z7342 u88 88),Z1858,Z1858⟩,(R Z2731 u125 125)⟩,⟨⟨(R u65 Z221 65),Z4370,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1203,Z5648,Z1203,Z1203⟩,⟨Z2176,(R Z7659 u88 88),Z2176,Z2176⟩,(R Z2970 u60 60)⟩,⟨⟨(R u76 Z497 76),(R (R Z4722 u60 60) u124 124),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R (R Z1437 u12 12) u60 60),(R (R Z5866 u60 60) u124 124),(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,(R u109 Z2317 109),Z3324⟩,⟨⟨(R Z773 u80 80),Z5229,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u127 (R u93 Z1594 93) 127),(R Z6823 u88 88),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,(R u113 Z2514 113),Z3674⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4176,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1038 u88 88),Z5499,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1941,(R Z7511 u88 88),Z1941,Z1941⟩,Z2776⟩,⟨⟨Z293,Z4515,Z293,Z293⟩,⟨Z1254,(R (R Z5714 u60 60) u124 124),Z1254,Z1254⟩,⟨Z2198,(R (R Z7705 u40 40) u104 104),Z2198,Z2198⟩,(R Z3023 u60 60)⟩,⟨⟨(R u76 Z542 76),Z5097,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R u29 Z1477 29),Z6378,(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u45 Z2339 45),Z3460⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5265 u60 60) u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z6861 u40 40) u104 104),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2550 113),Z3721⟩⟩,⟨⟨⟨Z87,Z4212,Z87,Z87⟩,⟨Z1114,(R Z5564 u103 103),Z1114,Z1114⟩,⟨(R Z1974 u104 104),(R Z7569 u88 88),(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R u127 Z2822 127)⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4591 u103 103),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1343,(R (R Z5744 u60 60) u124 124),Z1343,Z1343⟩,⟨Z2235,(R (R Z7746 u40 40) u104 104),Z2235,Z2235⟩,Z3199⟩,⟨⟨(R u76 Z605 76),Z5141,(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u29 Z1502 29),Z6578,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u45 Z2393 45),Z3545⟩,⟨⟨Z932,Z5334,Z932,Z932⟩,⟨Z1758,(R (R Z7011 u40 40) u104 104),Z1758,Z1758⟩,(R u49 Z2589 49),Z3760⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4294,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1158,Z5606,Z1158,Z1158⟩,⟨Z2133,Z7612,Z2133,Z2133⟩,Z2871⟩,⟨⟨(R u65 Z440 65),(R (R Z4662 u60 60) u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1382,Z5809,Z1382,Z1382⟩,⟨Z2269,(R (R Z7803 u40 40) u104 104),Z2269,Z2269⟩,Z3279⟩,⟨⟨Z671,Z5178,Z671,Z671⟩,⟨(R u93 Z1536 93),(R (R Z6798 u40 40) u104 104),(R u93 Z1536 93),(R u93 Z1536 93)⟩,(R (R Z2483 u80 80) u104 104),Z3614⟩,⟨⟨Z986,(R (R Z5415 u60 60) u124 124),Z986,Z986⟩,⟨(R Z1817 u103 103),(R (R Z7148 u40 40) u104 104),(R Z1817 u103 103),(R Z1817 u103 103)⟩,Z2651,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4130,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1007,Z5460,Z1007,Z1007⟩,⟨(R Z1865 u104 104),(R Z7489 u88 88),(R Z1865 u104 104),(R Z1865 u104 104)⟩,Z2750⟩,⟨⟨(R u65 Z233 65),Z4406,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u8 Z1209 8),Z5675,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2180,(R (R (R Z7663 u40 40) u88 88) u104 104),Z2180,Z2180⟩,Z2989⟩,⟨⟨(R u76 Z501 76),(R Z5065 u103 103),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u76 Z1445 76),(R Z5982 u88 88),(R u76 Z1445 76),(R u76 Z1445 76)⟩,(R u109 Z2322 109),Z3337⟩,⟨⟨(R u16 Z780 16),Z5236,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u16 Z1623 16),Z6833,(R u16 Z1623 16),(R u16 Z1623 16)⟩,(R u113 Z2518 113),Z3682⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4182,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1042,(R (R Z5506 u60 60) u124 124),Z1042,Z1042⟩,⟨(R Z1947 u40 40),(R (R Z7531 u40 40) u104 104),(R Z1947 u40 40),(R Z1947 u40 40)⟩,Z2780⟩,⟨⟨(R Z297 u72 72),Z4530,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u93 Z1287 93),Z5720,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2211,(R (R Z7709 u40 40) u104 104),Z2211,Z2211⟩,(R u127 Z3042 127)⟩,⟨⟨(R u76 Z546 76),Z5110,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u93 Z1485 93),(R Z6450 u88 88),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u109 Z2359 109),Z3493⟩,⟨⟨Z894,(R Z5286 u103 103),Z894,Z894⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6873,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2554 113),Z3729⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4227,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1121,(R (R Z5574 u60 60) u124 124),Z1121,Z1121⟩,⟨(R Z1998 u40 40),(R Z7577 u88 88),(R Z1998 u40 40),(R Z1998 u40 40)⟩,Z2840⟩,⟨⟨(R u16 (R u8 Z355 8) 16),Z4608,(R u16 (R u8 Z355 8) 16),(R u16 (R u8 Z355 8) 16)⟩,⟨Z1355,(R (R Z5758 u60 60) u124 124),Z1355,Z1355⟩,⟨Z2239,(R (R Z7770 u40 40) u104 104),Z2239,Z2239⟩,(R Z3208 u125 125)⟩,⟨⟨(R (R u76 Z612 76) u80 80),(R (R Z5154 u60 60) u124 124),(R (R u76 Z612 76) u80 80),(R (R u76 Z612 76) u80 80)⟩,⟨(R u29 Z1508 29),(R (R Z6617 u40 40) u104 104),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u127 (R u109 Z2411 109) 127),Z3572⟩,⟨⟨Z941,Z5353,Z941,Z941⟩,⟨Z1762,Z7082,Z1762,Z1762⟩,(R u113 Z2603 113),Z3774⟩⟩,⟨⟨⟨(R u8 Z160 8),Z4306,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1172,Z5621,Z1172,Z1172⟩,⟨Z2152,(R (R (R Z7635 u40 40) u88 88) u104 104),Z2152,Z2152⟩,(R (R Z2892 u88 88) u104 104)⟩,⟨⟨Z455,(R (R Z4683 u60 60) u124 124),Z455,Z455⟩,⟨Z1401,(R (R (R Z5829 u60 60) u103 103) u124 124),Z1401,Z1401⟩,⟨(R u76 Z2277 76),(R (R Z7809 u40 40) u104 104),(R u76 Z2277 76),(R u76 Z2277 76)⟩,(R u127 Z3293 127)⟩,⟨⟨Z696,Z5185,Z696,Z696⟩,⟨(R u29 Z1556 29),Z6805,(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R (R Z2487 u80 80) u104 104),Z3620⟩,⟨⟨Z991,Z5426,Z991,Z991⟩,⟨Z1822,(R Z7227 u88 88),Z1822,Z1822⟩,Z2670,Z3855⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4148,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1023,Z5476,Z1023,Z1023⟩,⟨(R Z1869 u104 104),Z7495,(R Z1869 u104 104),(R Z1869 u104 104)⟩,Z2764⟩,⟨⟨(R u8 Z262 8),Z4435,(R u8 Z262 8),(R u8 Z262 8)⟩,⟨(R u8 Z1213 8),(R Z5682 u103 103),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨Z2185,(R Z7667 u88 88),Z2185,Z2185⟩,(R Z2994 u124 124)⟩,⟨⟨Z512,Z5077,Z512,Z512⟩,⟨(R u76 Z1456 76),(R Z6122 u88 88),(R u76 Z1456 76),(R u76 Z1456 76)⟩,(R u45 Z2330 45),Z3413⟩,⟨⟨(R u16 Z787 16),Z5242,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1639,Z6842,Z1639,Z1639⟩,(R u49 Z2523 49),Z3688⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4195,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1082 93),Z5536,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1957,(R (R Z7542 u40 40) u104 104),Z1957,Z1957⟩,Z2784⟩,⟨⟨(R u8 Z308 8),Z4539,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨Z1307,(R Z5726 u103 103),Z1307,Z1307⟩,⟨Z2215,Z7734,Z2215,Z2215⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z556,Z5122,Z556,Z556⟩,⟨(R u93 Z1490 93),(R (R Z6537 u40 40) u104 104),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u109 Z2363 109),Z3503⟩,⟨⟨Z920,Z5298,Z920,Z920⟩,⟨Z1735,Z6956,Z1735,Z1735⟩,(R u113 Z2558 113),Z3735⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4236,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1143 u88 88),(R (R Z5581 u60 60) u124 124),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z2002 u40 40),(R (R Z7597 u40 40) u104 104),(R Z2002 u40 40),(R Z2002 u40 40)⟩,Z2847⟩,⟨⟨(R u16 (R u8 Z361 8) 16),(R Z4623 u103 103),(R u16 (R u8 Z361 8) 16),(R u16 (R u8 Z361 8) 16)⟩,⟨Z1359,(R (R Z5783 u60 60) u124 124),Z1359,Z1359⟩,⟨Z2243,(R (R Z7774 u40 40) u104 104),Z2243,Z2243⟩,(R u127 Z3245 127)⟩,⟨⟨(R (R u76 Z616 76) u80 80),(R (R Z5162 u60 60) u124 124),(R (R u76 Z616 76) u80 80),(R (R u76 Z616 76) u80 80)⟩,⟨(R u93 Z1528 93),(R (R Z6723 u40 40) u104 104),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u127 (R u109 Z2424 109) 127),Z3578⟩,⟨⟨Z962,(R (R Z5370 u60 60) u124 124),Z962,Z962⟩,⟨Z1788,(R (R (R Z7110 u40 40) u88 88) u104 104),Z1788,Z1788⟩,(R u113 Z2613 113),Z3799⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4343,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1193,(R (R (R Z5629 u60 60) u103 103) u124 124),Z1193,Z1193⟩,⟨Z2159,(R Z7640 u88 88),Z2159,Z2159⟩,(R u113 Z2928 113)⟩,⟨⟨Z479,(R (R Z4699 u60 60) u124 124),Z479,Z479⟩,⟨Z1408,(R (R Z5844 u60 60) u124 124),Z1408,Z1408⟩,⟨(R Z2289 u124 124),(R (R Z7814 u40 40) u104 104),(R Z2289 u124 124),(R Z2289 u124 124)⟩,(R u127 Z3300 127)⟩,⟨⟨(R Z720 u80 80),(R (R Z5205 u60 60) u124 124),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1580 93),Z6811,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u113 Z2506 113),Z3639⟩,⟨⟨Z995,Z5434,Z995,Z995⟩,⟨Z1832,(R (R Z7265 u40 40) u104 104),Z1832,Z1832⟩,(R Z2678 u124 124),Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3876,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1000,Z5447,Z1000,Z1000⟩,⟨Z1852,(R Z7332 u88 88),Z1852,Z1852⟩,(R u113 Z2713 113)⟩,⟨⟨Z194,(R (R Z4359 u60 60) u124 124),Z194,Z194⟩,⟨(R Z1199 u88 88),(R (R Z5644 u60 60) u124 124),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2171,(R Z7653 u88 88),Z2171,Z2171⟩,Z2946⟩,⟨⟨(R u76 Z489 76),(R (R Z4710 u60 60) u124 124),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1415,(R (R Z5860 u60 60) u124 124),Z1415,Z1415⟩,(R u109 Z2313 109),Z3317⟩,⟨⟨Z750,Z5217,Z750,Z750⟩,⟨(R u93 Z1591 93),(R Z6820 u88 88),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u113 Z2511 113),Z3651⟩⟩,⟨⟨⟨Z35,Z4170,Z35,Z35⟩,⟨Z1035,Z5492,Z1035,Z1035⟩,⟨(R u109 Z1906 109),(R (R (R Z7504 u40 40) u88 88) u104 104),(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2773⟩,⟨⟨Z290,(R (R Z4459 u60 60) u124 124),Z290,Z290⟩,⟨(R u8 Z1220 8),(R (R Z5705 u60 60) u124 124),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z2193,Z7688,Z2193,Z2193⟩,(R (R Z3020 u60 60) u63 63)⟩,⟨⟨(R Z537 u12 12),Z5089,(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u29 Z1472 29),(R (R Z6369 u40 40) u104 104),(R u29 Z1472 29),(R u29 Z1472 29)⟩,(R u45 Z2335 45),Z3454⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5260 u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1657 u80 80) u88 88),(R (R Z6858 u40 40) u104 104),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,(R u49 Z2531 49),Z3716⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4206,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1107,Z5554,Z1107,Z1107⟩,⟨(R Z1971 u104 104),Z7556,(R Z1971 u104 104),(R Z1971 u104 104)⟩,Z2810⟩,⟨⟨Z343,Z4567,Z343,Z343⟩,⟨Z1329,Z5739,Z1329,Z1329⟩,⟨Z2224,(R (R Z7743 u40 40) u104 104),Z2224,Z2224⟩,Z3182⟩,⟨⟨(R u76 Z599 76),(R (R Z5135 u60 60) u124 124),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R (R u93 Z1499 93) u125 125),Z6557,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,(R u45 Z2383 45),Z3540⟩,⟨⟨Z929,Z5321,Z929,Z929⟩,⟨Z1753,(R Z6979 u88 88),Z1753,Z1753⟩,(R u49 Z2586 49),Z3756⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4247,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1148,Z5603,Z1148,Z1148⟩,⟨(R u109 Z2115 109),(R (R Z7609 u40 40) u104 104),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R Z2866 u40 40)⟩,⟨⟨Z406,(R Z4643 u103 103),Z406,Z406⟩,⟨Z1374,(R (R Z5804 u60 60) u124 124),Z1374,Z1374⟩,⟨(R (R Z2266 u12 12) u60 60),(R (R Z7799 u40 40) u104 104),(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5174,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1533 93),Z6793,(R u93 Z1533 93),(R u93 Z1533 93)⟩,Z2467,Z3595⟩,⟨⟨Z983,Z5408,Z983,Z983⟩,⟨(R Z1813 u103 103),(R (R Z7137 u40 40) u104 104),(R Z1813 u103 103),(R Z1813 u103 103)⟩,Z2628,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3881,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1004,Z5457,Z1004,Z1004⟩,⟨Z1859,(R (R Z7345 u40 40) u104 104),Z1859,Z1859⟩,Z2734⟩,⟨⟨(R u65 Z226 65),Z4374,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u8 Z1204 8),(R (R Z5650 u60 60) u124 124),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z2177,(R (R (R Z7660 u40 40) u88 88) u104 104),Z2177,Z2177⟩,Z2978⟩,⟨⟨(R u76 Z498 76),(R (R Z4723 u60 60) u124 124),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨(R (R Z1438 u12 12) u60 60),(R (R Z5869 u60 60) u124 124),(R (R Z1438 u12 12) u60 60),(R (R Z1438 u12 12) u60 60)⟩,(R u109 Z2318 109),Z3331⟩,⟨⟨(R Z774 u80 80),Z5230,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u127 (R u93 Z1595 93) 127),(R Z6826 u88 88),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,(R u113 Z2515 113),Z3675⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4178 u60 60) u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1039,(R (R Z5500 u60 60) u124 124),Z1039,Z1039⟩,⟨Z1943,(R (R Z7514 u40 40) u104 104),Z1943,Z1943⟩,Z2777⟩,⟨⟨(R Z294 u72 72),Z4519,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R u29 Z1255 29),(R Z5717 u103 103),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2199,(R (R Z7706 u40 40) u104 104),Z2199,Z2199⟩,(R (R Z3024 u60 60) u63 63)⟩,⟨⟨(R u76 Z543 76),(R (R Z5099 u60 60) u124 124),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u29 Z1478 29),(R Z6402 u88 88),(R u29 Z1478 29),(R u29 Z1478 29)⟩,(R u109 Z2356 109),Z3488⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5274 u60 60) u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6862 u40 40) u104 104),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2551 113),Z3722⟩⟩,⟨⟨⟨Z88,Z4219,Z88,Z88⟩,⟨Z1117,Z5567,Z1117,Z1117⟩,⟨Z1975,(R (R (R Z7570 u40 40) u88 88) u104 104),Z1975,Z1975⟩,(R u127 Z2828 127)⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4595,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1347,Z5745,Z1347,Z1347⟩,⟨Z2236,(R (R Z7747 u40 40) u104 104),Z2236,Z2236⟩,(R Z3205 u125 125)⟩,⟨⟨(R u76 Z606 76),Z5143,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u29 Z1504 29),(R (R Z6606 u40 40) u104 104),(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u45 Z2395 45),Z3564⟩,⟨⟨Z933,Z5335,Z933,Z933⟩,⟨Z1759,(R (R Z7013 u40 40) u104 104),Z1759,Z1759⟩,(R u49 Z2590 49),Z3762⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4298,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1167,(R (R Z5614 u60 60) u124 124),Z1167,Z1167⟩,⟨Z2136,Z7622,Z2136,Z2136⟩,Z2877⟩,⟨⟨(R u65 Z446 65),(R (R Z4663 u60 60) u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1383,(R (R Z5814 u60 60) u124 124),Z1383,Z1383⟩,⟨Z2270,(R (R Z7804 u40 40) u104 104),Z2270,Z2270⟩,Z3280⟩,⟨⟨(R u16 Z682 16),(R (R Z5180 u60 60) u124 124),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1552,Z6799,Z1552,Z1552⟩,(R Z2484 u80 80),Z3615⟩,⟨⟨Z988,Z5420,Z988,Z988⟩,⟨Z1818,(R (R Z7149 u40 40) u104 104),Z1818,Z1818⟩,(R Z2652 u60 60),Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4132,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1008,(R (R Z5461 u60 60) u124 124),Z1008,Z1008⟩,⟨(R Z1866 u104 104),Z7490,(R Z1866 u104 104),(R Z1866 u104 104)⟩,Z2754⟩,⟨⟨Z244,(R (R Z4410 u60 60) u124 124),Z244,Z244⟩,⟨Z1210,(R (R Z5677 u60 60) u124 124),Z1210,Z1210⟩,⟨Z2182,(R (R (R Z7664 u40 40) u88 88) u104 104),Z2182,Z2182⟩,Z2990⟩,⟨⟨Z502,Z5066,Z502,Z502⟩,⟨(R u76 Z1447 76),(R (R Z5998 u40 40) u104 104),(R u76 Z1447 76),(R u76 Z1447 76)⟩,(R u109 Z2324 109),Z3339⟩,⟨⟨(R u16 Z781 16),Z5238,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1624,Z6839,Z1624,Z1624⟩,(R u113 Z2519 113),Z3683⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4184,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u29 Z1044 29),Z5516,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1948 u40 40),(R (R Z7539 u40 40) u104 104),(R Z1948 u40 40),(R Z1948 u40 40)⟩,Z2781⟩,⟨⟨Z298,Z4531,Z298,Z298⟩,⟨(R u93 Z1292 93),(R (R Z5722 u60 60) u124 124),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2212,(R (R Z7710 u40 40) u104 104),Z2212,Z2212⟩,(R u127 Z3043 127)⟩,⟨⟨(R u76 Z547 76),(R (R Z5112 u60 60) u124 124),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R u93 Z1486 93),(R (R (R Z6462 u40 40) u88 88) u104 104),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u109 Z2360 109),Z3495⟩,⟨⟨Z905,(R (R (R Z5289 u60 60) u103 103) u124 124),Z905,Z905⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6893 u40 40) u104 104),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2555 113),Z3730⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4231,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1127,Z5577,Z1127,Z1127⟩,⟨(R Z1999 u40 40),(R (R Z7580 u40 40) u104 104),(R Z1999 u40 40),(R Z1999 u40 40)⟩,Z2841⟩,⟨⟨(R u8 Z356 8),(R (R Z4611 u60 60) u124 124),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1356,(R (R (R Z5765 u60 60) u103 103) u124 124),Z1356,Z1356⟩,⟨Z2240,(R (R Z7771 u40 40) u104 104),Z2240,Z2240⟩,(R Z3209 u125 125)⟩,⟨⟨(R (R u76 Z613 76) u80 80),Z5158,(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,⟨(R u29 Z1509 29),Z6630,(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u109 Z2412 109),Z3574⟩,⟨⟨Z957,Z5358,Z957,Z957⟩,⟨Z1763,(R (R Z7087 u40 40) u104 104),Z1763,Z1763⟩,(R u113 Z2604 113),Z3793⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4326,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1186,(R (R Z5622 u60 60) u124 124),Z1186,Z1186⟩,⟨Z2156,(R Z7636 u88 88),Z2156,Z2156⟩,(R u49 Z2895 49)⟩,⟨⟨Z459,Z4687,Z459,Z459⟩,⟨Z1402,(R Z5830 u103 103),Z1402,Z1402⟩,⟨(R u76 Z2281 76),(R (R Z7810 u40 40) u104 104),(R u76 Z2281 76),(R u76 Z2281 76)⟩,(R u127 Z3294 127)⟩,⟨⟨Z714,(R (R Z5187 u60 60) u124 124),Z714,Z714⟩,⟨(R u29 Z1564 29),(R Z6806 u88 88),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u49 Z2492 49),Z3632⟩,⟨⟨Z992,Z5427,Z992,Z992⟩,⟨Z1826,(R (R (R Z7230 u40 40) u88 88) u104 104),Z1826,Z1826⟩,Z2673,Z3856⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4155,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1024,(R (R Z5478 u60 60) u124 124),Z1024,Z1024⟩,⟨(R Z1870 u104 104),Z7498,(R Z1870 u104 104),(R Z1870 u104 104)⟩,Z2768⟩,⟨⟨(R u8 Z263 8),(R Z4439 u103 103),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨Z1214,(R (R (R Z5684 u60 60) u103 103) u124 124),Z1214,Z1214⟩,⟨Z2186,(R Z7670 u88 88),Z2186,Z2186⟩,(R Z2995 u124 124)⟩,⟨⟨Z531,Z5078,Z531,Z531⟩,⟨(R Z1461 u124 124),Z6126,(R Z1461 u124 124),(R Z1461 u124 124)⟩,(R u45 Z2331 45),Z3417⟩,⟨⟨(R u16 (R u8 Z791 8) 16),(R (R Z5244 u60 60) u124 124),(R u16 (R u8 Z791 8) 16),(R u16 (R u8 Z791 8) 16)⟩,⟨Z1645,(R (R Z6848 u40 40) u104 104),Z1645,Z1645⟩,(R u49 Z2524 49),Z3707⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4198,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 Z1083 93),Z5537,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1960,(R (R Z7543 u40 40) u104 104),Z1960,Z1960⟩,Z2785⟩,⟨⟨(R u8 Z309 8),(R (R Z4542 u60 60) u124 124),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨Z1321,(R Z5727 u103 103),Z1321,Z1321⟩,⟨Z2217,Z7735,Z2217,Z2217⟩,Z3158⟩,⟨⟨Z564,Z5123,Z564,Z564⟩,⟨(R u93 Z1491 93),(R (R Z6538 u40 40) u104 104),(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u109 Z2364 109),Z3505⟩,⟨⟨Z921,(R (R Z5300 u60 60) u124 124),Z921,Z921⟩,⟨Z1736,(R Z6959 u88 88),Z1736,Z1736⟩,(R u49 Z2576 49),Z3737⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4238,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1144 u88 88),(R (R Z5584 u60 60) u124 124),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2003,(R (R Z7605 u40 40) u104 104),Z2003,Z2003⟩,Z2853⟩,⟨⟨(R u16 (R u8 Z364 8) 16),(R Z4627 u103 103),(R u16 (R u8 Z364 8) 16),(R u16 (R u8 Z364 8) 16)⟩,⟨Z1360,(R (R Z5786 u60 60) u124 124),Z1360,Z1360⟩,⟨Z2244,(R (R Z7775 u40 40) u104 104),Z2244,Z2244⟩,(R u127 (R Z3258 u125 125) 127)⟩,⟨⟨(R (R u76 Z617 76) u80 80),Z5163,(R (R u76 Z617 76) u80 80),(R (R u76 Z617 76) u80 80)⟩,⟨(R u93 Z1529 93),(R (R Z6740 u40 40) u104 104),(R u93 Z1529 93),(R u93 Z1529 93)⟩,Z2435,Z3581⟩,⟨⟨Z967,(R (R Z5379 u60 60) u124 124),Z967,Z967⟩,⟨Z1789,(R Z7111 u88 88),Z1789,Z1789⟩,(R u113 Z2614 113),Z3800⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4347,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R Z1195 u88 88),Z5633,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2161,(R Z7642 u88 88),Z2161,Z2161⟩,(R u113 Z2933 113)⟩,⟨⟨(R Z481 u12 12),(R (R Z4700 u60 60) u124 124),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1410,(R (R Z5847 u60 60) u124 124),Z1410,Z1410⟩,⟨(R u45 Z2297 45),(R (R Z7816 u40 40) u104 104),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3305⟩,⟨⟨(R Z721 u80 80),Z5208,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1581 93),Z6812,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u113 Z2507 113),Z3642⟩,⟨⟨Z996,Z5436,Z996,Z996⟩,⟨Z1833,(R (R Z7266 u40 40) u104 104),Z1833,Z1833⟩,(R Z2679 u124 124),Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3877,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1001,Z5449,Z1001,Z1001⟩,⟨Z1853,(R (R (R Z7335 u40 40) u88 88) u104 104),Z1853,Z1853⟩,(R u113 Z2719 113)⟩,⟨⟨(R u1 Z206 1),Z4363,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1200,Z5645,Z1200,Z1200⟩,⟨Z2173,(R Z7654 u88 88),Z2173,Z2173⟩,Z2965⟩,⟨⟨Z492,(R (R Z4711 u60 60) u124 124),Z492,Z492⟩,⟨Z1418,(R (R Z5863 u60 60) u124 124),Z1418,Z1418⟩,(R u109 Z2314 109),Z3318⟩,⟨⟨(R Z771 u80 80),(R (R Z5219 u60 60) u124 124),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u127 (R u93 Z1592 93) 127),(R (R (R Z6821 u40 40) u88 88) u104 104),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,(R u113 Z2512 113),Z3671⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4172,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1036 u88 88),Z5494,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R Z1920 u103 103),(R Z7506 u88 88),(R Z1920 u103 103),(R Z1920 u103 103)⟩,Z2774⟩,⟨⟨Z291,Z4463,Z291,Z291⟩,⟨(R u8 Z1221 8),Z5708,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2196,(R (R Z7689 u40 40) u104 104),Z2196,Z2196⟩,(R (R Z3021 u60 60) u63 63)⟩,⟨⟨(R u76 Z539 76),Z5095,(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u29 Z1473 29),(R (R Z6370 u40 40) u104 104),(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u45 Z2336 45),Z3456⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5261,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1658 u80 80) u88 88),(R (R Z6859 u40 40) u104 104),(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,(R u49 Z2532 49),Z3718⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4210,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1108,Z5557,Z1108,Z1108⟩,⟨(R Z1972 u104 104),Z7558,(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R u127 Z2815 127)⟩,⟨⟨(R Z347 u72 72),(R (R Z4579 u60 60) u124 124),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1330,(R (R Z5740 u60 60) u124 124),Z1330,Z1330⟩,⟨Z2225,(R (R Z7744 u40 40) u104 104),Z2225,Z2225⟩,Z3183⟩,⟨⟨(R u76 Z600 76),Z5138,(R u76 Z600 76),(R u76 Z600 76)⟩,⟨Z1500,(R (R Z6570 u40 40) u104 104),Z1500,Z1500⟩,(R u45 Z2384 45),Z3542⟩,⟨⟨Z930,Z5322,Z930,Z930⟩,⟨Z1754,(R (R Z7001 u40 40) u104 104),Z1754,Z1754⟩,(R u49 Z2587 49),Z3758⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4254,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1154,Z5604,Z1154,Z1154⟩,⟨(R u109 Z2116 109),(R (R Z7610 u40 40) u104 104),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z2867⟩,⟨⟨(R u1 Z408 1),Z4655,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1377,Z5807,Z1377,Z1377⟩,⟨(R (R Z2267 u12 12) u60 60),(R (R Z7800 u40 40) u104 104),(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,Z3264⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5175 u60 60) u124 124),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1534 93),(R Z6794 u88 88),(R u93 Z1534 93),(R u93 Z1534 93)⟩,Z2473,Z3596⟩,⟨⟨Z984,(R (R Z5409 u60 60) u124 124),Z984,Z984⟩,⟨(R Z1814 u103 103),(R (R Z7145 u40 40) u104 104),(R Z1814 u103 103),(R Z1814 u103 103)⟩,Z2647,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4124,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1005,Z5458,Z1005,Z1005⟩,⟨Z1860,(R (R Z7362 u40 40) u104 104),Z1860,Z1860⟩,Z2748⟩,⟨⟨(R u65 Z227 65),Z4378,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1205,Z5658,Z1205,Z1205⟩,⟨Z2178,(R (R (R Z7661 u40 40) u88 88) u104 104),Z2178,Z2178⟩,Z2979⟩,⟨⟨(R u76 Z499 76),Z5060,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R (R Z1439 u12 12) u60 60),Z5974,(R (R Z1439 u12 12) u60 60),(R (R Z1439 u12 12) u60 60)⟩,(R u109 Z2319 109),Z3333⟩,⟨⟨Z776,Z5231,Z776,Z776⟩,⟨Z1606,(R Z6828 u88 88),Z1606,Z1606⟩,(R u113 Z2516 113),Z3677⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4179 u60 60) u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1040 u88 88),Z5501,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R Z1945 u40 40),Z7516,(R Z1945 u40 40),(R Z1945 u40 40)⟩,Z2778⟩,⟨⟨(R Z295 u72 72),(R Z4523 u103 103),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u93 Z1281 93),Z5718,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2209,(R (R Z7707 u40 40) u104 104),Z2209,Z2209⟩,(R Z3025 u63 63)⟩,⟨⟨(R u76 Z544 76),Z5108,(R u76 Z544 76),(R u76 Z544 76)⟩,⟨(R u29 Z1483 29),(R (R Z6418 u40 40) u104 104),(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u109 Z2357 109),Z3489⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5282 u60 60) u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6863,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2552 113),Z3725⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4223 u103 103),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1118,(R (R Z5569 u60 60) u124 124),Z1118,Z1118⟩,⟨(R Z1976 u104 104),(R Z7572 u88 88),(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R u127 Z2831 127)⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4603,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1348,(R (R Z5747 u60 60) u124 124),Z1348,Z1348⟩,⟨Z2237,Z7748,Z2237,Z2237⟩,(R Z3206 u125 125)⟩,⟨⟨(R u76 Z607 76),(R (R Z5145 u60 60) u124 124),(R u76 Z607 76),(R u76 Z607 76)⟩,⟨(R u29 Z1505 29),(R (R Z6610 u40 40) u104 104),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u45 Z2397 45),Z3566⟩,⟨⟨Z934,Z5347,Z934,Z934⟩,⟨Z1760,(R (R Z7015 u40 40) u104 104),Z1760,Z1760⟩,(R u49 Z2591 49),Z3763⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4302 u60 60) u124 124),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1169,Z5618,Z1169,Z1169⟩,⟨Z2150,(R Z7633 u88 88),Z2150,Z2150⟩,(R (R Z2889 u88 88) u104 104)⟩,⟨⟨(R u65 Z447 65),Z4667,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1389,(R (R (R Z5820 u60 60) u103 103) u124 124),Z1389,Z1389⟩,⟨(R u76 Z2272 76),(R (R Z7805 u40 40) u104 104),(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3284⟩,⟨⟨(R u16 Z683 16),Z5183,(R u16 Z683 16),(R u16 Z683 16)⟩,⟨(R u29 Z1554 29),Z6800,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R (R Z2485 u80 80) u104 104),Z3616⟩,⟨⟨Z989,(R Z5423 u103 103),Z989,Z989⟩,⟨Z1820,(R (R Z7151 u40 40) u104 104),Z1820,Z1820⟩,(R Z2653 u60 60),Z3850⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4134,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1009,Z5474,Z1009,Z1009⟩,⟨(R Z1867 u104 104),(R (R Z7493 u40 40) u104 104),(R Z1867 u104 104),(R Z1867 u104 104)⟩,Z2757⟩,⟨⟨Z247,Z4414,Z247,Z247⟩,⟨(R u8 Z1211 8),Z5678,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z2183,(R (R (R Z7665 u40 40) u88 88) u104 104),Z2183,Z2183⟩,Z2991⟩,⟨⟨Z503,Z5068,Z503,Z503⟩,⟨(R u76 Z1451 76),(R (R Z6070 u40 40) u104 104),(R u76 Z1451 76),(R u76 Z1451 76)⟩,(R (R u109 Z2328 109) u125 125),Z3341⟩,⟨⟨(R u16 (R u8 Z785 8) 16),(R Z5239 u103 103),(R u16 (R u8 Z785 8) 16),(R u16 (R u8 Z785 8) 16)⟩,⟨(R u16 Z1625 16),(R (R Z6840 u40 40) u104 104),(R u16 Z1625 16),(R u16 Z1625 16)⟩,(R u113 Z2521 113),Z3684⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4190,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u93 Z1070 93),(R (R Z5518 u60 60) u124 124),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1950 u40 40),(R (R Z7540 u40 40) u104 104),(R Z1950 u40 40),(R Z1950 u40 40)⟩,Z2782⟩,⟨⟨(R Z299 u72 72),Z4534,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u93 Z1293 93),Z5723,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2213,(R (R Z7711 u40 40) u104 104),Z2213,Z2213⟩,(R u127 Z3044 127)⟩,⟨⟨(R u76 Z548 76),Z5116,(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u93 Z1487 93),(R Z6470 u88 88),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u109 Z2361 109),Z3498⟩,⟨⟨Z906,Z5292,Z906,Z906⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6947 u88 88),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2556 113),Z3732⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4234,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1140,(R (R Z5578 u60 60) u124 124),Z1140,Z1140⟩,⟨(R Z2000 u40 40),Z7582,(R Z2000 u40 40),(R Z2000 u40 40)⟩,Z2844⟩,⟨⟨(R u16 (R u8 Z358 8) 16),Z4615,(R u16 (R u8 Z358 8) 16),(R u16 (R u8 Z358 8) 16)⟩,⟨Z1357,(R (R Z5771 u60 60) u124 124),Z1357,Z1357⟩,⟨Z2241,(R (R Z7772 u40 40) u104 104),Z2241,Z2241⟩,(R u127 Z3242 127)⟩,⟨⟨(R (R u76 Z614 76) u80 80),Z5159,(R (R u76 Z614 76) u80 80),(R (R u76 Z614 76) u80 80)⟩,⟨(R u29 Z1510 29),Z6662,(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u127 (R u109 Z2420 109) 127),Z3575⟩,⟨⟨Z959,Z5363,Z959,Z959⟩,⟨Z1765,(R (R Z7099 u40 40) u104 104),Z1765,Z1765⟩,(R u113 Z2605 113),Z3794⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4327,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1190,Z5623,Z1190,Z1190⟩,⟨Z2157,(R Z7637 u88 88),Z2157,Z2157⟩,(R u113 Z2921 113)⟩,⟨⟨Z469,Z4696,Z469,Z469⟩,⟨Z1406,(R (R (R Z5835 u60 60) u103 103) u124 124),Z1406,Z1406⟩,⟨(R u76 Z2283 76),(R (R Z7811 u40 40) u104 104),(R u76 Z2283 76),(R u76 Z2283 76)⟩,(R u127 Z3298 127)⟩,⟨⟨(R Z718 u80 80),(R (R Z5190 u60 60) u124 124),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1565 29),Z6807,(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u49 Z2496 49),Z3633⟩,⟨⟨Z993,(R (R Z5428 u60 60) u124 124),Z993,Z993⟩,⟨Z1827,(R Z7237 u88 88),Z1827,Z1827⟩,(R Z2675 u124 124),Z3857⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4156,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1025,Z5479,Z1025,Z1025⟩,⟨Z1871,Z7500,Z1871,Z1871⟩,Z2769⟩,⟨⟨Z267,Z4447,Z267,Z267⟩,⟨(R u8 Z1215 8),(R (R Z5690 u60 60) u124 124),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2187,(R Z7672 u88 88),Z2187,Z2187⟩,(R Z2996 u124 124)⟩,⟨⟨(R Z533 u12 12),Z5083,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u29 Z1468 29),Z6193,(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u45 Z2332 45),Z3422⟩,⟨⟨(R u16 (R u8 Z792 8) 16),Z5245,(R u16 (R u8 Z792 8) 16),(R u16 (R u8 Z792 8) 16)⟩,⟨(R (R Z1653 u80 80) u88 88),Z6849,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,(R u49 Z2525 49),Z3708⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4200,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1091,Z5538,Z1091,Z1091⟩,⟨Z1967,(R (R Z7544 u40 40) u104 104),Z1967,Z1967⟩,Z2786⟩,⟨⟨(R u8 Z310 8),(R (R Z4543 u60 60) u124 124),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨Z1322,(R (R (R Z5729 u60 60) u103 103) u124 124),Z1322,Z1322⟩,⟨Z2219,Z7740,Z2219,Z2219⟩,Z3169⟩,⟨⟨(R u76 Z593 76),(R (R Z5124 u60 60) u124 124),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u93 Z1493 93),(R (R Z6539 u40 40) u104 104),(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u109 Z2365 109),Z3506⟩,⟨⟨Z922,(R (R Z5304 u60 60) u124 124),Z922,Z922⟩,⟨Z1737,(R Z6971 u88 88),Z1737,Z1737⟩,(R u49 Z2577 49),Z3738⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4242 u60 60) u124 124),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1145 u88 88),Z5593,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2083,(R (R Z7606 u40 40) u104 104),Z2083,Z2083⟩,Z2855⟩,⟨⟨(R u8 Z365 8),(R Z4631 u103 103),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨Z1368,Z5798,Z1368,Z1368⟩,⟨Z2247,Z7776,Z2247,Z2247⟩,(R u127 (R Z3259 u125 125) 127)⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z5165 u103 103),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1530 93),Z6745,(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u16 Z2442 16),Z3582⟩,⟨⟨Z969,Z5385,Z969,Z969⟩,⟨Z1791,(R Z7115 u88 88),Z1791,Z1791⟩,(R u113 Z2615 113),Z3813⟩⟩,⟨⟨⟨Z183,Z4351,Z183,Z183⟩,⟨(R Z1196 u88 88),(R (R Z5635 u60 60) u124 124),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2164,(R (R (R Z7644 u40 40) u88 88) u104 104),Z2164,Z2164⟩,(R u113 Z2934 113)⟩,⟨⟨(R Z483 u12 12),Z4702,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1411,(R (R Z5850 u60 60) u124 124),Z1411,Z1411⟩,(R u45 Z2299 45),Z3306⟩,⟨⟨Z722,Z5209,Z722,Z722⟩,⟨(R u93 Z1582 93),Z6815,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u113 Z2508 113),Z3644⟩,⟨⟨Z997,Z5438,Z997,Z997⟩,⟨Z1834,(R (R Z7267 u40 40) u104 104),Z1834,Z1834⟩,(R Z2680 u124 124),Z3873⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20981 ok20981)
