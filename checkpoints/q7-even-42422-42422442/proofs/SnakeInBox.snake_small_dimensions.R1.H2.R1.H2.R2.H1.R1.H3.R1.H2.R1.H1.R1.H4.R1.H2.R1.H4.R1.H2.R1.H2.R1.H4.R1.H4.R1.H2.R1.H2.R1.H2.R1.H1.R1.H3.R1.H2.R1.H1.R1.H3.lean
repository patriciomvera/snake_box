import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s39333 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141304224686305) (lf 1130537662861443182) (lf 57349)) (node (lf 10773348927599370608674) (lf 1135001675037114412) (lf 1108013059601662032) (lf 10773348927599370608674)) (node (lf 581699) (lf 7527091324072197799966) (lf 581699) (lf 581699)) (node (lf 942187) (lf 139654889193596) (lf 942187) (lf 942187))) (node (node (lf 9731907719) (lf 3506477) (lf 76971183046668) (lf 9731907719)) (node (lf 90671650296583557193433100) (lf 1135024762163740739) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 12249052440094493458444) (lf 123156577386560) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 132506789388489) (lf 738675560569667598) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 96217938911371) (lf 3375457) (lf 972859988790345750) (lf 96217938911371)) (node (lf 31339638464533) (lf 95667175817262) (lf 31339638464533) (lf 31339638464533)) (node (lf 65426780905495) (lf 8264961095818015064110) (lf 65426780905495) (lf 65426780905495)) (node (lf 16040943791) (lf 891802896575283236) (lf 16040943791) (lf 16040943791))) (node (node (lf 14429642887) (lf 117657408552995) (lf 9076861025044543668262) (lf 14429642887)) (node (lf 516147) (lf 7527046286976412385308) (lf 516147) (lf 516147)) (node (lf 1663131) (lf 139650191573046) (lf 1663131) (lf 1663131)) (node (lf 13798732086116386390102) (lf 1130531062167699512) (lf 13798732086116386390102) (lf 13798732086116386390102)))) (node (node (node (lf 1335435) (lf 3449251) (lf 6124994647185017716744) (lf 1335435)) (node (lf 10846928735012479320070) (lf 1008905279020490804) (lf 9445795942803289505896) (lf 10846928735012479320070)) (node (lf 12027736550504451858498) (lf 7896125284738862252062) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 7852597349) (lf 828747552714588168) (lf 7852597349) (lf 7852597349))) (node (node (lf 9597722763) (lf 3211577) (lf 6051207674188580175886) (lf 9597722763)) (node (lf 8707709974640019669132) (lf 17046683715) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16040648847) (lf 1144037461929738336) (lf 16040648847) (lf 16040648847)) (node (lf 1941613) (lf 738675560972320788) (lf 1941613) (lf 1941613))) (node (node (lf 1543675923) (lf 3162479) (lf 828752495148138532) (lf 1543675923)) (node (lf 9002857885867424759972) (lf 1144014370574942262) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804116066455) (lf 9298167915131978907694) (lf 135804116066455) (lf 135804116066455)) (node (lf 62129722695761) (lf 1153011674963247140) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14563844233) (lf 954848888547205148) (lf 130849266335792) (lf 14563844233)) (node (lf 2056371) (lf 954848888547180572) (lf 2056371) (lf 2056371)) (node (lf 15101304989) (lf 1080987063388209216) (lf 15101304989) (lf 15101304989)) (node (lf 1040507) (lf 1071965573368102982) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1155205) (lf 3195157) (lf 828737103596027912) (lf 1155205)) (node (lf 92919941079177) (lf 116553870237760) (lf 92919941079177) (lf 92919941079177)) (node (lf 57729796874311) (lf 131951999451166) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449944167) (lf 1107970729612066824) (lf 7449944167) (lf 7449944167))) (node (node (lf 95118293049483) (lf 3227975) (lf 7969732111551181389844) (lf 95118293049483)) (node (lf 131403384971407) (lf 783713206245113886) (lf 131403384971407) (lf 131403384971407)) (node (lf 1513271053890756680) (lf 8264961094718503436332) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 132507057823917) (lf 1130533258775068692) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 12147925139) (lf 3342711) (lf 891802891542118436) (lf 12147925139)) (node (lf 93696104703966975552176150) (lf 13691387980) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 119311441764553) (lf 112162266251316) (lf 119311441764553) (lf 119311441764553)) (node (lf 140753663541484) (lf 1130534359494672422) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1286173) (lf 963857187447791646) (lf 1153056753127964720) (lf 1286173)) (node (lf 12685058221) (lf 123155772080156) (lf 12685058221) (lf 12685058221)) (node (lf 1843423) (lf 131954818023496) (lf 1843423) (lf 1843423)) (node (lf 9445872513900345000124) (lf 138005219033168) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 10134560903) (lf 3244321) (lf 8707908112678497615880) (lf 10134560903)) (node (lf 3154485291) (lf 963882476215304259) (lf 3154485291) (lf 3154485291)) (node (lf 14564270217) (lf 1080959579355742254) (lf 14564270217) (lf 14564270217)) (node (lf 16040911015) (lf 891797947766325260) (lf 16040911015) (lf 16040911015))) (node (node (lf 7527046286980775231620) (lf 3539285) (lf 9445831925420820168724) (lf 7527046286980775231620)) (node (lf 1369155863667154988) (lf 117659019640918) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 12544308438262711230484) (lf 8265060173910305767468) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 13503584177088541573222) (lf 137998776270870) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 30238650327059) (lf 3506559) (lf 9076770951952484466724) (lf 30238650327059)) (node (lf 9076626847213796245654) (lf 6641539521041959993372) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 778267) (lf 1144014369366474806) (lf 778267) (lf 778267)) (node (lf 13724904574675183108148) (lf 138004279394352) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 999903581552459918) (lf 783720904101576748) (lf 8560262136579375169606) (lf 999903581552459918)) (node (lf 8523341871) (lf 1134999475678314526) (lf 8523341871) (lf 8523341871)) (node (lf 141302345490649) (lf 139652204838996) (lf 141302345490649) (lf 141302345490649)) (node (lf 9445881521099197104318) (lf 1130537662458789992) (lf 9445881521099197104318) (lf 9445881521099197104318))))) (node (node (node (node (lf 90119) (lf 1157564759124345056) (lf 1130538762775740532) (lf 90119)) (node (lf 99517413531813) (lf 95668450885678) (lf 1153051255569743952) (lf 99517413531813)) (node (lf 13758963845) (lf 918821190502973470) (lf 13758963845) (lf 13758963845)) (node (lf 1925349) (lf 1130480481410842632) (lf 1925349) (lf 1925349))) (node (node (lf 13490004103) (lf 3211569) (lf 8560181039900245147660) (lf 13490004103)) (node (lf 90673421238059478307602444) (lf 15033172035) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 12249124504285802504204) (lf 1080973873006903368) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 1080992019110461640) (lf 891797947900542990) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 10671480967) (lf 3514795) (lf 9076843001849941131286) (lf 10671480967)) (node (lf 93091568025198314593337380) (lf 11678122030) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 103367511432038389123694614) (lf 954858784151830574) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 17114718383) (lf 972867689868099620) (lf 17114718383) (lf 17114718383))) (node (node (lf 100615985488007) (lf 131952335257712) (lf 101160438923312) (lf 100615985488007)) (node (lf 94905178124558540946620442) (lf 9297933718055750565916) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6510321741) (lf 13690830912) (lf 6510321741) (lf 6510321741)) (node (lf 135805995245751) (lf 1098979471933243419) (lf 135805995245751) (lf 135805995245751)))) (node (node (node (lf 872488965) (lf 3178761) (lf 738665108900970504) (lf 872488965)) (node (lf 88859811120685952352403462) (lf 1144013269854871604) (lf 9445804952201567518828) (lf 88859811120685952352403462)) (node (lf 12027736550504384708614) (lf 9298077834343338311710) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7852564517) (lf 85221278613512) (lf 7852564517) (lf 7852564517))) (node (node (lf 7453250302387237781643) (lf 3391803) (lf 7305649321597894688782) (lf 7453250302387237781643)) (node (lf 34637904994343) (lf 92369446895644) (lf 34637904994343) (lf 34637904994343)) (node (lf 130855441318030) (lf 17047027838) (lf 130855441318030) (lf 130855441318030)) (node (lf 68727060930605) (lf 85222083657748) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 12013723795) (lf 3375473) (lf 1044925280483147812) (lf 12013723795)) (node (lf 9002857885867424645268) (lf 117657408553024) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076770979996205891734) (lf 139649654702126) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 70926084153425) (lf 1130504672680280102) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 118757323341960) (lf 1080949679992627228) (lf 1062968266563715120) (lf 118757323341960)) (node (lf 9224227824150015983770) (lf 1134992876326354972) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16980353229) (lf 16107044928) (lf 16980353229) (lf 16980353229)) (node (lf 2056427) (lf 1130538759688732742) (lf 2056427) (lf 2056427)))) (node (node (node (lf 1105927) (lf 3277079) (lf 8560181037701221892104) (lf 1105927)) (node (lf 128104447402121) (lf 131952334995520) (lf 128104447402121) (lf 128104447402121)) (node (lf 57729259986953) (lf 9372080983420424912926) (lf 57729259986953) (lf 57729259986953)) (node (lf 7986864231) (lf 698136016963354636) (lf 7986864231) (lf 7986864231))) (node (node (lf 95117487743109) (lf 3375437) (lf 1153002877057630228) (lf 95117487743109)) (node (lf 1071961176664260774) (lf 900806796556959774) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16309199059) (lf 963864884029161516) (lf 16309199059) (lf 16309199059)) (node (lf 139104127590605) (lf 1130538756333289492) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 117110136283283) (lf 3375485) (lf 9002902910864219226148) (lf 117110136283283)) (node (lf 101717107859607) (lf 14228258900) (lf 101717107859607) (lf 101717107859607)) (node (lf 14564384969) (lf 123157382692916) (lf 14564384969) (lf 14564384969)) (node (lf 7986913395) (lf 1130538757541249062) (lf 7986913395) (lf 7986913395))) (node (node (lf 121506572181645) (lf 1080950779504255006) (lf 1044936275599687736) (lf 121506572181645)) (node (lf 16980091053) (lf 9372026939125384740892) (lf 16980091053) (lf 16980091053)) (node (lf 17114587351) (lf 116561923440716) (lf 17114587351) (lf 17114587351)) (node (lf 70927023792239) (lf 1062968269717995608) (lf 70927023792239) (lf 70927023792239)))) (node (node (node (lf 11208351879) (lf 3227941) (lf 9003074032256896827400) (lf 11208351879)) (node (lf 11745452171) (lf 13690830915) (lf 11745452171) (lf 11745452171)) (node (lf 1663051) (lf 963869287578779700) (lf 1663051) (lf 1663051)) (node (lf 9076870068535266164902) (lf 972862741059141644) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9961448981879698046982) (lf 3490135) (lf 7305649325995941199894) (lf 9961448981879698046982)) (node (lf 12148170899) (lf 783720902826508332) (lf 12148170899) (lf 12148170899)) (node (lf 14832836821) (lf 8855446056262632734764) (lf 14832836821) (lf 14832836821)) (node (lf 13503584177088541540398) (lf 1062934734277804054) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 47832447049751) (lf 86871082819614) (lf 9076843009546522525732) (lf 47832447049751)) (node (lf 35737953558581) (lf 86871887822876) (lf 35737953558581) (lf 35737953558581)) (node (lf 1810643) (lf 116560447045686) (lf 1810643) (lf 1810643)) (node (lf 139104664461525) (lf 138004682096688) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 6510092319) (lf 94568939257900) (lf 9003056051943247773766) (lf 6510092319)) (node (lf 17114325175) (lf 8264916051025648255006) (lf 17114325175) (lf 17114325175)) (node (lf 1153045214564942040) (lf 131955757547606) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 70927023841377) (lf 1153059508886437992) (lf 70927023841377) (lf 70927023841377))))) (node (node (node (node (lf 1106053) (lf 3187075) (lf 630578719991365640) (lf 1106053)) (node (lf 125906229469349) (lf 1080959579020197934) (lf 9076843038133824847960) (lf 125906229469349)) (node (lf 14295867525) (lf 1080950779504230430) (lf 14295867525) (lf 14295867525)) (node (lf 1990887) (lf 698140414741495816) (lf 1990887) (lf 1990887))) (node (node (lf 13490004101) (lf 3375413) (lf 1062926485121794060) (lf 13490004101)) (node (lf 103915460010125) (lf 16107462768) (lf 103915460010125) (lf 103915460010125)) (node (lf 14832738445) (lf 1080980470076670036) (lf 14832738445) (lf 14832738445)) (node (lf 1080992019110232232) (lf 1044920335231418382) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 79724190736521) (lf 3178857) (lf 9445831926520331796502) (lf 79724190736521)) (node (lf 103916265447589) (lf 12080775220) (lf 103916265447589) (lf 103916265447589)) (node (lf 135804653084887) (lf 1144009971319963694) (lf 135804653084887) (lf 135804653084887)) (node (lf 62129856946257) (lf 1062939682415673380) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 7896026205551422750854) (lf 139647641436195) (lf 1098979471933243440) (lf 7896026205551422750854)) (node (lf 1548443) (lf 95667980976156) (lf 1548443) (lf 1548443)) (node (lf 8389369941) (lf 14227767360) (lf 8389369941) (lf 8389369941)) (node (lf 135805189939383) (lf 108862053679174) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 2483134469) (lf 3293449) (lf 8560036922513145774088) (lf 2483134469)) (node (lf 127005875314855) (lf 1080963977066709046) (lf 9445831974898843418734) (lf 127005875314855)) (node (lf 127008023060679) (lf 8265105202209998159902) (lf 127008023060679) (lf 127008023060679)) (node (lf 15638241445) (lf 1044920334828765192) (lf 15638241445) (lf 15638241445))) (node (node (lf 42334217805837) (lf 3522875) (lf 8781388847497343172622) (lf 42334217805837)) (node (lf 25841409253391) (lf 85771571167260) (lf 25841409253391) (lf 25841409253391)) (node (lf 53331750395977) (lf 95669054717996) (lf 53331750395977) (lf 53331750395977)) (node (lf 110016824881924623630630956) (lf 1130512368053829652) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 1220629) (lf 3195253) (lf 1107975676205858852) (lf 1220629)) (node (lf 65424767508531) (lf 138548129792064) (lf 65424767508531) (lf 65424767508531)) (node (lf 53332287348821) (lf 100067638165556) (lf 53332287348821) (lf 53332287348821)) (node (lf 111225898279995991998988336) (lf 137999850012710) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 118759605043336) (lf 92369916772382) (lf 1108013059601662000) (lf 118759605043336)) (node (lf 4362575901) (lf 8265060165114212745244) (lf 4362575901) (lf 4362575901)) (node (lf 1826911) (lf 17046683712) (lf 1826911) (lf 1826911)) (node (lf 114852675792889672121417788) (lf 138003205521488) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 4764803079) (lf 3391773) (lf 972852292208951304) (lf 4764803079)) (node (lf 128105521160329) (lf 138549404860480) (lf 128105521160329) (lf 128105521160329)) (node (lf 57730333745161) (lf 918828893258481708) (lf 57730333745161) (lf 57730333745161)) (node (lf 7986798631) (lf 738675560435449868) (lf 7986798631) (lf 7986798631))) (node (node (lf 112711552868493) (lf 3490125) (lf 9076689878363098628116) (lf 112711552868493)) (node (lf 8781505959233624260750) (lf 10604380190) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1089988771796639890) (lf 7527172396562072010796) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 9298240007368016167084) (lf 747682760361295894) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 12147925125) (lf 3473789) (lf 1062939679261327396) (lf 12147925125)) (node (lf 135801968418983) (lf 15033565280) (lf 135801968418983) (lf 135801968418983)) (node (lf 15101272265) (lf 138550545711156) (lf 15101272265) (lf 15101272265)) (node (lf 16577880275) (lf 138001057775664) (lf 16577880275) (lf 16577880275))) (node (node (lf 990895282651873420) (lf 1134993975838007326) (lf 9076861034940148318264) (lf 990895282651873420)) (node (lf 4362592311) (lf 774711505488019486) (lf 4362592311) (lf 4362592311)) (node (lf 17114587295) (lf 9298167931624653324364) (lf 17114587295) (lf 17114587295)) (node (lf 115457101795695841518534718) (lf 1130537661385048152) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 13356032135) (lf 3211559) (lf 9445840926023005159432) (lf 13356032135)) (node (lf 1417261) (lf 1008922871206674499) (lf 1417261) (lf 1417261)) (node (lf 1925323) (lf 100066832941110) (lf 1925323) (lf 1925323)) (node (lf 1621357445551800420) (lf 1062934733606715404) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 96216999387275) (lf 3277145) (lf 8781388851895389683734) (lf 96216999387275)) (node (lf 16308920467) (lf 918828891647868972) (lf 16308920467) (lf 16308920467)) (node (lf 16443482325) (lf 131952938975276) (lf 16443482325) (lf 16443482325)) (node (lf 140203907735783) (lf 1130538756467507222) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10256777044239291965446) (lf 95668451541038) (lf 9445831934216913190948) (lf 10256777044239291965446)) (node (lf 12416639157) (lf 819747501627588636) (lf 12416639157) (lf 12416639157)) (node (lf 1827027) (lf 9298122883533751631926) (lf 1827027) (lf 1827027)) (node (lf 1135041812513980596) (lf 138005219033136) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 303139) (lf 918828892922937388) (lf 9445840960107865620550) (lf 303139)) (node (lf 1144019320927797406) (lf 8264925058224903012382) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 843877) (lf 9298240000213807661152) (lf 843877) (lf 843877)) (node (lf 70927023611969) (lf 1130537662727225452) (lf 70927023611969) (lf 70927023611969))))) (node (node (node (node (lf 1138823) (lf 3260675) (lf 7305577260705321746440) (lf 1138823)) (node (lf 8412490009117514285188) (lf 98966985769012) (lf 9445831962804215513176) (lf 8412490009117514285188)) (node (lf 125358554284164) (lf 8265042151815214858270) (lf 125358554284164) (lf 125358554284164)) (node (lf 1990819) (lf 747682759421771784) (lf 1990819) (lf 1990819))) (node (node (lf 13490266249) (lf 3522869) (lf 9003074034455920082956) (lf 13490266249)) (node (lf 846771849111306380) (lf 1144046257687216240) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 13624729743) (lf 14362673238) (lf 13624729743) (lf 13624729743)) (node (lf 15906726091) (lf 1130534357884059662) (lf 15906726091) (lf 15906726091))) (node (node (lf 9731948684) (lf 3309929) (lf 747687703466000420) (lf 9731948684)) (node (lf 134702591025301) (lf 954863186225037366) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804116164807) (lf 8265105211006091182126) (lf 135804116164807) (lf 135804116164807)) (node (lf 62129856913457) (lf 1098968479434702884) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 12416376969) (lf 783715955829489692) (lf 1062958370958917680) (lf 12416376969)) (node (lf 1564827) (lf 98966515908636) (lf 1564827) (lf 1564827)) (node (lf 8389369885) (lf 1080981565829988416) (lf 8389369885) (lf 8389369885)) (node (lf 1112522164304265398) (lf 1044943975603830854) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 11074084997) (lf 3260685) (lf 972852292208689160) (lf 11074084997)) (node (lf 8486322024707362447522) (lf 1135007169977540662) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 127008023044231) (lf 8855446048566051340318) (lf 127008023044231) (lf 127008023044231)) (node (lf 2007269) (lf 1071941932593037320) (lf 2007269) (lf 2007269))) (node (node (lf 9887797121271134789636) (lf 3522881) (lf 6051207677487115059220) (lf 9887797121271134789636)) (node (lf 91277957943850287122169894) (lf 1080949682140479516) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 12396716473473078755400) (lf 98967589650476) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 132507057873069) (lf 1130522263658627092) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 10182836931262867980292) (lf 3228023) (lf 7969822192339821985828) (lf 10182836931262867980292)) (node (lf 65424633258023) (lf 1080973871396290632) (lf 65424633258023) (lf 65424633258023)) (node (lf 1549287205854937160) (lf 12080119860) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 141303419363561) (lf 1130531060959739942) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1286299) (lf 86865915412510) (lf 1153051255569743920) (lf 1286299)) (node (lf 8389107765) (lf 9371900838335818137628) (lf 8389107765) (lf 8389107765)) (node (lf 8523604055) (lf 8265105225299742343240) (lf 8523604055) (lf 8523604055)) (node (lf 141304224719037) (lf 138004547862608) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 2617434119) (lf 3522845) (lf 1107960283043332104) (lf 2617434119)) (node (lf 8560118005452542083208) (lf 1080973869248479299) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 128107668906183) (lf 819750800967778350) (lf 128107668906183) (lf 128107668906183)) (node (lf 15638257863) (lf 85221546786828) (lf 15638257863) (lf 15638257863))) (node (node (lf 6346382602072256233604) (lf 3375445) (lf 1153002877057892372) (lf 6346382602072256233604)) (node (lf 62126769446957) (lf 98967321968692) (lf 62126769446957) (lf 62126769446957)) (node (lf 12544200349672429731860) (lf 9298059827641410191404) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 9298240007367613317292) (lf 1130504671606538262) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 117108525670533) (lf 3383707) (lf 1153011673150914596) (lf 117108525670533)) (node (lf 135801968320663) (lf 17046831230) (lf 135801968320663) (lf 135801968320663)) (node (lf 761931) (lf 963870381587300406) (lf 761931) (lf 761931)) (node (lf 2007157) (lf 16844980272) (lf 2007157) (lf 2007157))) (node (node (lf 86441664369572064459407374) (lf 11275624512) (lf 1044943972181082182) (lf 86441664369572064459407374)) (node (lf 4228309039) (lf 900812295054622750) (lf 4228309039) (lf 4228309039)) (node (lf 6510288977) (lf 117661971955796) (lf 6510288977) (lf 6510288977)) (node (lf 140204310388959) (lf 1130533264412213352) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 1188989884648439812) (lf 3326247) (lf 738667310071709708) (lf 1188989884648439812)) (node (lf 59926672416805) (lf 1135023662652096579) (lf 59926672416805) (lf 59926672416805)) (node (lf 44535388921869) (lf 12215189558) (lf 44535388921869) (lf 44535388921869)) (node (lf 1621357445551784008) (lf 1098963530625744908) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 9731956871) (lf 3440987) (lf 1098960780235505686) (lf 9731956871)) (node (lf 31339638579221) (lf 1135001673762045996) (lf 31339638579221) (lf 31339638579221)) (node (lf 1761367) (lf 98967723868206) (lf 1761367) (lf 1761367)) (node (lf 140203907735727) (lf 90170355744804) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10671546503) (lf 109960827043907) (lf 1153012772662280230) (lf 10671546503)) (node (lf 499763) (lf 11275567132) (lf 499763) (lf 499763)) (node (lf 1728715) (lf 9298167919530025418806) (lf 1728715) (lf 1728715)) (node (lf 1135041811574325428) (lf 101165472284728) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 1400995) (lf 1008900885470511148) (lf 1108004263508508752) (lf 1400995)) (node (lf 70922862534705) (lf 7527082316872943042590) (lf 70922862534705) (lf 70922862534705)) (node (lf 827427) (lf 9372081019704308629600) (lf 827427) (lf 827427)) (node (lf 70926084087873) (lf 1130538762238869612) (lf 70926084087873) (lf 70926084087873)))))) (node (node (node (node (node (lf 90117) (lf 1157564759124345056) (lf 1108016360619688046) (lf 90117)) (node (lf 10773348923200854310916) (lf 1144008874291871788) (lf 1071986461069115472) (lf 10773348923200854310916)) (node (lf 614467) (lf 8264961087021922041886) (lf 614467) (lf 614467)) (node (lf 876579) (lf 10402881584) (lf 876579) (lf 876579))) (node (node (lf 92918464454791) (lf 3359023) (lf 972854491231944716) (lf 92918464454791)) (node (lf 90673421238059478307651620) (lf 1144031961552699459) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12249124497688531386380) (lf 1376320) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 132506789388457) (lf 747682759824424974) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 10671480971) (lf 3408225) (lf 1044917583902015510) (lf 10671480971)) (node (lf 64325255864357) (lf 900815592649981998) (lf 64325255864357) (lf 64325255864357)) (node (lf 103367511432038939215151174) (lf 8855256906177794457646) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17114718439) (lf 1130512369127571492) (lf 17114718439) (lf 17114718439))) (node (node (lf 14429905047) (lf 117657408553027) (lf 9445795906519405789222) (lf 14429905047)) (node (lf 516139) (lf 7822194192156302082076) (lf 516139) (lf 516139)) (node (lf 9224371956932425629850) (lf 13422362688) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 13798700558169410289718) (lf 1062950677531951160) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 1335443) (lf 3482023) (lf 7305586267904576503816) (lf 1335443)) (node (lf 10847144912193109418018) (lf 1080962874132160564) (lf 9076897090125446414440) (lf 10847144912193109418018)) (node (lf 12027664485213765386246) (lf 8265060166213724373022) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 7047258149) (lf 1130504670667014152) (lf 7047258149) (lf 7047258149))) (node (node (lf 11476770955) (lf 3277113) (lf 6125057700878335901710) (lf 11476770955)) (node (lf 1062952877763625100) (lf 1144052854756982908) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 16040845455) (lf 16107503728) (lf 16040845455) (lf 16040845455)) (node (lf 68727060930667) (lf 1130493676355878932) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 10134659219) (lf 3244399) (lf 891802890870849572) (lf 10134659219)) (node (lf 9002857885867424759956) (lf 109960827043904) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9076798002144061571270) (lf 9371954891426951331886) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 62129722695729) (lf 1153059504323035172) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 14564139157) (lf 963856087936163868) (lf 134148203872304) (lf 14564139157)) (node (lf 1400987) (lf 963856087936139292) (lf 1400987) (lf 1400987)) (node (lf 14832804045) (lf 15033172032) (lf 14832804045) (lf 14832804045)) (node (lf 2072827) (lf 1130534361642156102) (lf 2072827) (lf 2072827)))) (node (node (node (lf 11074183301) (lf 3277077) (lf 8560117987306438590472) (lf 11074183301)) (node (lf 128104447402149) (lf 117653516083264) (lf 128104447402149) (lf 128104447402149)) (node (lf 44535120453641) (lf 9298239963929923944478) (lf 44535120453641) (lf 44535120453641)) (node (lf 7986815079) (lf 1130538755527983112) (lf 7986815079) (lf 7986815079))) (node (node (lf 112710479093899) (lf 3260743) (lf 8560027921910960783380) (lf 112710479093899)) (node (lf 131404458746023) (lf 810734804009386014) (lf 131404458746023) (lf 131404458746023)) (node (lf 12396716473473078755400) (lf 100067101294636) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 139104396091597) (lf 1071941933398343700) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 14295408787) (lf 3449251) (lf 7969885242734605287460) (lf 14295408787)) (node (lf 93696104730989123407757334) (lf 1135019265948090444) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 14564384981) (lf 116560312827956) (lf 14564384981) (lf 14564384981)) (node (lf 140753663541480) (lf 1098969578946330662) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 1946329101) (lf 1008895937332641822) (lf 891813886658396216) (lf 1946329101)) (node (lf 12685058205) (lf 9298167905236374257692) (lf 12685058205) (lf 12685058205)) (node (lf 17114603743) (lf 9298239987019668127816) (lf 17114603743) (lf 17114603743)) (node (lf 9445872513899808129212) (lf 140754333728848) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 11208302727) (lf 3277089) (lf 9003056017858387312648) (lf 11208302727)) (node (lf 11745468587) (lf 1008918473160097859) (lf 11745468587) (lf 11745468587)) (node (lf 15638012041) (lf 819754099502661684) (lf 15638012041) (lf 15638012041)) (node (lf 16577781959) (lf 1130512367516958732) (lf 16577781959) (lf 16577781959))) (node (node (lf 7527046286980976582788) (lf 3359063) (lf 6125057705276382412822) (lf 7527046286980976582788)) (node (lf 1466419) (lf 131952670802032) (lf 1466419) (lf 1466419)) (node (lf 14564368595) (lf 8855355984270085161004) (lf 14564368595) (lf 14564368595)) (node (lf 110621361578709332567834670) (lf 1130522263792844822) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 47830836371475) (lf 3539327) (lf 8707908128071660404772) (lf 47830836371475)) (node (lf 9076653869361651826838) (lf 7526983236581629083676) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 680011) (lf 8855337975369133785142) (lf 680011) (lf 680011)) (node (lf 139104664576213) (lf 129752774836272) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 8191210140077751713934) (lf 810742501865848876) (lf 8707836089169320017990) (lf 8191210140077751713934)) (node (lf 8523341855) (lf 6420241643651337650206) (lf 8523341855) (lf 8523341855)) (node (lf 141302345474265) (lf 8855446079352376918102) (lf 141302345474265) (lf 141302345474265)) (node (lf 9408965512754617893054) (lf 1108013062084804712) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 155655) (lf 141304291786976) (lf 1153059509691744372) (lf 155655)) (node (lf 95119098552453) (lf 900815593925050414) (lf 1153055653616320592) (lf 95119098552453)) (node (lf 14295834757) (lf 954849988058808350) (lf 14295834757) (lf 14295834757)) (node (lf 1990885) (lf 698136016694919176) (lf 1990885) (lf 1990885))) (node (node (lf 9731907717) (lf 3244337) (lf 8707754992490189996044) (lf 9731907717)) (node (lf 95119232770189) (lf 1135030262339436640) (lf 95119232770189) (lf 95119232770189)) (node (lf 15906480331) (lf 13423149128) (lf 15906480331) (lf 15906480331)) (node (lf 1080992019110461608) (lf 1130512367651176462) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 11745222791) (lf 3539297) (lf 9076861016248450646038) (lf 11745222791)) (node (lf 93091568025198314593337364) (lf 1144009972528431150) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 119311441748167) (lf 963865983540789294) (lf 119311441748167) (lf 119311441748167)) (node (lf 9372026984762366017710) (lf 1130522264732368932) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 118208171532423) (lf 1335440) (lf 1044936275599491120) (lf 118208171532423)) (node (lf 1564861) (lf 7822203199355556839452) (lf 1564861) (lf 1564861)) (node (lf 8389402717) (lf 963886874261880896) (lf 8389402717) (lf 8389402717)) (node (lf 140204310323415) (lf 1130537659237564472) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 1409359877) (lf 3211529) (lf 738665111048454152) (lf 1409359877)) (node (lf 100617059377319) (lf 100066497396790) (lf 9076897092324469669996) (lf 100617059377319)) (node (lf 14430052551) (lf 9371864810638310735902) (lf 14430052551) (lf 14430052551)) (node (lf 15906709733) (lf 137997836746760) (lf 15906709733) (lf 15906709733))) (node (node (lf 1155085) (lf 3440955) (lf 738668409583337486) (lf 1155085)) (node (lf 26941189316623) (lf 774704907478728732) (lf 26941189316623) (lf 26941189316623)) (node (lf 130856783528078) (lf 6641611587432091074604) (lf 130856783528078) (lf 130856783528078)) (node (lf 62129722466349) (lf 137998641790996) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 14161207443) (lf 3408241) (lf 1062939679261065252) (lf 14161207443)) (node (lf 1499191) (lf 123154966773824) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061472918) (lf 7379517383576880857140) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 70926084153393) (lf 891803996086911014) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 118759605059732) (lf 10940022812) (lf 1153040260453302320) (lf 118759605059732)) (node (lf 1548349) (lf 1144000075715313692) (lf 1548349) (lf 1548349)) (node (lf 14832738461) (lf 1135039055815114816) (lf 14832738461) (lf 14832738461)) (node (lf 2072701) (lf 1153030366660919366) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1006706695) (lf 3293463) (lf 8707754990291166740488) (lf 1006706695)) (node (lf 101716168319113) (lf 524323) (lf 101716168319113) (lf 101716168319113)) (node (lf 57730333810761) (lf 783720904437121068) (lf 57730333810761) (lf 57730333810761)) (node (lf 7449927751) (lf 698139315498287116) (lf 7449927751) (lf 7449927751))) (node (node (lf 112709673787525) (lf 3391821) (lf 828743700665794580) (lf 112709673787525)) (node (lf 1071952929991475342) (lf 963857191340261406) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14295916691) (lf 1008900880973955116) (lf 14295916691) (lf 14295916691)) (node (lf 139104127590573) (lf 1153059503249293332) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10537312389) (lf 3391869) (lf 9076689887159191650340) (lf 10537312389)) (node (lf 135802102669479) (lf 1080981567977685078) (lf 135802102669479) (lf 135802102669479)) (node (lf 123709622493385) (lf 9298167918430513791028) (lf 123709622493385) (lf 123709622493385)) (node (lf 16577896691) (lf 1153012774474874918) (lf 16577896691) (lf 16577896691))) (node (node (lf 846763051944411276) (lf 10940039198) (lf 1062950674377605176) (lf 846763051944411276)) (node (lf 16980091037) (lf 138548935098396) (lf 16980091037) (lf 16980091037)) (node (lf 14967038111) (lf 9298113888429124780108) (lf 14967038111) (lf 14967038111)) (node (lf 115457138711704186634747966) (lf 1130533263338471512) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 13355835527) (lf 3260709) (lf 9076861008551869251592) (lf 13355835527)) (node (lf 15772016811) (lf 1135019267223158860) (lf 15772016811) (lf 15772016811)) (node (lf 1679563) (lf 1008905283852566580) (lf 1679563) (lf 1679563)) (node (lf 1908841) (lf 1130522263121756172) (lf 1908841) (lf 1908841))) (node (node (lf 1215997189164187654) (lf 3539287) (lf 738672807629848598) (lf 1215997189164187654)) (node (lf 16308936883) (lf 810742500590780460) (lf 16308936883) (lf 16308936883)) (node (lf 16443449557) (lf 123156845821996) (lf 16443449557) (lf 16443449557)) (node (lf 140203907735787) (lf 1071941933532561430) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10256632915856606773254) (lf 11275624592) (lf 9003074047650059616292) (lf 10256632915856606773254)) (node (lf 171527639580724) (lf 9297870667660967264284) (lf 171527639580724) (lf 171527639580724)) (node (lf 1810635) (lf 8265105215404137693238) (lf 1810635) (lf 1810635)) (node (lf 139104664461493) (lf 134150821412912) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 6510092317) (lf 94562496806956) (lf 9076843028238220197958) (lf 6510092317)) (node (lf 12819226783) (lf 8855211861385427648542) (lf 12819226783) (lf 12819226783)) (node (lf 140752589668572) (lf 138552827412566) (lf 140752589668572) (lf 140752589668572)) (node (lf 70927023841345) (lf 1071986464089030764) (lf 70927023841345) (lf 70927023841345))))) (node (node (node (node (lf 1138821) (lf 3195139) (lf 7969624018563054534664) (lf 1138821)) (node (lf 125905424130181) (lf 11678277678) (lf 9003074076237361938520) (lf 125905424130181)) (node (lf 125358554317000) (lf 10603724830) (lf 125358554317000) (lf 125358554317000)) (node (lf 1892515) (lf 1130485978969063432) (lf 1892515) (lf 1892515))) (node (node (lf 11342585993) (lf 3391797) (lf 1098955282677628940) (lf 11342585993)) (node (lf 130304812884133) (lf 16107044931) (lf 130304812884133) (lf 130304812884133)) (node (lf 15906480269) (lf 14228455508) (lf 15906480269) (lf 15906480269)) (node (lf 1080992018976014504) (lf 1130531059349127182) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 79724123619464) (lf 3211625) (lf 747687701318516772) (lf 79724123619464)) (node (lf 103916265447573) (lf 1144013271063314484) (lf 103916265447573) (lf 103916265447573)) (node (lf 135804250415303) (lf 109962840309806) (lf 135804250415303) (lf 135804250415303)) (node (lf 62129856946225) (lf 1130533259848810532) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10134659209) (lf 139648916652158) (lf 1153022668266995760) (lf 10134659209)) (node (lf 2056381) (lf 810733699129049116) (lf 2056381) (lf 2056381)) (node (lf 6241820701) (lf 1135023662652096576) (lf 6241820701) (lf 6241820701)) (node (lf 1144050111280365782) (lf 138001997496390) (lf 1144050111280365782) (lf 1144050111280365782)))) (node (node (node (lf 2483200005) (lf 3326217) (lf 8707610875103090622472) (lf 2483200005)) (node (lf 100617059360903) (lf 12215148598) (lf 9445840982098098176110) (lf 100617059360903)) (node (lf 118210990497927) (lf 117658348077086) (lf 118210990497927) (lf 118210990497927)) (node (lf 16443613413) (lf 1130531058946473992) (lf 16443613413) (lf 16443613413))) (node (node (lf 9887652997285959254020) (lf 3350935) (lf 9002749776382260445198) (lf 9887652997285959254020)) (node (lf 34637770711055) (lf 900805697045331996) (lf 34637770711055) (lf 34637770711055)) (node (lf 62127843418185) (lf 7527082324569524437036) (lf 62127843418185) (lf 62127843418185)) (node (lf 110016382146554406048989228) (lf 81369229385748) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 29139004465171) (lf 3277173) (lf 1153011673150652452) (lf 29139004465171)) (node (lf 31339772698647) (lf 139647641436224) (lf 31339772698647) (lf 31339772698647)) (node (lf 48934106603593) (lf 954862082686713908) (lf 48934106603593) (lf 48934106603593)) (node (lf 111225898279994892218925104) (lf 972868789379727398) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 1269787) (lf 774706001822973982) (lf 1071986461069115440) (lf 1269787)) (node (lf 8389140541) (lf 112160655638556) (lf 8389140541) (lf 8389140541)) (node (lf 6510338135) (lf 1144052852273938496) (lf 6510338135) (lf 6510338135)) (node (lf 114852565098911132447113276) (lf 127553751547984) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1543626759) (lf 3440925) (lf 1044909887320621064) (lf 1543626759)) (node (lf 828755251310133384) (lf 138546787147840) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 14564270279) (lf 1008900885806055468) (lf 14564270279) (lf 14564270279)) (node (lf 6912794663) (lf 1130493675819008012) (lf 6912794663) (lf 6912794663))) (node (node (lf 95118293049477) (lf 3178833) (lf 1044916484390387732) (lf 95118293049477)) (node (lf 35737416622125) (lf 1144001176435408926) (lf 35737416622125) (lf 35737416622125)) (node (lf 1744981) (lf 7822320301741961707564) (lf 1744981) (lf 1744981)) (node (lf 8855504637150434525356) (lf 1130494776001740822) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 14295408773) (lf 3506557) (lf 1071946878650286116) (lf 14295408773)) (node (lf 135801968418967) (lf 16107307120) (lf 135801968418967) (lf 135801968418967)) (node (lf 1008925627905638600) (lf 139650057355316) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 16577880243) (lf 108862053597232) (lf 16577880243) (lf 16577880243))) (node (node (lf 8117414155484147122316) (lf 1144003926154002462) (lf 9445795916415010439224) (lf 8117414155484147122316)) (node (lf 4362592303) (lf 783718704742776862) (lf 4362592303) (lf 4362592303)) (node (lf 1843297) (lf 131955086458956) (lf 1843297) (lf 1843297)) (node (lf 141304358953199) (lf 1130538760896692312) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 1122313) (lf 3227943) (lf 6051171644292049518604) (lf 1122313)) (node (lf 26941055131685) (lf 1080980466318344259) (lf 26941055131685) (lf 26941055131685)) (node (lf 1663115) (lf 900819992307105846) (lf 1663115) (lf 1663115)) (node (lf 13282160193960349040712) (lf 1130533258238197772) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 9731956875) (lf 3342681) (lf 9002749780780306956310) (lf 9731956875)) (node (lf 8929043885775664726162) (lf 954857688666898476) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14832803989) (lf 138550008840236) (lf 14832803989) (lf 14832803989)) (node (lf 16175194343) (lf 1153059503383511062) (lf 16175194343) (lf 16175194343))) (node (node (lf 10671546515) (lf 98965710602275) (lf 91264834207782) (lf 10671546515)) (node (lf 12416639145) (lf 92369446240284) (lf 12416639145) (lf 12416639145)) (node (lf 1827019) (lf 9371909859828724056118) (lf 1827019) (lf 1827019)) (node (lf 1135041812513849524) (lf 140747891277872) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 319523) (lf 954857689941966892) (lf 1044953867785797712) (lf 319523)) (node (lf 4362592313) (lf 8855220868584682405918) (lf 4362592313) (lf 4362592313)) (node (lf 876645) (lf 9372026976508780085344) (lf 876645) (lf 876645)) (node (lf 70926889525345) (lf 1108015258624950299) (lf 70926889525345) (lf 70926889525345))))) (node (node (node (node (lf 1204359) (lf 3285391) (lf 666607517010395144) (lf 1204359)) (node (lf 8412526037914533249156) (lf 98960543318068) (lf 9445840970003470270552) (lf 8412526037914533249156)) (node (lf 125358554316932) (lf 8855337962174994251806) (lf 125358554316932) (lf 125358554316932)) (node (lf 1089999768121016482) (lf 1130494775062216712) (lf 1089999768121016482) (lf 1089999768121016482))) (node (node (lf 7379454313395251101828) (lf 3424567) (lf 9076861010750892507148) (lf 7379454313395251101828)) (node (lf 1062952877763674276) (lf 16912769148) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 16040681615) (lf 1080987067146436704) (lf 16040681615) (lf 16040681615)) (node (lf 15906726059) (lf 1153006726288506894) (lf 15906726059) (lf 15906726059))) (node (node (lf 9731948680) (lf 3342697) (lf 7969741127546529169444) (lf 9731948680)) (node (lf 134702859460757) (lf 1008906381753581622) (lf 134702859460757) (lf 134702859460757)) (node (lf 118211661586583) (lf 117659421818926) (lf 118211661586583) (lf 118211661586583)) (node (lf 70926084202545) (lf 1130537657895387172) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 14563860617) (lf 810737553593761820) (lf 1153030364848504880) (lf 14563860617)) (node (lf 2056383) (lf 7822239228152575868956) (lf 2056383) (lf 2056383)) (node (lf 15101305045) (lf 14362001472) (lf 15101305045) (lf 15101305045)) (node (lf 1144050110474928310) (lf 1130531063107223622) (lf 1144050110474928310) (lf 1144050110474928310)))) (node (node (node (lf 1122437) (lf 3162383) (lf 1044909887320358920) (lf 1122437)) (node (lf 8486285992611741450374) (lf 109955995164736) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1035945575462789254) (lf 123155906297886) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 16443547813) (lf 1130534357481406472) (lf 16443547813) (lf 16443547813))) (node (node (lf 86321394720907) (lf 3547567) (lf 738671705970737172) (lf 86321394720907)) (node (lf 91277957943850287122169870) (lf 10470162460) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1513262256791060552) (lf 9297969755648862617644) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 139104127639757) (lf 1044920335634071572) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 10182981046450943836164) (lf 3252619) (lf 8560118002699601379364) (lf 10182981046450943836164)) (node (lf 65424633159703) (lf 13422952520) (lf 65424633159703) (lf 65424633159703)) (node (lf 1549291054346977352) (lf 7896107282434980642868) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 141303419347177) (lf 1062940781927301158) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1302683) (lf 900806791725080606) (lf 1153052355081388080) (lf 1302683)) (node (lf 4094009373) (lf 8265105201110486532124) (lf 4094009373) (lf 4094009373)) (node (lf 6376054815) (lf 117661166649416) (lf 6376054815) (lf 6376054815)) (node (lf 141304224653501) (lf 130852286480464) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 4764917767) (lf 3359007) (lf 1152996279988125704) (lf 4764917767)) (node (lf 1044936279962468488) (lf 13423108168) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 119310502125705) (lf 900815594260594734) (lf 119310502125705) (lf 119310502125705)) (node (lf 15638257831) (lf 137998104920076) (lf 15638257831) (lf 15638257831))) (node (node (lf 7526974222789667537028) (lf 3391829) (lf 9076843000750429503508) (lf 7526974222789667537028)) (node (lf 1369129474381430828) (lf 100066833596470) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 102762974726248130400632852) (lf 9371846803936382615596) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1957999) (lf 891797948437413910) (lf 1957999) (lf 1957999))) (node (node (lf 117110136348821) (lf 3408255) (lf 8560262117887677497380) (lf 117110136348821)) (node (lf 7010591510958326464662) (lf 1144052853481914492) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 761883) (lf 1008906378532094006) (lf 761883) (lf 761883)) (node (lf 68727329415221) (lf 118757658394672) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 855771350710796430) (lf 109962438402120) (lf 1062958370958999622) (lf 855771350710796430)) (node (lf 4228309023) (lf 918826693564137502) (lf 4228309023) (lf 4228309023)) (node (lf 8657838169) (lf 123159530176596) (lf 8657838169) (lf 8657838169)) (node (lf 9445881521099734106334) (lf 1071984265065775208) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1188989884648439812) (lf 3375405) (lf 7969732107153134878732) (lf 1188989884648439812)) (node (lf 59926672416781) (lf 1144030862041055299) (lf 59926672416781) (lf 59926672416781)) (node (lf 59928551710733) (lf 109962437656640) (lf 59928551710733) (lf 59928551710733)) (node (lf 132506789404873) (lf 1107970729880502284) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 96217938927759) (lf 3473755) (lf 1153003976569258006) (lf 96217938927759)) (node (lf 64325255864371) (lf 1144008873016803372) (lf 64325255864371) (lf 64325255864371)) (node (lf 65426915254343) (lf 819750793988456494) (lf 65426915254343) (lf 65426915254343)) (node (lf 16175194287) (lf 137999715532836) (lf 16175194287) (lf 16175194287))) (node (node (lf 12282224791) (lf 112159850332227) (lf 8560181054193896308774) (lf 12282224791)) (node (lf 499755) (lf 1134999475544096796) (lf 499755) (lf 499755)) (node (lf 2056403) (lf 9371954895824997842998) (lf 2056403) (lf 2056403)) (node (lf 2023543) (lf 138001057972280) (lf 2023543) (lf 2023543))) (node (node (lf 1466531) (lf 1008900880973979692) (lf 1062977062656868432) (lf 1466531)) (node (lf 8657575993) (lf 8855247890182446678046) (lf 8657575993) (lf 8657575993)) (node (lf 876647) (lf 138554572243056) (lf 876647) (lf 876647)) (node (lf 141304359002353) (lf 1153051255569743899) (lf 141304359002353) (lf 141304359002353)))))) (node (node (node (node (node (lf 155653) (lf 141304291885296) (lf 1130538762373087342) (lf 155653)) (node (lf 10773348927598900822020) (lf 1144008871808360492) (lf 1099008059235991632) (lf 10773348927598900822020)) (node (lf 680003) (lf 100066161770526) (lf 680003) (lf 680003)) (node (lf 106994141370981130044981282) (lf 129752774959212) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 110510650499207) (lf 3457327) (lf 891789697402585100) (lf 110510650499207)) (node (lf 90673421184014633310388236) (lf 1080987066810892384) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 100344827939109294114947084) (lf 138549740404800) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 128108474212521) (lf 85221681004558) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 11745222795) (lf 3473761) (lf 1107967979624726550) (lf 11745222795)) (node (lf 64325255864341) (lf 954858788178526254) (lf 64325255864341) (lf 64325255864341)) (node (lf 103366625961301253300994070) (lf 100067235512366) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 140203773452463) (lf 90170356006948) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 118208171532435) (lf 123156242235488) (lf 9445831935316424818726) (lf 118208171532435)) (node (lf 516123) (lf 8264916049926136627228) (lf 516123) (lf 516123)) (node (lf 1810525) (lf 963882476215304256) (lf 1810525) (lf 1810525)) (node (lf 140204310421719) (lf 1130533261190987832) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 729663413244969092) (lf 3514795) (lf 675614716265152520) (lf 729663413244969092)) (node (lf 10847144907794593103878) (lf 12080930868) (lf 9445840978799563292776) (lf 10847144907794593103878)) (node (lf 12027736542807803314182) (lf 8855355976573503766558) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7852630117) (lf 891797947497889800) (lf 7852630117) (lf 7852630117))) (node (node (lf 13624254603) (lf 3309881) (lf 738668407435853838) (lf 13624254603)) (node (lf 1433647) (lf 1144052852273938499) (lf 1433647) (lf 1433647)) (node (lf 130856783528134) (lf 1144046258022760560) (lf 130856783528134) (lf 130856783528134)) (node (lf 62129722712109) (lf 747682760227078164) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 12013707411) (lf 3285391) (lf 90165322580004) (lf 12013707411)) (node (lf 9002839869819446395028) (lf 112159850332224) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8191327264458147414166) (lf 131953073193006) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 70926084186161) (lf 91269867372582) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 14564139145) (lf 1008895937198424092) (lf 135247849717808) (lf 14564139145)) (node (lf 2056363) (lf 1008892084880932892) (lf 2056363) (lf 2056363)) (node (lf 16980353237) (lf 1135030259721961536) (lf 16980353237) (lf 16980353237)) (node (lf 2089211) (lf 1130537660177088582) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1220741) (lf 3326229) (lf 891787498379329544) (lf 1220741)) (node (lf 101716168335497) (lf 123156241842240) (lf 101716168335497) (lf 101716168335497)) (node (lf 57730333745223) (lf 138549069316126) (lf 57730333745223) (lf 57730333745223)) (node (lf 7047274567) (lf 1153006725885853704) (lf 7047274567) (lf 7047274567))) (node (node (lf 112711552835723) (lf 3293511) (lf 81369229557780) (lf 112711552835723)) (node (lf 131403384938639) (lf 819742003264143390) (lf 131403384938639) (lf 131403384938639)) (node (lf 5839167571) (lf 918828887084367916) (lf 5839167571) (lf 5839167571)) (node (lf 139104396091565) (lf 1130534358286712852) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 99516339626131) (lf 3187075) (lf 8560181053094384680996) (lf 99516339626131)) (node (lf 93696104730988573316399126) (lf 1144026465202847820) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 123709622509769) (lf 117659824472116) (lf 123709622509769) (lf 123709622509769)) (node (lf 140753663525096) (lf 1130537658029604902) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 85837127663780156267462668) (lf 1008893184392585246) (lf 8560181064089500958776) (lf 85837127663780156267462668)) (node (lf 16980091061) (lf 9371954881531346681884) (lf 16980091061) (lf 16980091061)) (node (lf 15101321375) (lf 138551887888456) (lf 15101321375) (lf 15101321375)) (node (lf 9335178535360133824700) (lf 1044953871208480856) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 13355786375) (lf 3178789) (lf 9076842994153359736840) (lf 13355786375)) (node (lf 11611234443) (lf 1080976071694614604) (lf 11611234443) (lf 11611234443)) (node (lf 128107668906121) (lf 98967321313332) (lf 128107668906121) (lf 128107668906121)) (node (lf 16577781927) (lf 85221547048972) (lf 16577781927) (lf 16577781927))) (node (node (lf 1171471) (lf 3408215) (lf 738672805482364950) (lf 1171471)) (node (lf 3691421747) (lf 1376400) (lf 3691421747) (lf 3691421747)) (node (lf 16443416787) (lf 8265105209906579554348) (lf 16443416787) (lf 16443416787)) (node (lf 13503521126143666995246) (lf 1044920335768289302) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 47832446984211) (lf 89620667826204) (lf 8781695104366632828964) (lf 47832446984211)) (node (lf 9076653868811560468630) (lf 7822131141761518780444) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 104576584825608356753915930) (lf 109963377180726) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 139104664576181) (lf 138004547862576) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 4362330141) (lf 810742495423397932) (lf 9076770970644182138950) (lf 4362330141)) (node (lf 12819292335) (lf 774706001621647390) (lf 12819292335) (lf 12819292335)) (node (lf 1153045214564942040) (lf 123159664394326) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 2105473) (lf 1130538761970434152) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 155659) (lf 141304157569248) (lf 1153059509825962102) (lf 155659)) (node (lf 125905692598437) (lf 1008901984982138926) (lf 1153056753127964752) (lf 125905692598437)) (node (lf 15369576581) (lf 963857187447767070) (lf 15369576581) (lf 15369576581)) (node (lf 1876131) (lf 1130481580922486792) (lf 1876131) (lf 1876131))) (node (node (lf 92918464454789) (lf 3260721) (lf 972854491232206860) (lf 92918464454789)) (node (lf 130303739125925) (lf 1135030259721961539) (lf 130303739125925) (lf 130303739125925)) (node (lf 13758980237) (lf 1008918477992099916) (lf 13758980237) (lf 13758980237)) (node (lf 8855486620552901755048) (lf 85221681266702) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 11745353871) (lf 3162467) (lf 9445795897723312766998) (lf 11745353871)) (node (lf 101716973740197) (lf 98965710700596) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311441748119) (lf 1008901980485582894) (lf 119311441748119) (lf 119311441748119)) (node (lf 1974385) (lf 1044925283906158628) (lf 1974385) (lf 1974385))) (node (node (lf 118209782210711) (lf 1179715) (lf 1062950674377408560) (lf 118209782210711)) (node (lf 1548467) (lf 8264925057125391384604) (lf 1548467) (lf 1548467)) (node (lf 6510321693) (lf 1008922871206674496) (lf 6510321693) (lf 6510321693)) (node (lf 140204310323383) (lf 1130538758749208632) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 2483101701) (lf 3227913) (lf 8707601867903835865096) (lf 2483101701)) (node (lf 127005338443943) (lf 954863182198366262) (lf 9445831973799331790956) (lf 127005338443943)) (node (lf 15503794375) (lf 8855392005370522796062) (lf 15503794375) (lf 15503794375)) (node (lf 16443580645) (lf 972862740790706184) (lf 16443580645) (lf 16443580645))) (node (node (lf 24740957888523) (lf 3473723) (lf 7969732108252646506510) (lf 24740957888523)) (node (lf 61026184060967) (lf 783712106733486108) (lf 61026184060967) (lf 61026184060967)) (node (lf 130856783495310) (lf 8264925065921484406828) (lf 130856783495310) (lf 130856783495310)) (node (lf 68726792233005) (lf 1130504671472320532) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 14161436819) (lf 3457393) (lf 1071946878650023972) (lf 14161436819)) (node (lf 31339772796967) (lf 131951059927104) (lf 31339772796967) (lf 31339772796967)) (node (lf 9076798001593970114710) (lf 7896026217641687826484) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 62129454063665) (lf 1130512369261789222) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 972878684649324680) (lf 10469531676) (lf 1062977062656868400) (lf 972878684649324680)) (node (lf 4362575925) (lf 109961632350236) (lf 4362575925) (lf 4362575925)) (node (lf 16980353181) (lf 1144046255204073536) (lf 16980353181) (lf 16980353181)) (node (lf 114852675792889672658419772) (lf 1153059506604736582) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 1543577607) (lf 3326231) (lf 9002902895471056437256) (lf 1543577607)) (node (lf 128105521160357) (lf 1335360) (lf 128105521160357) (lf 128105521160357)) (node (lf 48933703852041) (lf 810742502201393196) (lf 48933703852041) (lf 48933703852041)) (node (lf 7449927719) (lf 1130484879725854732) (lf 7449927719) (lf 7449927719))) (node (node (lf 95118293082253) (lf 3440973) (lf 891794095449096212) (lf 95118293082253)) (node (lf 1071961176664260750) (lf 1008893187614048286) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16309215443) (lf 1080958476085624876) (lf 16309215443) (lf 16309215443)) (node (lf 139104127393965) (lf 738675561106538518) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 12147990677) (lf 3416479) (lf 972867685371740196) (lf 12147990677)) (node (lf 135802102669463) (lf 14362476630) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101272277) (lf 9371954894725486215220) (lf 15101272277) (lf 15101272277)) (node (lf 16443662547) (lf 1153059504457252902) (lf 16443662547) (lf 16443662547))) (node (node (lf 990878240020267148) (lf 10603749406) (lf 1098979471933440056) (lf 990878240020267148)) (node (lf 1135011022027194524) (lf 139648446742556) (lf 1135011022027194524) (lf 1135011022027194524)) (node (lf 2089183) (lf 8855446073854818779212) (lf 2089183) (lf 2089183)) (node (lf 115457138711704186634616894) (lf 1071975468972752984) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 11208417415) (lf 3309861) (lf 9445795890026731372552) (lf 11208417415)) (node (lf 15771984011) (lf 1135019264605519939) (lf 15771984011) (lf 15771984011)) (node (lf 15772262603) (lf 12080971828) (lf 15772262603) (lf 15772262603)) (node (lf 62129454227529) (lf 1044920335097200652) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1215997190170861574) (lf 3178841) (lf 7969732112650693017622) (lf 1215997190170861574)) (node (lf 12282388627) (lf 94567664189484) (lf 12282388627) (lf 12282388627)) (node (lf 14564368533) (lf 9298167914032467279916) (lf 14564368533) (lf 14564368533)) (node (lf 16175194347) (lf 1130534358420930582) (lf 16175194347) (lf 16175194347))) (node (node (lf 10256777031044682629126) (lf 94568939913260) (lf 9076861023945032040484) (lf 10256777031044682629126)) (node (lf 171528109367350) (lf 774711505353801756) (lf 171528109367350) (lf 171528109367350)) (node (lf 2056413) (lf 8855401025763917086774) (lf 2056413) (lf 2056413)) (node (lf 139104664330421) (lf 138005084799024) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 158333969612828) (lf 900814494413422636) (lf 9076861042636729712710) (lf 158333969612828)) (node (lf 17114325167) (lf 94568603549726) (lf 17114325167) (lf 17114325167)) (node (lf 140752589668568) (lf 139652339056726) (lf 140752589668568) (lf 140752589668568)) (node (lf 70927023743073) (lf 1130534364192292972) (lf 70927023743073) (lf 70927023743073))))) (node (node (node (node (lf 1204357) (lf 3219847) (lf 8707493781512778776584) (lf 1204357)) (node (lf 125906229502117) (lf 11677491246) (lf 9076861052532334362712) (lf 125906229502117)) (node (lf 116561924391044) (lf 1144001175226941470) (lf 116561924391044) (lf 116561924391044)) (node (lf 1990891) (lf 738675560167014408) (lf 1990891) (lf 1990891))) (node (node (lf 13490069641) (lf 3424565) (lf 8560262104693537964044) (lf 13490069641)) (node (lf 130303739076749) (lf 1135039058432458864) (lf 130303739076749) (lf 130303739076749)) (node (lf 1062970472097464460) (lf 1008923975550238806) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 7449976939) (lf 1062934733740933134) (lf 7449976939) (lf 7449976939))) (node (node (lf 79724123619464) (lf 3228009) (lf 6789149506826970382372) (lf 79724123619464)) (node (lf 101716973625493) (lf 100065222328374) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311441649815) (lf 8855392014166615818286) (lf 119311441649815) (lf 119311441649815)) (node (lf 70926084202601) (lf 1071946881670430756) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 12416376981) (lf 139647641436227) (lf 108857020432432) (lf 12416376981)) (node (lf 1564851) (lf 7379508363183486566428) (lf 1564851) (lf 1564851)) (node (lf 8389369933) (lf 1144030862041055296) (lf 8389369933) (lf 8389369933)) (node (lf 1144050111280365750) (lf 972886381565771846) (lf 1144050111280365750) (lf 1144050111280365750)))) (node (node (node (lf 9463472261) (lf 3195149) (lf 828737101985349640) (lf 9463472261)) (node (lf 127005875364007) (lf 12214362166) (lf 127005875364007) (lf 127005875364007)) (node (lf 15503909063) (lf 9298122870339612098590) (lf 15503909063) (lf 15503909063)) (node (lf 1941733) (lf 1062934733338279944) (lf 1941733) (lf 1941733))) (node (node (lf 9887797112474035109892) (lf 3375425) (lf 9076536752677232869390) (lf 9887797112474035109892)) (node (lf 61026049777679) (lf 954848892573876252) (lf 61026049777679) (lf 61026049777679)) (node (lf 62128917192781) (lf 8264952087519248678956) (lf 62128917192781) (lf 62128917192781)) (node (lf 139104396091627) (lf 85222083919892) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 46731190509587) (lf 3342709) (lf 7305739405685070168100) (lf 46731190509587)) (node (lf 65424767508519) (lf 963880281084444744) (lf 65424767508519) (lf 65424767508519)) (node (lf 53332287348809) (lf 963869282075672628) (lf 53332287348809) (lf 53332287348809)) (node (lf 132507192107241) (lf 1130522264866586662) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 237595) (lf 810734798842003486) (lf 1099008059235991600) (lf 237595)) (node (lf 4094074925) (lf 7896161312436369653788) (lf 4094074925) (lf 4094074925)) (node (lf 8523620447) (lf 112163608428616) (lf 8523620447) (lf 8523620447)) (node (lf 141304224719085) (lf 138004279394384) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 2617368583) (lf 3473693) (lf 1062924286098538504) (lf 2617368583)) (node (lf 1044936279962468516) (lf 139648916504640) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 15638012103) (lf 1080958479844114476) (lf 15638012103) (lf 15638012103)) (node (lf 16040927463) (lf 747682759690207244) (lf 16040927463) (lf 16040927463))) (node (node (lf 112710479093893) (lf 3244369) (lf 1098959680724140052) (lf 112710479093893)) (node (lf 62125695688749) (lf 94569275457580) (lf 62125695688749) (lf 62125695688749)) (node (lf 64327403610133) (lf 8855337969871575646252) (lf 64327403610133) (lf 64327403610133)) (node (lf 9298240007368015970476) (lf 85222217875478) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 14295670933) (lf 3539325) (lf 1098968476817162276) (lf 14295670933)) (node (lf 105015642742935) (lf 1135039057157390448) (lf 105015642742935) (lf 105015642742935)) (node (lf 778333) (lf 918834384642506806) (lf 778333) (lf 778333)) (node (lf 16309182643) (lf 138001997414448) (lf 16309182643) (lf 16309182643))) (node (node (lf 1302559) (lf 94569275613228) (lf 9445831945212029468728) (lf 1302559)) (node (lf 4362592287) (lf 819747501761806366) (lf 4362592287) (lf 4362592287)) (node (lf 6510338137) (lf 138552156323916) (lf 6510338137) (lf 6510338137)) (node (lf 141304358953151) (lf 1153059507812696152) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 145136138895364) (lf 3260711) (lf 738667307924226060) (lf 145136138895364)) (node (lf 24741897609229) (lf 14228414548) (lf 24741897609229) (lf 24741897609229)) (node (lf 15772246155) (lf 963870387090407478) (lf 15772246155) (lf 15772246155)) (node (lf 1621353597059760200) (lf 1071941932861472780) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 87420906365063) (lf 3359067) (lf 9076536757075279380502) (lf 87420906365063)) (node (lf 1482805) (lf 1080958478233501740) (lf 1482805) (lf 1482805)) (node (lf 16443416725) (lf 139649520484396) (lf 16443416725) (lf 16443416725)) (node (lf 132507192058031) (lf 747687708499165220) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 12282159251) (lf 98965710725172) (lf 972868784883105830) (lf 12282159251)) (node (lf 12416622761) (lf 963862689703706652) (lf 12416622761) (lf 12416622761)) (node (lf 2056415) (lf 8855446061760190873654) (lf 2056415) (lf 2056415)) (node (lf 1103514964915290292) (lf 140754333728816) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1351843) (lf 954857684640227372) (lf 1062968266563715152) (lf 1351843)) (node (lf 4362575929) (lf 95668115193886) (lf 4362575929) (lf 4362575929)) (node (lf 942181) (lf 138553498501216) (lf 942181) (lf 942181)) (node (lf 70926889525313) (lf 1108015261108060268) (lf 70926889525313) (lf 70926889525313))))) (node (node (node (node (lf 1335431) (lf 3318163) (lf 8559955857719852957704) (lf 1335431)) (node (lf 8412526040113556504708) (lf 918833285130903604) (lf 8781713156148537688168) (lf 8412526040113556504708)) (node (lf 1630279) (lf 109961766567966) (lf 1630279) (lf 1630279)) (node (lf 1876069) (lf 85221278351368) (lf 1876069) (lf 1876069))) (node (node (lf 1138699) (lf 3522871) (lf 9445831921022773657612) (lf 1138699)) (node (lf 1062944631225090188) (lf 16912449603) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16040845511) (lf 15033761888) (lf 16040845511) (lf 16040845511)) (node (lf 16040943787) (lf 1153059502846640142) (lf 16040943787) (lf 16040943787))) (node (node (lf 9731932296) (lf 3195245) (lf 8560036937906308562980) (lf 9731932296)) (node (lf 134702322458773) (lf 12214992950) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804653068487) (lf 8855446057362144362542) (lf 135804653068487) (lf 135804653068487)) (node (lf 62129856716849) (lf 1107975678689460260) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14564139159) (lf 89620667170844) (lf 127550328799280) (lf 14564139159)) (node (lf 1466539) (lf 100066027552796) (lf 1466539) (lf 1466539)) (node (lf 15101305037) (lf 1135024762163740736) (lf 15101305037) (lf 15101305037)) (node (lf 9372058511608756486326) (lf 1062958374113345606) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 10000375941) (lf 3244303) (lf 1152996279987863560) (lf 10000375941)) (node (lf 8486322021408760414342) (lf 112161125400640) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1646665) (lf 9298167906335885885470) (lf 1646665) (lf 1646665)) (node (lf 1876133) (lf 1098963530357309448) (lf 1876133) (lf 1876133))) (node (node (lf 95117487743115) (lf 3162439) (lf 7305649324896429572116) (lf 95117487743115)) (node (lf 96218744414351) (lf 1144000076923781148) (lf 96218744414351) (lf 96218744414351)) (node (lf 1513271052884082760) (lf 9371756731943835041836) (lf 1513271052884082760) (lf 1513271052884082760)) (node (lf 139104396091621) (lf 1130531059751780372) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10182981059645083369476) (lf 3277175) (lf 8781478931584518651940) (lf 10182981059645083369476)) (node (lf 93696104730989123407855654) (lf 1144024266179592264) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1549291054346960968) (lf 109963242962996) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 1153054011731837160) (lf 1130533259983028262) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1269907) (lf 918821190502998046) (lf 1108019656671526960) (lf 1269907)) (node (lf 8389107757) (lf 117658213859356) (lf 8389107757) (lf 8389107757)) (node (lf 8523603999) (lf 8855446071655795523656) (lf 8523603999) (lf 8523603999)) (node (lf 9445872513900345131228) (lf 138004682096720) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 4765048839) (lf 3408159) (lf 8560262102494514708488) (lf 4765048839)) (node (lf 1044936279962452104) (lf 13422362691) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 128106595147913) (lf 963865989043896366) (lf 128106595147913) (lf 128106595147913)) (node (lf 16577847527) (lf 828747552983023628) (lf 16577847527) (lf 16577847527))) (node (node (lf 7527046280383705464964) (lf 3424597) (lf 9003074038853966594068) (lf 7527046280383705464964)) (node (lf 1369155862660497452) (lf 11275468864) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 12544308436063486623764) (lf 7822338316140471222316) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 69826572574767) (lf 1130512368188047382) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 7822230220957683957892) (lf 3441023) (lf 8707836070477622345764) (lf 7822230220957683957892)) (node (lf 9076653869361651925158) (lf 756691609286066204) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778323) (lf 12214337590) (lf 778323) (lf 778323)) (node (lf 68727329169461) (lf 138003205521456) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 999886538786652302) (lf 131952670957680) (lf 1098987168514834502) (lf 999886538786652302)) (node (lf 8523341879) (lf 1008898686111711262) (lf 8523341879) (lf 8523341879)) (node (lf 8657838161) (lf 9371954912317672259668) (lf 8657838161) (lf 8657838161)) (node (lf 9445881521099734106302) (lf 1130534363923857512) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 145140366778374) (lf 3391789) (lf 8560027917512914272268) (lf 145140366778374)) (node (lf 33538124849165) (lf 14362632278) (lf 33538124849165) (lf 33538124849165)) (node (lf 59928820162573) (lf 116559507521600) (lf 59928820162573) (lf 59928820162573)) (node (lf 132506789404841) (lf 1130538755796418572) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 10671497359) (lf 3490139) (lf 891795194960723990) (lf 10671497359)) (node (lf 29140480991253) (lf 810743600102408238) (lf 29140480991253) (lf 29140480991253)) (node (lf 48934106488855) (lf 7379517380278345973806) (lf 48934106488855) (lf 48934106488855)) (node (lf 17114718443) (lf 828752501791981604) (lf 17114718443) (lf 17114718443))) (node (node (lf 14429708439) (lf 116557896908835) (lf 1044926379995037734) (lf 14429708439)) (node (lf 499739) (lf 774704902110019612) (lf 499739) (lf 499739)) (node (lf 1728667) (lf 131953610063926) (lf 1728667) (lf 1728667)) (node (lf 65428660084791) (lf 1130522266074546232) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 1351717) (lf 1080958479508570156) (lf 1071984262045827152) (lf 1351717)) (node (lf 8657575985) (lf 98966650126366) (lf 8657575985) (lf 8657575985)) (node (lf 942183) (lf 139654083887216) (lf 942183) (lf 942183)) (node (lf 141304359002337) (lf 1153051255569866860) (lf 141304359002337) (lf 141304359002337)))))) (node (node (node (node (node (lf 548869) (lf 141304291885280) (lf 1153059509289091182) (lf 548869)) (node (lf 88255274414894044026257412) (lf 819750800632234030) (lf 1108015258624950352) (lf 88255274414894044026257412)) (node (lf 14295867593) (lf 9297978755151535980574) (lf 14295867593) (lf 14295867593)) (node (lf 1892581) (lf 698134917183275016) (lf 1892581) (lf 1892581))) (node (node (lf 11342520455) (lf 3178801) (lf 7969885229540465754124) (lf 11342520455)) (node (lf 90673421238059478307651596) (lf 15033720928) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12249124504285601153036) (lf 1008916278968844360) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 132506789159081) (lf 137998239137806) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 96217938911367) (lf 3490145) (lf 8560262110191096102934) (lf 96217938911367)) (node (lf 64324987297813) (lf 1080959577745129518) (lf 64324987297813) (lf 64324987297813)) (node (lf 103367511432038939215151126) (lf 900815587818078254) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16040911023) (lf 137999715794980) (lf 16040911023) (lf 16040911023))) (node (node (lf 118209782145171) (lf 131951059927075) (lf 891813885987192880) (lf 118209782145171)) (node (lf 417835) (lf 94568469331996) (lf 417835) (lf 417835)) (node (lf 6510321749) (lf 1008918473160097856) (lf 6510321749) (lf 6510321749)) (node (lf 140204310421687) (lf 1130534360702631992) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 1089541) (lf 3547567) (lf 8559964864919107715080) (lf 1089541)) (node (lf 10847144912192639614982) (lf 12080144436) (lf 9076870070726705397868) (lf 10847144912192639614982)) (node (lf 98531217821732469624815622) (lf 112160789856286) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315693605) (lf 1130512367248523272) (lf 7315693605) (lf 7315693605))) (node (node (lf 11476787339) (lf 3359035) (lf 6789140487533087719438) (lf 11476787339)) (node (lf 26941189349415) (lf 711654512695427100) (lf 26941189349415) (lf 26941189349415)) (node (lf 122059348295822) (lf 16912810108) (lf 122059348295822) (lf 122059348295822)) (node (lf 68727060930637) (lf 1130494775867523092) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 14161191059) (lf 3342703) (lf 972867685371478052) (lf 14161191059)) (node (lf 9002857884217955877012) (lf 116557896908864) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076798002144061571222) (lf 138550143057966) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 62129722499121) (lf 137999849750566) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 101165137297544) (lf 1080953531236483100) (lf 140746078945328) (lf 101165137297544)) (node (lf 2056347) (lf 10469507100) (lf 2056347) (lf 2056347)) (node (lf 14832803997) (lf 1144037459110920256) (lf 14832803997) (lf 14832803997)) (node (lf 2056435) (lf 1107994370387132486) (lf 2056435) (lf 2056435)))) (node (node (node (lf 1351813) (lf 3162391) (lf 7969885227341442498568) (lf 1351813)) (node (lf 128105521160359) (lf 123151745310784) (lf 128105521160359) (lf 128105521160359)) (node (lf 48933166964745) (lf 139648580960286) (lf 48933166964745) (lf 48933166964745)) (node (lf 7047274535) (lf 1153059502443986952) (lf 7047274535) (lf 7047274535))) (node (node (lf 86321394720901) (lf 3342663) (lf 972858889278455828) (lf 86321394720901)) (node (lf 855780147877691534) (lf 86871082795038) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14430150867) (lf 954857684640202796) (lf 14430150867) (lf 14430150867)) (node (lf 132507057627309) (lf 1130537656821645332) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 117108525670547) (lf 3219847) (lf 8707755005684329529380) (lf 117108525670547)) (node (lf 105015777091751) (lf 1080980468466057300) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101272279) (lf 8855446060660679245876) (lf 15101272279) (lf 15101272279)) (node (lf 1990771) (lf 1107976778201088038) (lf 1990771) (lf 1990771))) (node (node (lf 103914386137229) (lf 1080953531370700830) (lf 9076689898154307928120) (lf 103914386137229)) (node (lf 12684992669) (lf 131951865233436) (lf 12684992669) (lf 12684992669)) (node (lf 1827031) (lf 139651399532616) (lf 1827031) (lf 1827031)) (node (lf 2089087) (lf 1130531064315183192) (lf 2089087) (lf 2089087)))) (node (node (node (lf 10134610055) (lf 3195173) (lf 8781713103371979554824) (lf 10134610055)) (node (lf 15772000427) (lf 13691543628) (lf 15772000427) (lf 15772000427)) (node (lf 1044953874296258696) (lf 900818892795478068) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 15503777959) (lf 137998105182220) (lf 15503777959) (lf 15503777959))) (node (node (lf 25840603750411) (lf 3424599) (lf 6789140491931134230550) (lf 25840603750411)) (node (lf 12282405043) (lf 139649252196478) (lf 12282405043) (lf 12282405043)) (node (lf 14295916693) (lf 117659287601196) (lf 14295916693) (lf 14295916693)) (node (lf 13503584177088541573166) (lf 1130531059885998102) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 30238650327047) (lf 89620802043934) (lf 9003056033251550101540) (lf 30238650327047)) (node (lf 1515577) (lf 8855148809891132719132) (lf 1515577) (lf 1515577)) (node (lf 1827037) (lf 112162400469046) (lf 1827037) (lf 1827037)) (node (lf 134706483601589) (lf 130852286480432) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 6509813789) (lf 819749701120606252) (lf 8707908146763358076998) (lf 6509813789)) (node (lf 12819292319) (lf 7822194193255813709854) (lf 12819292319) (lf 12819292319)) (node (lf 123709958095064) (lf 9298167937122211463254) (lf 123709958095064) (lf 123709958095064)) (node (lf 70927023841393) (lf 1153049058358591592) (lf 70927023841393) (lf 70927023841393))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162371) (lf 7305541231908302716936) (lf 77978150488493595035746308)) (node (lf 99517145063557) (lf 1008901980485607470) (lf 8707908156658962727000) (lf 99517145063557)) (node (lf 15369674957) (lf 1008893184392560670) (lf 15369674957) (lf 15369674957)) (node (lf 1925351) (lf 698139315229851656) (lf 1925351) (lf 1925351))) (node (node (lf 11342520453) (lf 3309873) (lf 1044912086343876620) (lf 11342520453)) (node (lf 130303739125901) (lf 1144037459110920259) (lf 130303739125901) (lf 130303739125901)) (node (lf 15906611405) (lf 1008922876038611028) (lf 15906611405) (lf 15906611405)) (node (lf 1049465172316979368) (lf 137998239399950) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 6420178585566483398790) (lf 3195235) (lf 9076897045045469675542) (lf 6420178585566483398790)) (node (lf 134702322573461) (lf 900818891184865332) (lf 134702322573461) (lf 134702322573461)) (node (lf 122610110881991) (lf 11677466670) (lf 122610110881991) (lf 122610110881991)) (node (lf 62129856946281) (lf 1130531060825522212) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 118209782145159) (lf 138548129792067) (lf 1071957873766367280) (lf 118209782145159)) (node (lf 1548459) (lf 8855220867485170778140) (lf 1548459) (lf 1548459)) (node (lf 6241820749) (lf 1080980466318344256) (lf 6241820749) (lf 6241820749)) (node (lf 140204310192311) (lf 1153059505665212472) (lf 140204310192311) (lf 140204310192311)))) (node (node (node (lf 1409392645) (lf 3260681) (lf 7305658325498614562824) (lf 1409392645)) (node (lf 100616656707719) (lf 1008906378532118582) (lf 9445840980998586548332) (lf 100616656707719)) (node (lf 13490512007) (lf 116558836432926) (lf 13490512007) (lf 13490512007)) (node (lf 1908965) (lf 1130522262853320712) (lf 1908965) (lf 1908965))) (node (node (lf 42333143932939) (lf 3506491) (lf 8560027918612425900046) (lf 42333143932939)) (node (lf 61026184060943) (lf 819740903752515612) (lf 61026184060943) (lf 61026184060943)) (node (lf 1071978770662473870) (lf 8855220876281263800364) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 110016824881924623630630988) (lf 891797948303196180) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 7748434236364146507923) (lf 3482023) (lf 1098968476816900132) (lf 7748434236364146507923)) (node (lf 31339772796951) (lf 1179712) (lf 31339772796951) (lf 31339772796951)) (node (lf 1777753) (lf 8264961099116549947444) (lf 1777753) (lf 1777753)) (node (lf 70926083956785) (lf 91269867634726) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 118759605059720) (lf 1144000075715338268) (lf 1071984262045827120) (lf 118759605059720)) (node (lf 4362575917) (lf 7822338307344378200092) (lf 4362575917) (lf 4362575917)) (node (lf 9298167940976408625308) (lf 16912449600) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 114852675792889672658288700) (lf 118757658394704) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 2617319431) (lf 3375389) (lf 9076689871766028861448) (lf 2617319431)) (node (lf 128104447385737) (lf 548928) (lf 128104447385737) (lf 128104447385737)) (node (lf 57729796874249) (lf 900814494748966956) (lf 57729796874249) (lf 57729796874249)) (node (lf 7986798663) (lf 698140415009931276) (lf 7986798663) (lf 7986798663))) (node (node (lf 112710479126669) (lf 3457357) (lf 8560181044298291658772) (lf 112710479126669)) (node (lf 1071961176664227982) (lf 1080950781652107294) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14430134419) (lf 11543248940) (lf 14430134419) (lf 14430134419)) (node (lf 9298240007368016167116) (lf 1130493676490096662) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 14295474325) (lf 3441021) (lf 1044925280483409956) (lf 14295474325)) (node (lf 100617327796375) (lf 1080987065535823968) (lf 100617327796375) (lf 100617327796375)) (node (lf 14564368585) (lf 131953475846196) (lf 14564368585) (lf 14564368585)) (node (lf 16443662515) (lf 101165472088112) (lf 16443662515) (lf 16443662515))) (node (node (lf 990895282651873428) (lf 1134996726899245086) (lf 1153022668267192376) (lf 990895282651873428)) (node (lf 1564735) (lf 9372080982320913285148) (lf 1564735) (lf 1564735)) (node (lf 1826975) (lf 123158993305676) (lf 1826975) (lf 1826975)) (node (lf 115457138711704186097745982) (lf 1130534362850115672) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 13355901063) (lf 3162407) (lf 9445831918823750402056) (lf 13355901063)) (node (lf 8633859947400709554314) (lf 1144026463994478659) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 13758980235) (lf 1144013272673927220) (lf 13758980235) (lf 13758980235)) (node (lf 13282160193960349040712) (lf 1130531059214909452) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 87420906365067) (lf 3211609) (lf 8560027923010472411158) (lf 87420906365067)) (node (lf 16308953267) (lf 900814493138354220) (lf 16308953267) (lf 16308953267)) (node (lf 134704738771093) (lf 9371954890327439704108) (lf 134704738771093) (lf 134704738771093)) (node (lf 132507192090799) (lf 1130537656955863062) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10256777044238822162438) (lf 94567664214060) (lf 9445795905419894161444) (lf 10256777044238822162438)) (node (lf 171528109367348) (lf 783718704608559132) (lf 171528109367348) (lf 171528109367348)) (node (lf 1810587) (lf 117659958689846) (lf 1810587) (lf 1810587)) (node (lf 1135041812513980628) (lf 135250333057072) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 158336117096476) (lf 900814488306475052) (lf 9076897071433748742214) (lf 158336117096476)) (node (lf 17114325151) (lf 6715398556030482104350) (lf 17114325151) (lf 17114325151)) (node (lf 140752589652184) (lf 131956428636256) (lf 140752589652184) (lf 140752589652184)) (node (lf 70927023743041) (lf 1099008061853302892) (lf 70927023743041) (lf 70927023743041))))) (node (node (node (node (lf 1335429) (lf 3227907) (lf 8707502788712033533960) (lf 1335429)) (node (lf 8412526040113757855906) (lf 1144009973803499566) (lf 9445795934007196483672) (lf 8412526040113757855906)) (node (lf 125358017413252) (lf 7527172388865490616350) (lf 125358017413252) (lf 125358017413252)) (node (lf 1925283) (lf 1130493675550572552) (lf 1925283) (lf 1925283))) (node (node (lf 110512261177481) (lf 3473717) (lf 8707836057283482812428) (lf 110512261177481)) (node (lf 130304812884109) (lf 1135039055815114819) (lf 130304812884109) (lf 130304812884109)) (node (lf 16040681671) (lf 1080981569588297814) (lf 16040681671) (lf 16040681671)) (node (lf 16040960235) (lf 1071941932995690510) (lf 16040960235) (lf 16040960235))) (node (node (lf 79724123619464) (lf 3260777) (lf 7305658340891777351716) (lf 79724123619464)) (node (lf 134702591025317) (lf 900819990696493110) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804250415255) (lf 116559910174766) (lf 135804250415255) (lf 135804250415255)) (node (lf 62129856913489) (lf 1130534359360454692) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14563860629) (lf 92369916755996) (lf 1044943972181000240) (lf 14563860629)) (node (lf 1564843) (lf 7822230220953321111580) (lf 1564843) (lf 1564843)) (node (lf 6241755165) (lf 1008923970718318656) (lf 6241755165) (lf 6241755165)) (node (lf 1144050111280234678) (lf 1130522267014070342) (lf 1144050111280234678) (lf 1144050111280234678)))) (node (node (node (lf 10000343173) (lf 3244301) (lf 74772159791112) (lf 10000343173)) (node (lf 6715398561535624495238) (lf 1135007172595253302) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 14430036103) (lf 9371909846634584522782) (lf 14430036103) (lf 14430036103)) (node (lf 15906676901) (lf 1130533257969762312) (lf 15906676901) (lf 15906676901))) (node (node (lf 9887797121270128132100) (lf 3408193) (lf 9076861011850404134926) (lf 9887797121270128132100)) (node (lf 91276186993368266130636814) (lf 1008892088102420508) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 62128917192777) (lf 8855247897879028072492) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507057873101) (lf 137998642053140) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 46732801187861) (lf 3162487) (lf 828752496758816804) (lf 46732801187861)) (node (lf 65424767508503) (lf 1008916277358231624) (lf 65424767508503) (lf 65424767508503)) (node (lf 53332287332425) (lf 1008905279020466228) (lf 53332287332425) (lf 53332287332425)) (node (lf 141303419363565) (lf 1044926383417786406) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 253979) (lf 89620801388574) (lf 1108015258624950320) (lf 253979)) (node (lf 4094074909) (lf 116558702215196) (lf 4094074909) (lf 4094074909)) (node (lf 6510338079) (lf 116561655005256) (lf 6510338079) (lf 6510338079)) (node (lf 141304224719069) (lf 129752774836304) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 4764852231) (lf 3490077) (lf 1098953083654373384) (lf 4764852231)) (node (lf 1044928033423917192) (lf 954873077803057219) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 13490512009) (lf 11544100908) (lf 13490512009) (lf 13490512009)) (node (lf 16577798375) (lf 1130494775330652172) (lf 16577798375) (lf 16577798375))) (node (node (lf 112711552966797) (lf 3293521) (lf 1107966880113098772) (lf 112711552966797)) (node (lf 62126769446959) (lf 95668787085358) (lf 62126769446959) (lf 62126769446959)) (node (lf 12544308438262711230546) (lf 109962706092076) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 9298226494919463764140) (lf 137998776008726) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 99516339626117) (lf 3359103) (lf 1107975676206120996) (lf 99516339626117)) (node (lf 135802505322663) (lf 16912613500) (lf 135802505322663) (lf 135802505322663)) (node (lf 761939) (lf 954863182198341686) (lf 761939) (lf 761939)) (node (lf 9224480056519836713138) (lf 10402529328) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 2080563215) (lf 95668787241006) (lf 972886377069412422) (lf 2080563215)) (node (lf 8523358271) (lf 92369580458014) (lf 8523358271) (lf 8523358271)) (node (lf 70925010280529) (lf 139651667968076) (lf 70925010280529) (lf 70925010280529)) (node (lf 141304358887615) (lf 1062977065811017832) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1188989884648439812) (lf 3309863) (lf 7305649320498383061004) (lf 1188989884648439812)) (node (lf 26941055082509) (lf 14227767363) (lf 26941055082509) (lf 26941055082509)) (node (lf 1679437) (lf 1008906383364194358) (lf 1679437) (lf 1679437)) (node (lf 1621357445551800392) (lf 1130534357749841932) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 96216999387271) (lf 3391835) (lf 7305658333195195957270) (lf 96216999387271)) (node (lf 31339638579237) (lf 11543904300) (lf 31339638579237) (lf 31339638579237)) (node (lf 9003002018649834406036) (lf 8264952088618760306734) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 17114734831) (lf 1130494776941264932) (lf 17114734831) (lf 17114734831))) (node (node (lf 14429642899) (lf 10939924544) (lf 1098969576328527910) (lf 14429642899)) (node (lf 101717040857256) (lf 1008898685977493532) (lf 101717040857256) (lf 101717040857256)) (node (lf 1826971) (lf 123157516910646) (lf 1826971) (lf 1826971)) (node (lf 9298262528114529304756) (lf 1130512370469748792) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1368227) (lf 963864884029186092) (lf 1098997064119550032) (lf 1368227)) (node (lf 4362543153) (lf 810734798640676894) (lf 4362543153) (lf 4362543153)) (node (lf 827459) (lf 139653010145376) (lf 827459) (lf 827459)) (node (lf 70926889394241) (lf 1108015258960576620) (lf 70926889394241) (lf 70926889394241))))) (node (node (node (node (lf 1204363) (lf 3326211) (lf 8707529810309797806088) (lf 1204363)) (node (lf 1368103) (lf 963869282075697204) (lf 9076861061328427384936) (lf 1368103)) (node (lf 56630687899719) (lf 7822338308443889827870) (lf 56630687899719) (lf 56630687899719)) (node (lf 7315726437) (lf 137997836484616) (lf 7315726437) (lf 7315726437))) (node (node (lf 1006739467) (lf 3178809) (lf 6051198666989325418510) (lf 1006739467)) (node (lf 1062952877763674252) (lf 17046986878) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 14966907023) (lf 1135030262674980960) (lf 14966907023) (lf 14966907023)) (node (lf 9224444023324234301610) (lf 1130485979774369812) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1204243) (lf 3244397) (lf 9076545771971115532324) (lf 1204243)) (node (lf 6936804533563976614036) (lf 1135007171320184886) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 122609976533143) (lf 123156980039726) (lf 122609976533143) (lf 122609976533143)) (node (lf 70926084186217) (lf 1130538757407031332) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 12416360585) (lf 900805692213452828) (lf 129749620490288) (lf 12416360585)) (node (lf 1466523) (lf 918820090991345692) (lf 1466523) (lf 1466523)) (node (lf 16980386013) (lf 1144031961552699456) (lf 16980386013) (lf 16980386013)) (node (lf 1024123) (lf 1130533262130511942) (lf 1024123) (lf 1024123)))) (node (node (node (lf 11074117765) (lf 3293455) (lf 7305739390291907379208) (lf 11074117765)) (node (lf 8486322024707295297670) (lf 112155286855744) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933703852103) (lf 9371954882630858309662) (lf 48933703852103) (lf 48933703852103)) (node (lf 1892455) (lf 1130537656016338952) (lf 1892455) (lf 1892455))) (node (node (lf 112709673787531) (lf 3211591) (lf 738671708118220820) (lf 112709673787531)) (node (lf 131403384971431) (lf 92369581113374) (lf 131403384971431) (lf 131403384971431)) (node (lf 1513271053890756684) (lf 819749694476828716) (lf 1513271053890756684) (lf 1513271053890756684)) (node (lf 132507057823949) (lf 1062934734143586324) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 10537312403) (lf 3309943) (lf 9076626836764408348708) (lf 10537312403)) (node (lf 93696104730989123407855638) (lf 1080976070419546188) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123709622509781) (lf 9371846808334429126708) (lf 123709622509781) (lf 123709622509781)) (node (lf 132507124990184) (lf 1071947981182058534) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1269899) (lf 954849988058832926) (lf 1153055653616320560) (lf 1269899)) (node (lf 8389107741) (lf 8855446047466539712540) (lf 8389107741) (lf 8389107741)) (node (lf 15101321431) (lf 123158724870216) (lf 15101321431) (lf 15101321431)) (node (lf 9445872513900345131196) (lf 138005084799056) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 9597689991) (lf 3522847) (lf 8707836055084459556872) (lf 9597689991)) (node (lf 1400875) (lf 954875276826345539) (lf 1400875) (lf 1400875)) (node (lf 15638143177) (lf 1008901985317683246) (lf 15638143177) (lf 15638143177)) (node (lf 16040911047) (lf 1130504670935449612) (lf 16040911047) (lf 16040911047))) (node (node (lf 7527046286980976582794) (lf 3473749) (lf 9076861015148939018260) (lf 7527046286980976582794)) (node (lf 1369155863667154990) (lf 109962438246472) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 12544308438262509879316) (lf 7896125292435443646508) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 69826438291503) (lf 85222218137622) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1237015) (lf 3473791) (lf 8781623046772594769956) (lf 1237015)) (node (lf 9076653869361651925142) (lf 6346391615862070296604) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778315) (lf 1135007169977516086) (lf 778315) (lf 778315)) (node (lf 13724936101522781798452) (lf 127553751547952) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 999903581552459926) (lf 1376419) (lf 1107994367903793222) (lf 999903581552459926)) (node (lf 4228243487) (lf 11275583518) (lf 4228243487) (lf 4228243487)) (node (lf 106390194929471084095537232) (lf 138552693194836) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 9445881521099733975230) (lf 1099005862830047336) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 145140366778372) (lf 3457325) (lf 891789696731316236) (lf 145140366778372)) (node (lf 59926403915789) (lf 14362001475) (lf 59926403915789) (lf 59926403915789)) (node (lf 12249124504285802504266) (lf 117659019165760) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 128108608430249) (lf 1153006726154289164) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 11745239183) (lf 3318163) (lf 8560181045397803286550) (lf 11745239183)) (node (lf 64324987412517) (lf 819750799357165614) (lf 64324987412517) (lf 64324987412517)) (node (lf 65426915254295) (lf 7896026214343152943150) (lf 65426915254295) (lf 65426915254295)) (node (lf 140203773485231) (lf 1130504672546062372) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 12282159239) (lf 116557896908867) (lf 1153012772662542374) (lf 12282159239)) (node (lf 1007677) (lf 7379472334386467536924) (lf 1007677) (lf 1007677)) (node (lf 2056395) (lf 138550679928886) (lf 2056395) (lf 2056395)) (node (lf 69826975031351) (lf 1044936279022436408) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10773132750418740527108) (lf 11544059948) (lf 1099005860212703312) (lf 10773132750418740527108)) (node (lf 96718788228421268288241712) (lf 819741997895434270) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 843843) (lf 9372081028500401651824) (lf 843843) (lf 843843)) (node (lf 141304358904033) (lf 1153059509154873452) (lf 141304358904033) (lf 141304358904033)))))))
set_option maxRecDepth 524288 in
private def p39333 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x89a9dfc1f302420ccc11393bd82de4eee43a8329924a2122192c329071a0c929dcc59b0b7e179a946c07125194ede0a785a709ed4ed62e085eaa52b173437b87da99770fb494a477987660eb41d78cba8ee711ac25346d98eba2eda2a5c59b0a96179a36ac7790c161dca304c6d90c121b529d9c59f100217aa9d8c95110ff24bc43f53af8c8a19d29d6c63d04394eae2738582a7531a5c38553a7814203629d2c74b0ee14e8e3a593a18c721dc29cfc10300494e76050937b01b94e6e36d84a4a7330f9c1f5823ea72f0f941ad53958c3200929c9c63509261b620f0c5cf03c14e462ba84a6a4a30aec3d09250a70322cc48d487da70221f29c7c05d271b19d49c5c8111221080e0f8803104fe080a9c4c0a1021d4e1e2e38582a70b028406e53838f4a1e8c403479b8e961dd23cbc7970c221e6a8d0d19f23421c3c8ce5381929a256a939c1bb24e6160a9bfc1f726fb199411f537b8b3a4bc29bcc5670ad612929bbc59b0b3a106a0efc5cf03bd17be2f785670bd94dd62d092f0a6e7258c458c389117622c29b8c33f26df257444dc94311354db632e87d30f294dae31c841b0b4e13d491d53698dee201a94bc3eb252d4d9e3ca879306b214920e8c1b903a14d962e285e6a6c7028406d5361837e06e406d535f89921d5a45fc8bf1263251c498535d83f20994012535ba68e4d66991807ca6af01449935355866a089a9a9c2ab16014d4607c811aa69f01440169326a69b20a4408c811117a4d1a9a5c01d0c354d263299347880210929a2c04509ed4d0e2bb84a6a683100402e842692672494499533f85ce0ea28bdc1f70cc2186a818d17b20920174818517b809e01448bd481d90ee20744628428a67b07cc19d80752677089c99cd25510511436095850d09a14cde2318688a66b1704253533380f2219e433894710554cc648a888b9276222a997c673265b0894995d2551221235e47f88d6a653251444348d3a602234a993c401084a4c9603c9323917a4c864a28828a63f113c2208e26a63b3e2c1808ec6a637017c253531989ae4c5e4a788dd9286237298ac461262700ec20c53118c361e9c3a88582a61f079455f530d88be1a22985c04508314c2632a868aa60f0f4c1ff530587661eb2981c40108414c064a288bc98e70cd463952ff83e2080a3d6c79f0f594bf603284a6a5f7075c55f52f980d24bca97bc79f07721eb297ac6550d114bce03884a6a5df1e9c97752f18b82179a977c74d0b054bb6180862300660812975c36b10de251444f52e98eda1f02071c5d107de1f8206fc0df0026038a92dc3e724b54b9e3d285c90f1e1f7a972c7690ec6186a971c3bd0d5a1ec2970c1bb03bd122634b92dc8907120c2ac8488a5bf161c29b85dea48f165435392469b434b7c6d38da10fce369296fd2df1be61fac6f852df8fde1fd46fc47c38b521f0a96ec7a30f821f0c3a586330c354b6e0fa80390c760c5c125821aa5b3011420a4815801e205440952d787da1f8a96ac62f08254b4e31882430d194b460fb8349048e08f2967c7190c8219da966c62304054b2e0c1843aa5930d7c29382e7098e0572963c513087504e640a8138a58b190438a86769037227c4518811103624dc48b92c38f0617d433a52c18c5a1a2a95fc2ef07514af62d1849491434aac45047e38f4a1f8a95dc92511454ae60fa804700494ade2638582a56b18d42478412a56718d4247841aa563168c2c148998016000444c52af928e2102490c94512413a5e74c8e970b054ab631e8047082d04e64208138913304f444c8538a557251c43352a98e961e62953c1bf01514a9649288f0a547082c01252a1803e064294fc66504794a760fb823ea48316849204159878e073a0a3c159028e00920a9c14302a6009294dc2630599073e2d381cea5331c2425552978b9e06ec08681e0a52b1e942e687090fc14a4e0fb8667047d20de49d883690872494421491f9276247a948c74b0edd23be3668cca913323bc4204827904e2262947c7a30f854a36333823c91c72564471528b929a21f2474c8e312b22522473c90911d1208641088e6a50f06e494348ef928e23ba06bc5ab01ad4a260be81aea50f16b41e581d092531a5c368473192521cc2942c8951286253a941c2630591255e32b86888d27181c3ca46918d22181c349492d8cba1e52494c95712b224a2411c823125949b61dd926ca50349144a442d1873a0b4293fc0d503a149f60fc81fb075149ee131829ea4f303941684aef95de2ce292ec79f24b949861e8926090a325344285277a4ce0ffa93ac20907820a6266cc3b3075e3362939c12b03bd224e4a68892a4e31314283492b92561cca937c6a9050d49b62cc86a90f6149ae173926984c60f041d44aef85b22bba933c94b116d49961e19263829a48ea930c2e5067d497e1b981aea4bb16643d7525b837605ec0ef52598c72106292bc86524ab2514437525392c60ffc45cc82711712436408890d0c0949463e7895f110b24bc442524f87da2012441c959110549360918024a49706ec0f05249898e13da923c7310f6224ae495894b929a252a42dc95910b549164ac8956a4870f0414d40d78372035c920c3c703a120964128856a47f2bdc0588b40839f06e40a781cea47b185430781bb03be05f40bd8798a47706e40e75239813206c291bc69f0746160a91ac4710949) (ReplayFast.packedGroup 6 0x17b4152912528c21a22a1ad42322ae1004a1a545fa29e196c0fb86a522820144315943b00f220c447f888f28be0cac11f82a5224a51849865463a8021ed413192750da95186386873b05be0fe48ac545fa2820144a1d80791062517647f88a50e49516e1fb836ca8b31cec8ac83f92249514e3299356a8431d2c3da876ea5971e641ac90ea8d4b453c8a886a5284245349659119009e01f441888ff10ee20cc459892711e6514c1958455009e07cc32c843b224a51648ab8651044a513ea2782ad22a5516627c86590c5e14e434484d328aa10643ca80450e9642fc26a9154a8af065487554558e1a1f1c37b91530d2a0ab43735453809e07cc41888ff10ee514611382210c9a454ca27c4a121560aac8925441a882513629090eaa5a307cc32c82270c9a454c39c87d30d1210ac3c952cba842453432c81f7259644dc968824721d608f4026832b069601f48ab8833105213fc459894511e6211c0b8853b03d2320a985c4d5261642fa965d2cb252601cca25c45528932ceca23c0ff0235510632c845508754b2e32c944121d6115496554458942046aa21c1c702b95106a10836700e650fe0af81ae8f6f1edc3b754218cb2116421d85150a2643ac8ab804d00fa20cc4188829116623fc4a2894110ee22944239421223250e60f986510676089aa10c65908b210ec28991570a2a43ac0fb942106560cdc9468247226d508622c9421226e091c64554218cb2116421d851521d60134289915709f20dac0b8816f05ea048485f84ed28421e0c32491530942075c85554218e8e1d248aa862d0ee91a968a8914f22821a94a104a4b808a50e23bec1f30ca6089a371c65b25a11a96028943b00f220cc45988c7080250fc88c86e322ae4f8487586a50cb64b4489b8051287601e441888ff114a0cac392c72506d91a96a1f91190cb60144a1d8079106622cc46384010dc6455c9f090eb25a244dc0fb823f054a4494028943b00f220c447f888f106622cc46384010c9e109c452882b128e243c1fb836d05be0b6c3be86a514961812371c051287601e441888ff114a20cc4598927111e50fc88c88c70dc60d2c89b832b06da0d2c89b872587ee4492371c65b03ee100411e823f048e0a9489291370e4a4564371864b22a61f4c3cb84f908451b8e200842709f21e5c3e387d322a61a5438986e28e4b1c941fc82dea87f0144a1ed42b2877009c01590bf09da18bca1cc45f08314cee0f98333267601f2a15d42b00f150de1558224a86b0d64a1290eaa86710040f98653044e109c19584f90f3150868a8914128424464a18c051285950be8a0914d00a2455c9ac9422a6db1f4c32981f308024db43cb861509f21c2c21382a5118a504c112542d80fa50ae41994299166231c9a45421a29a45040fb865b2842091c968823d21d60d2c27e85291931508632d81f7229a45040288073226e01f44198831116623fc463888f2846455ca1490eb06b208fc152912507ee508416f811b0e260b148a95429a2824534a13c401284b13f421154238802193c27d8426a843196c0fb8359047a08fc2f68b3aa83f0fbca0ec5d125c1506e48c8674a8330ccc18292eb27994fc600893f0a82f20a403d53ffa7fe21e2a0ac121217d504e47f8876a82306940cf914d217e13f4090816ca80f2314a03866ea81f1854385540d8c3e19d20f0cf0503c1502e49386e4a813501433a540791fe2462a02d3011221180e30185fb28070ab411254018f6a1b4430a876e8bdb08ac233902b087a115422f914100a217b48a9864b26b54ffe45988c7268d4ff6182813c8bdb40ac02882c500fa20cc45988c720560144200811b0846453427c84fb22ae1e5c3e987d90bda45642ed8b508a57060c8158f071e0a146c28f852b229e11442158d64a7eb115c989452b9ad2115496a8d6508d614dc2c1859d1aed14a629485710a551c7e1b3871f008a069a38fc5c721d6455c19b84f91e0e3c149fa850b0a86151c20a841908d6187431c862f0c6a160c8aa914f22a216a43a486430f0624f449289170ce21c3438f880d22b14fd62e383672056453429384c7083218bc8a784512593097464540a9a2ae01c433381f71e0a115c01d843b0b8e4fd40d08193033e149c87591370af2133c2638337004a105408282690152030c85581dd0956075c16192c918094fd6038866708ae10ec8aa81f7217e4fd40cc8183226e0c94946830527f7024c58853f58b8e13e401d91571e0a43ac9fb913727ea453c317841927f3150c2638526a7ef171c01d81f7034a0914293809b0af2133c26380ff004a105413480bf01514fd63218749060a0cdc3c18937128a227c1b553f38e9618e430d53eb8c7213ac98a53e9926e4fac8aa93e9087a11448a693f189d649629f4c937108e190c9f487830bea19d448c88ff10624fbe02693ed82de001403d53eb8c861d243c193e989f2140427f9141229a01c49f3c66708a610ea9f2c33b27994f8e016802920f105b6200842702da0ca446153e18c9e140421353dfa75e014448c807b27bb23fc41853db8cc60d8e032843a86c30d841ca8362a7b300d40889384a7af014c0eb816ca7ab18b434753d380a6027c00752ed83e24bb29e8c0650cbe143c21d53cf8ede0bac36a53cd83e64f029e5c1f3066a089c9958676a79321cc9e3c93b10794f1630893c38a2a10ea9e0c64700b2)) (q (ReplayFast.packedGroup 6 0x18c88c805f00c2012485590eb0ca65252a44c4d50a7108e68a7823903c150f68a994378d2a45429f6c1f3286d4d662e085e48bdb1d2c3c94239a28208e488c86532056144420080490bda06740c0817f032a453485f802b00ee20cc45988c711e6508c1a3842722ae454ca4d879722aa1f4c26a91590bb614f22f6d14104724464815804921d650f481591410ca610048a684fd26b10b0e45e89451052515a11cc511009200740368069228243ac81590ab27da4534123865b023617b41958239054a525c3259153058652222f6d0eb2156075c78285ed22ae0d2c11c8ac507d6076a9f6c2470cb650ec03b883327da22cc27c8501118e455c1a3834b22a61e643cb82390c161be434545118a220224043948ca95322cc42654a78c5650b634b87350da54fb641988b3118e108e20084228a234504024851100da4464a16902a8a2345049f68510a947449408d942587ee2b729f6d0eb205610040249457106622cc463845f284a4532288d02b226e4504288804921d6528c88c865b27d9528e329933a8a2306bc024913721d640aca1d807b106223fc43b94a5223201a48558401106622cc46393e122ae3c14a51811b0a22075c0ee8ac8a94b0ccc3be54a3a1d63c14034822f2156046c3cb81d7159217440ee54a1917a25144768538a8530174a14877ca93f07dc9465481833244daa05c87922a622cc32682ad281551ce02e9472a85350a443c41e183c25204815549d8c5a1ce4984549b89f213ec8ab94998cae4aa2a4bc057080213f40eb842702da2304006893b107a03a2a4ac1d72821524e0c18b1ca92303ac9e388c0a91f169c0e6548da26e449463dc3f718f5522e49281d7109205c2a44c15f1e0a42ac0ed948583ae2b42a40d4852901521e11282df26534ca443754858132520e0498b3aa903322ca3fc09515c951f632d824928f7118c9f65479928a211aa3bc333044d51d6249841aa8ab0104a2a5473a846504c9aa547188d612aa9aac1f326a9139e27393e2a89b0cd4199944d22ad51be3a98794a8db13e43cb41df83be4e22a35c12102dd4f0e32c93c289cf19647838f05004e00ac85f862f08aa105c20c8491091a10ec2739386a78711649e154698c5e010422a84170832124401294678996160aa30c6130049517e200833b27c21df4a09d41311895166315804108aa51562498416a89312442468582a87f18bca1f54418a32160a963c65708b24b1a1a3c64b268d07868a7834703c118962ed853a8bf3167c97845f7830606ba1abc05128450d1e2fc85f10c4a5124a2085f70c4a19640fb8347226e4494a2b883111fe22944478356a8971d3c1d454418be218942fc944128934464027945ea883189432c81f7224a51042fb862528ae20c447f888f114a07dc32c835786ae5164a309433854a08fc195836c86af18743128659287d0d461a88357075150be2f893568c4b450402885f126b517de30e85f90bea17c48a8862522aa17dc32c8455087613e4a1791572892013c88c9433127a24944179456a89301f44198831116623fc4a088772866512c88c543380e61e0c1959449252550be32c84550876171c34491511e0e3c143a585210a3243ac026807d106620c445988ff124e21dc3db9119044e0cac3ca945522491ede3a581f727e611c437685830e8213c43db45f7a2a218948aa861d1e0a45042fb86110cae50bc22f84eb1496106496a876f0eea42fc02085a9078a41e40e992cb83862eb22fbc05122a218948aa861d0bee17c4a33914d28ae20cc45988c72846455c3a585f70be220cc41888b311fe231c43b8427286613e427e92cb2231519e02880731e0a50ec22f84eb149601e420c92d5217e20cc02088b320f2231c21384f90aa616740e681c3023a2aca2f6c64f0bd9243e45989408c0b251c4878604a8cb07dc11e54638cb211549f6c62f0d1d4c2e00180ea8d4b13d418c87748bdb014420084fd084e22f44618945124a20a442493ec83c3453c35285ed03c1180e269930a8bdb19642f691570c0644dc1a3911903e6013c328945f80fa20c447f887728970894a279124a8030aac3eed153094242aa1a3d1570c563c1c0fb8247047a1a2c1a387350e761f72301c5ed22ae515c41888ff10ee180c88c81f3009e4d5632893548c07515c03986030656512c949524fa8c650043da8297051e4f3c92783a8a8af01f4000807e8c0720c447f88a506da516432c862b287d17b632c862b0bda4464027807d106620c445988ff124e21dc22a86890e1a1cd48a991250c9a180c15686e48bdb19640fb85ed288344dc1239435869608f22f6c5ed009a51022f6c5ed0cb218ac03e883111fe223ca1a9293054a4494a30943f88aa1a22a1ac36700e60d64a1f90ea8bdb196422c843b0a26455c3158f070d121cd439d929522a645643e48dc683c3453c2f691192282194c028840103c244dca29802b287642fc8a6943526b34d64213543589fa515a0f0d1410ca60144200933b21d6514c013802b27c650ec85f942f0246195c03e8833106222cc47f88c710ee109ca19877d09f218641958797032200941f780a103c117b68a7865b03ee1a943158f070bda44dc123823d0d160d2c1a387350e76455c3eec7dd22a645643e48ca88bdb453c32d81f722820144352862b00e6517c8a6807d106620c445988ff118e223ca1a823d047e) (q (ReplayFast.packedGroup 6 0x8a488c81e1229e196403e843d0a56019421d944d09f207cc31686890e1a449434c91570ca21d3402a90ab0942454c156822310f222cc49389410dca18043c1474d83c2453c32c807d087a14ac032843b226e08a488c944d0d32455c9aa872590de251444f87248d3314ac8a7807d087a078432c862d224a44dc114911900ca10eca2681f30a421d2c87580590d3245641fc836d1146249443a822704421934a004699845244640f0914f0cb201f421e852b00ca10ec29090eb00b24494344870d226e51349688739103a502a301c0450832105c27984ac8a5708a48a781e104a6518a15ed46920f108a68a7947d03c2453c32c807d087a01c421d81f71e0e40ac420862f287e08a437684970df645ec11f84cd06561e24177852b0ead08a68a7902b00fa210431781e1087a1964038843b0b8e07dc89b8229065608fc34c9157066e43ac28d82bd0f6e21048a681e1229e01f4317843d22aa180c32c80710876171c89b8f071e0a126407f8583169213cc85f8325060a2c4215ed14f03c219640fb8071065608fc1529125287e1c34317902b09ce01f421e843b0b8e0af485584ab009611ac2388075082e4b5430d883100821d9c47f81171622223c1b482de857b453c0f0912500fa10f432c80710876171c0fb8f071e0a126415e810501fe160ca3484f120f24ad48a8829d04f62bda34cd14f03c219640fb8071226e40ac4208229065608fc03e943f0c5e10f421d85c71e0e3c1428c86990f6e40ac420914d03c2453c03e862f087a3c14783865900e210ec2e3943f0a321a648aa86030a42126407f8583169213cc0d64229a2a6453c0f0902b00fa18bc038843d0cb210ec2e384f91e0e3c1411491570c921d3429591550e921e0c49b8945113e0dac18290bf008a106427992b68e9b453c03e862f03c210f432c843b0b8e15e424c846b0a4e105c0208117292514ae8a6914f03c201f4a1f843d0cb210ec2e38f071e0a1d34293858309e214aa3a6c62f0ad2131c3a6876f08324b5402086c309291ede255856b08d6105c9a292d4845307848a7807d087a1964038843b0a4243ac026822922491a6631781f70f6e4fcc34c86b70b0613c496a4841a24a453c0f08071278643ac0269137258e455c19b822989ce01d441888ff114a516a0f0c84100924504200914f03c240ac030806300be43ac88c90ab03e6194c4be86550cae454c8ab82b50a020cec114497d83c240ac4be914f04a251ea4bec1e1205644dc892884100c6446403090eb291a450248ec3f906d9207639c873b287907864208049228201f48a78447229a50ec0f0863f0cb6195488c915303e652c48924239860a229a0f0c841009201f48a08447229a453c21e862f0d1e1a240f09125048e446432982388fb3251c48e4239833a1f620f0d13700fa4504223914d108201244be806d00d243ac11c81e122ad08a640e8228895b11ac2c144a9895215cc25648a7866a4bac9aa4841a282100403e914f114e52548a68447108240ac88c825128f6017432986570332067c8ab90eb217e13ec090833b02de212449288c3085152de07594b5928a20eaa59c93b124552560d29125229e40ac028943b292a18fc32d86552232454c0f994b1855a52be11294ad90de2514a55c82900e94ef6028812127795256892902b033a5252a4dd32905b94ef619d8501277a1df2a4ac05100fa453c21e862f0d1e1a2412391190ca61f66875914f048e44640f9870d0c5e50ec03e843d1e0e3c141b98075267a20c48ab88ff10ee223c11282ad22a61ce439a915922a20ff4170827b20f2010420b84190b46123427185430b061f643cb48a7a282525489b88a72232453c892805d2936195c8ab833528664d52a4dc07d087a453c8a6862f0d121a3c4539119088e40ac329805d012644dc89283f70e1a4534a4382ad22a61ce48ac85ef0bb62caaa43c1f3290d523602e948ca92b52548a053fd8c5e4ff2a4ac8a712fa40ac0cd9494926b21e43b088b31269525e3ff85c30bd552564539119226e449402e90eb291b0ccca52943390de251444f945a9497075c076497da23244dc892805d00fa10f48a7807304a61a44317870d0d1e195432b915322ae0ab49aa886f128a221c4b9c3f705bd229e420914d114e014402d902b033643aa420c07d229e111ca3e902a83c342ac892914f0cb607dc89b840100fa10f4039943b00ea18bc986882b128e204c41a884103c2106496a8a4b008211dc85f9079022e048404f93d3016e02d44be827b026e45444b986b727e60c92453d125229e18bc45353fd89da292a453d14f00fa10f432d868f049240aca1d86890e1a07dc89b8075106223fc452888f07ee50cc16f464f92b2229c1c44239866e1404327914f287618bc11c8a4b217e0484422c16f00ea1abe4248925105d08e619b84eb03c245544228749116625043c141e189a613b427590bf22aa04849fe407da29e078411c806b21560194815807122320124008912500fa4534155862f28ae20ac4198831128e22cc47f891d11e621dc44793ed0bf617c4326915308aa105ca1f841908ee1c3439c873509a60b7c8ac91510d5e1fdc29e407da24a11640f98659055601f441888ff10ee4fb411086510c9a0cac8ab91530a261e5c3cc86f70c161a22a1fc659287d14460f982ab28ae4ce4110423983c2453c8a085110472) (ReplayFast.packedGroup 6 0x1ec41988b311e6246c4a0851d22ae190c27f86750cee5034a4485f50e1a1cac8a891550f0245643da87c710091476493851c8e032074002902b03c21144335913704ba1ee4022870121d601bc09187dd009e012c88c90ab03ee199c11d88a5820a00923eec12300de001445291570c86247488c83352796144438c87dc923b01140fb866704760094152809d020a515c85594b71051229695a87bba232515c0028833106222cc47f891b10ee4b3c49b87dc8e0301140028451009a1eec88c81f7251a1c04195915728ae4c849f447bb809a0014228914e8e03198c0028f071e0a07dc946807104760cac1529457106620c441488b311fe251448d88a510764b3c968891d22a617c48ac82c50df60afc380867921560d4439180eb22a2027c31a87bb20f24e0624986cea5a30014967867522a6188438093f322a91ee6002866b03c240ac89b825d103a114485f92d100de1ee4027804b223242ac0fb928d0cce08ec162832b268b454c985d2cf25d7245c49288a328b51ee6037802b000a3c1c782807b106620c441488b311fe251448d8877114a20ec96791530cbe12848558937223207dc946823b256a0cac1aa834f054a1bec15f9157123a0dac07583a90c864564182809f281a455483c91510f720a5c9c952d183c214bc0d6514f8c8e4cea423c4fd084d21160f994028e3f197c21d41e1903a45340f0902b0e3e211427c85130a2a455c875897d034642fc0158121000a190c99e8075223220a40fb928d128a0cac423816e908b40ac8a6914f087a1c7c0d190bf0056078440e897d108a01d441888ff10ee4b4421d863f0cc6199c8ab933d22314b46002807100d6446449b90aa8e3f453c21e881d229a44dc96885130a2a1c7a968d137205600148a7843d103a45340f092d1217e4bac037843b0c7e199c32f83f72232454c02782ad0e32521a975d13721d64bac21d86630cce455c1b0833718f14bae002807127e24464a0c9154a5a3453c21e881d229a078427680450832181c21d806b2945453e8a681e1229e20724bec04f12fa07dc88c52b583ee0d64946514fa29a114c645497d809e013488c90eb12730d2494649378c8e4fb240ec81d2281248e31093ae8d4b1d2c31c86a490931994a1a481da056014400284490c8a100440e41e1800a19ac12e81e1108b0674875481d847a109215ec7c91bf907860f084530579204e31986970f6a1b3a28ec1f7000a0d2c9be8797054a1c243e391530c821c6437442bd83c210f4815804d000a19ac12e825722821004322823d27c2109c8ab84f90cca0d2c15e42c390664e0433941e1a0560014335825d04ae078419582c3228201c4333929308760a940d190bf0056048428e4699a70220ca28ec0050a26455c321850b09f2171c0268f071e0a150c03a8833105222cc4a28927108e4f5c85584990942160c8a992b50e3250dc37244e78e124b5a161c04d000a10043228449047a4f84213915709f2199415ed2a922aa18840d190bf00564f7a11ec00508920b0a114c7230ce5078602681a3217e00ac09081e1228201c4333843b09f221120f0c00508920dcc6b240058452001481581e1229e01f61289462800b08f402781f3229e078432c807d087a0014875806f1082139c8ab8651224a2074a574005800a0cac11e804f229e078432c807d087a3c1c782833b22ae1a64317943f0e1a449415e801100d6106420b90ab0b460aac40988490a3a5102424c79925521e5c3a884f70b9a180a409c48d091641e49f1915100ea09ec41882dd11fe223a15ed14f03c201f4002823d0676455c892943f0c5e0cac02781f30cb210f47838f050876139c2e385190c0642fc090881d00ea20ac418894711fe204c43b82250bfe19340079153013a128437b849721561e549e986190579207611e944f03c11a66002832b047a013c0f9914f03c2196403e843d258e144c03587990f2e42ac30586890dee449434c91530556193411247b780de4f0a002d14f224a18bc11e804f03e6453c0f087b722ae1944113886f128a20a440e914d000a43ac03784e700e9001611e81f3009e19441138875124a21244378945105213fc0b7800500e920f624f8582903b08f40f9804f0f6e455c3288699044d1ede03e843d229e078432c823d009e07cc42090eb0f6e01ac85582ab044221bc4398875128a24ec4928829107a212440e47b780fa10f40f0914f0cb22104875823d03e61edc424892510ea5142420c06f0a4210ea40ec23d009e07843db806b21560aac98580748f6f453c0f0865900fa10f47838f05087613e42e3851902de180ca0a469990de2514414823d009e453ca1d8074847b4464114914f03c2196403e843d048e4f548aa807103ee08f41a591570e920cac11d82a5087613e4348868f0e1a1bec315915322a2192434a86e5124624ec49c87828c0301649df452b8b4613da114c69922ae44dc114911903c2453c32c807d087a14ac032843b289a13e4328860122aa1d243c1893d124a21d40f982270446449402a874d855a1f7234cd14f0c5e1a62006c00d01d51a6689b8229223207848a7865900fa10f429580650876513434491250d3219348a984a10df61bb485582ab1a0a284c3c4861a8d3314ac8a7807d087a078432c913700ca10ec29090eb0452446402c85190b8e13e47838f05277e180c85f4601a26e)))) (q (q (ReplayFast.packedGroup 6 0x51744255151807618e49fa841709e213942564b478c0601fc959928d000a44dc11e87250cce018c21e843b0b8e3c1478384990942454c320938b217e20749fa861d0c6a4544387867125d64492567c0050cd6199c03f8063087a12847828f07093210ec2e3881d27ea18d401d8acf0e7e024c8a991510e1e2d4a567c06303ee4cb411d460380fe4acc9468005007608f4392866700c610f421d85c7226e43ac3358f051e0e0cac19b949f2526455c0498519224a4d349c590bf0c0618d45a390ab256a075c5678b4f8df61cfa5a3c43d0cce10ec2e386030c6a0b1424c873f0b06207420a859d169e14dc5a3538ba56614bc9bec13103554cbe03f803b1e0a3c1c30e932f095a105a9a6c07f00763c140028f070e461c648a891530c6a125c9fa92b1082d4cbe03f80050c3a18849fa84f122a94ace392807f048a07dc87592b300b6450403186670476014c855932f25964cb607f809aa597115c03f52b38e4a01fc12281f7047a018c333823b10363c1422b93f708751c9687591190e4a016411e807f08ae4b2c8a6807f00b208f4002864703e64acc0cf90bf02424494996805903e60aac9eb93bb04494cbe01d807ea65b42ac25091530e320ab411288791166246c493930b8dca17cc33852c58e3219c2959d2b300fd1c968759119226e0ccc002872527994a36962914d21d608f403f8005226e4a3488c81f30c8e0ccc9e08879116623cc48d86750c3a115c9fa84d30a724ace27c84ff27b6455a946d28d256601fa946d137224a08f433381f700fe019404c8095251a08ec19583e52616454c16290ab21d63c1424e81e325f54c2e9858004a657027c07553218df61d0a977c0ff02314b2e0d2807ea58b08f403f845b2567520c645526b88b6144c9ed52398d2e1b3a56cc567127315ac25348af8c6a515242bc3e524d5212642b8389121222ba40dc063048a212235dc8b310f110963e98796847b08f400291410c8a100403f8425229a11140cf8193226e43ac27e8427118a23fc43b86bb0f72446235dc07f047a10948a69141032643ac27e8005088a19142008427118a23fc48c819f226e07dc89283f71036455c00284450c8a4ebc491940d0d7618748aa91510cba13d4a108938884b01fc0d0823d800a45042128445047a42fc322840100fe066487584fd2822109c01d88bd128a23b429c853b09a613540f491550c72106404a8b2e927f07cc96782ad2659243e2358494884b01fc212914c91e31d24280833b121d1c0632e87008f0307cc1568719265d189632293fe884b069411ed141258a01fc0029137229a111485f8781047a4554192830518ce025456c423d800a19148a684450c4a19dca06870d22a208f4212892511e214f42e985db22b21ed4406423d800a45342228645281a454403f90bf00763c14269823d256641e40e681c316f11896002862522991e0603f8005226e453422290bf012648e43c09155064a0c14587478180fe0014322914d088a00ec31c8419127e51548a88781281924fe85f8f0520f2523c9654781800a18962228645271517d646288bd11fe251448c893f11da19d44918677281a14ec31285f522aa1c348a885d322b21e043da87c710114b461fb8b22a58b44dc85f807f27d64554192830518da4fec03f490f82de1e0c487884ca5874d549958674a53f07dc1ac929e9037191419b850110360db295ac1f72732076a927d3eb22a9109600286450802230c21241df83ee08c411581dea29f171c293502b88d61292424c1f71091236e4a688da92fb13ec6dd4939a2b24b148a948478802211a418c8ff1062515a437d2ef0b0604ac26841dfa7124e640ef483ba81e1e4a40ec4f327551aee02280050cea503430e862122a245543a584f527e6106c35d876e8fbb07cc15a82248f77188433a422783e6089a3dcc1f30c8e51da11ec04104791cae322934c8e031f4c3c9451d80da07dc1ac937c80ff01fc892423d800a19149d7940d0c3a51d48a841e18c8a4d1a03fd02b03c201fc380872b000a114427c823d228225f43dd800508a207dc946874d0656147487588b3106621349f7472b8e0240ac0f0807f09f208f48a080050cd6095c3dc90eb0a4200148ab8643047a450403883492526114439588b31066515a395c0051e0e3c14479891b0e551ee600284510f72515a395c6750cee503429c861d0c421c34395915109a61f723dcc4f9047a4504038800508a220cc459851d25260a9441489451076246c02692cf22a60b1452590aa8a3b250448d800506560d2c8ab8643258508fe026891d0d5e51aa11ec00508a210043228051047a109a03fc00520560784228881d0e0201fc4be823f21d61d3488c851d10de2514414891d032a42fa3a6c1f7127108fe4be800508a208fc3dd451d800a191c0f98225126e1d3211fc1f7251a0d2c8ab84ff193101fe380881d000a40ac0f084510cd6095c0fb80710cce10ec3dc90eb069208fc28e88b31066065485f802b00fd2476015807a8a3b00147838f05123614748ab86430cea19dca0692cf0c3a1884386872b22a2454c8aa91590d2e1ed43678407249d1ee6038866703ee00142288f071e0a1ee485f804528ae20cc41488b3128a23cc48d851d22ae190c27f93e90cea19dca06853906561874310870d0e564544269823f0fbb455492791588f73013400284510056) (q (ReplayFast.packedGroup 6 0x24e4930928d215a446c8a19127253f015c94ac84d0ca60aac949c8c70d760892946c5d9190d49fe42688c111aa13043868690a4c322bc93090ad2236450c893915d00ae49be32983f705561c9ca4352618bb2455421f86550c5e448c88b90a90d1a0aac37d8c5ea283001421d86e3229a18fc32f9261228217642258c8724db4bc42e08602a4c344a4857911d22ca0fdc15580550e3a521a92ec6610475493e891872d2289491e2cd93b4a48317043b952378b9e0fbc92548439086003a8acc717217d4506856915b2236458402a914126a9455e2e7924aa2a30d9c03080050336024c8a890ad224e0fdc8ab824922a6456c8a184411645455e89382552236453415580552286194ca4382250e4e21cc8ae93c701d6027c457907aa2a300141b385d922a2455c12a5151800a17648a851418c8e015443b88c52282450c2209346a283495448888732966191c21d865f2282457a8abd15312722cdc8aac44b087e45128a9c667087545468a6893916a1453632c843a81cf039c40a4939a5e2170449c51418e2e0ad498551378cba4db2892c66526cd4466026933ca1d7115c8a8416d80b605b285fc647279542ae22493dea0f31e7c92348ef8ffa23ba3c0c6470f0108a630f8228927f191c49f49598c8e4b0a41dc65d1075229e02788a6929b1ea491b4947877a49ba4a2c04b126d08e602782389287013c9f6493d80ba517a49dc40127c124be02e94a4924b07c496649098f3e4b8a483c7a325d123fe317930c91fb16ac93f47b38f3e1eca100c1f10401081e0f8820683ff07c40ff420583e208120e2c1b5038923ee1b4926083b306dc0ec422183e60882213c401084d08960f98224844707cc11147cb8f421f2a3e8c7a10fa11f363d087cc91771e7c93647af8f3e1eba214c40108511ec63cf87b08f9f1e843e7489d9176227242fc8bb10bd216645d8858915b242445648d19212241a459c90911a1207e459881e906722cc41948c591fe231241fc8ff107d233e49788ce912b250c44a48ab929a22aa40cc94d1031232e4a688ca91eb256447a48f9924a24f2431c92510c5235649d88d490c324ec4304835928e20d2407c945101d159647c856491ef23ec2b248f591ea1592456c8fd0ac922ae47b8564871322ac1c448a9915a0e2240cc8a90711003e40c800e902f205c007480f901e003a40fc81f001d3c1e30a86d09e0b06e4a47434780ae0d1a5a3c5a126c92b3e29f93b8928301bc9e2477d80ba1df21abc44706ad246e0fb9398917b07d49d648a38f4e4d7a101c627040521e63d29294909b01749a447c38f461f0a425c65b25a521060dc9240825f06f409747578f4e1d5a137c1f904dd1f6e3d287da8fbf1e943ef47e18f4a1f8211dc1f70475072e0dc81ca839b06e40e641d38372074a10ec1f50439086e0fa821a842f07d410b421983ea086211bc1f7046d1a7e3d4869e8f831e8c3e047bf8f461efa3dec7a30f790bce0fd82f283bb06ec0ee41e38376078a0edc1bb03b51f163d187c48e4b0efc92e471580da4a7a273c5cd09cd1b8e33188408beb01b4371451d87d24b9a071c7a501c51086038929286db015c02e90a2847b0e741cb835c82e3070c55d412b8c8a1004a0484208153131c291400b82e60092002c0a9228208f402e9119001601fc002819b229a1114322840100c204ac04c929f22ae13ec2fa8420825701fc0058199226e064c85f803b1e0a3c1c89283f702e22494451836f060a455431c8417083211ac2d184e50b06171c09541718152450411e805d2232002c03f80050336453422280572156191420088c3122e108496784fb22a6455c162851c825701fc0058199226e0fdc0549141047a017488c8005033645342228193217e015c8558645080217342519153259e244448b8945124a22f4451842106da0dbc27d832b060a455c8aa866502e102a6965812b0016199c420807f00c210ec28f8f051e0e060c9499151015104ae965800b00fe04aca409119289a002c28f8f0500fe3c1c0c9818322a242fc1b39155064a0c14698412ba59601fc00580610876197c8a9860727b6455c00291190c8e00ec20b846b025642ac2558055056a17042e68199226e4d5443c88b31236249c985870d0e2a202c8ac42a38be61b92095c07f0016018421d86070076105c23593f50b46184c7828f07093e45442c1881d22aa04ac85f8025014241e40cc9137064a523c18281c3173105c63a5879c82cf0c3c1d4400ba56644dc875817100b6450403f872500a642ac33391250546018c21d85c70942454c00580050e321904782807f1e0e45448aa862125d619c2005c005256644dc875817100b64504392866700fe018c151843b066e455c289914d0a32014c85591250942454c38c86410b8e002c0008f051e0e059c56790bf22a24cbc8aa867109aa0c1448992af0279059e875817100b64504392807f00c60a8c02990ab06564a4c086816718390a8e1518005256644dc875817100b6450421e8053215644942509344854743ac0b8805b228201fc392832b0132527a14ec29d071e0a8a301c56b095505c611e87250cce01fc03192b3251a10f421d84f9226e43ac0028171229a49ac0d09157217e190c19b812102de213445989410f061d249274171847a1c94333807f00c64acc946843d087613e489b90eb0c062d1c85581d702e2) (ReplayFast.packedGroup 6 0x17643968dbca1472acc05a9115000a42e485090af214642b4854864700ba13f487948c391864a9429d50b9956602d40079115000a44f4002893903da446c85c8aaf06d943c600289392285430693f88392173015487490b5a52a439241cd24f24fe0ccc41c50b387ce076a41cc83924fe191c02a822710ee231442681d721d142c619994289587493c8a0927e956702d488a800500ca4f6c8a691530e3e2acc0d281ed1586428485390b5215e428c858805922b12b0e5618ac906c2493c93f9141162d427e05280da98630ba40974ab3a22a02d455980650e3e454c8a6800f24da07b4618809317b2075c87790e321e24b8c8724c3180ca1c7c8a68005186222bc39f4c31a23a075c5644ab3956642b2569c6fb0d212b1639c8688816b445400280b521422b1497590a9087e42b40d081a527d6427c85390b3064a0c1425490a70caa51ec852809307ee2c32562c065229a454c96990af214606840d293eb213e429ca0c90b28dcb0924031809a8bdb195c2f640b5a22a00143728ac50342067c05a81d715a52bf60fb802495a7003c0029151218222bc88a81ed28fa49bc0498ad0958b2b4c562862f28fa06949f586e5222a12a40f6865528f61a2404986fb290a0c9487190b921ca0aac57e4ad3958a1b9488a800515a6075c0d2911503da001489d8ad101264ba41fb8bd6963707dc3309465004a2b2e176812e958b1b940078035222a00140d5915104a218bc20c84170b4612a4946865527aa13da372c00f115e00d488a800500ca4f6c8a691530e3e10ec0f6863f0c0e105c24684ab0b9a170437281a1033e2b1456546e58dca06949f58b1b158b075c562809317bd2c6e192836121ce438c85c91411a611b9658d8acb259a04840eb86e522b645a42ec84ff18611b96029844b22ba45848af87210d2a0cec15a86e502d652a449350738b5607325cac5730bcd2abe0eb85d91831003e01d800f155e41cc8a481a1034a4fac84f90a721660c940e18305172a3c140e685ab0829452688a8aaf001e00148569149215e42b488a90a1218642a427e8db9800a176449c8db8a2934284559911fa152016c27e864521e7109c46192a50bb214ea559d0a127b642d427f8dba955f003c88a8aaf1566452285cd0b921ce0c148794ab38076068456c81cd03da2acc2a685c10ee61052559c1191566447c59b4679922219de33c85f10ced452655789392291459e2e281dca293001400791150232450e59b9143228b07b4564514383ae1764876511ba1c6445c88d85d909fa36e289fc635121d44e62ec9142a23f079c5644b3d89ea4962557c00f0076445403293db22a61c7c21d8607082e11ac25585cd0b9e2abc0d28ac3167943d66dd81691ac92abe88a800f00ca4f6c8a9871f0876184c303803b082e11ac20c85a3095617342e785c1155e04645648b37033e3c140f38ab2967b0d845628b35162e2cf40b4877f21e9447687890ed21de1c5c2ec8dbc955f00ec0d58143004a4a9c1c78aaf1587024c5618bd8a18701948a6400fa1860194043800f09521954a3d50c3801e453401d862f0832105c2d184a90caa1a2439a890ea18344d421f9138816b43b421f90e8801f445400280b500ca018c00792ea816b00ec05a8119013542f623792a6a0fb3c04781858295a743bc22090e8801f45440d2913b03422b4c200844100ae43bc83e911d21860ccc09081d7013e00bc0f9816b0652003a561c361249e49fc8a08c789073075c87740b5a22a001404980b5083a11048a892eb21de06840d293eb218644ec192916703ae0c1456181ed8b9e077205ac03b222a001405a90c1215102d686090e922a241dc97481a1034a027c95a90bd227600bc0e183f703ae02d441c81eca18310ec8a9863f04aa06949654ad3a1d245448a2913b222e06849f590bd28324522557caaf15892b2e876844b21dd2abe0e88aae958b0d845658ac515a61dfc89f9141223d2c6e861844b21812abe1b0924f24fe450458d81e7155d49fe0eb90e2a49f075c873514186660cd487a51158076445289ed1452152445c891924f0c8e24dc92a89110ce6187c4579146a22b45040308005227a4534997819b033224e489c91350bb210fc6dc84fb227e1c5493f9114a65f018489e914d228200141248251222a429c890913500aa4a5421f819b22714cb623984aaa5974b2c96992cd00aa0aac1128873278e03ac04f907d089641ea89ec19b2279234e469884c926f015449b530d8c8e089246bc8d7123144ee89d844122694bae857844121514ba68918441225144f68a08005227a45440cc90a7227244ec89a912100ae1764973c6450e5a4d1c469c8d3098144f68a08061000a10ec8a9865f033244f2971c055127d4b4e856844b215d4b3688d844b22394596396871d22c94b2e893844b225144f689e90a7227244ec88a844b00aa24fc89052c3a79208821b6c36d215a449c94a911aa5274a4c42652b588ee11f48a392b38c6a105a8b1c72d0e4e458a946c5710af2129a937d151251a0db421f9127215a446c937915ca51b448c88b90a9228e0fdc15580550e4e521c31f947aa4c302ec01248638b8a492a41cc863107145562d081cca2a345548a1844122b5450603091510136066c0c98119228207dc8a984a90cc251940ba8ad9004a02fc2398417082a129c31c857109ed450600291410952))) (q (ReplayFast.packedGroup 6 0x24bc8c08061236e026c0c9819921be47441fb8981243e093c8b6920709420c0491382ad0e3a0b7c44692bb06dd2606903844b167524be8db84570dca481c90f84a10e5a112c39f8b38813b00bc22b809c82db064c86f409d80c246dc04d81930332437c8e883f7013a487c42b816d230209048b6830125da127e450836e82db01541558647290d02768db8061033247441fb819321be026c7fc8ff50dca19648a6824f2302146c28f916d00aa0aac180803302da4fb42f8864d040a489c4328869092e52d4445858301d602740efc09f2135027616d827101d6027487885ab01b105b643888732556222c10282df0c3a1c34344402fa36e442c017909b006a05b485b805303be47b4032849f243e1174372914d0136460427c8251055647441998221291621d224fd215236e481c396844b0cee46dc396891511aa428a0efc16d242a442c85b90e9240d05b6017909b006a442c90a805f03be026c21e849f2302016422b91ed09fa194c21388c70d7624bc8e8819f21be04840b681d527120a94112449f80be00bc84d803503be026c556805f03be44ec017909b006a026c8859215083a13f4294849f08c6487a24fd227236e19ac38c873f192d077e04c9215221600bc84d849f22da46dc0ef91d1048a09448c0921f00b2188c4c091ed0a521114562c4fd166926068af878122a1227e27e843f084d1ee632a8ac483bf00d4885849f22da46dc3dc889f2576495448b8c1703be487c124918100b208843be82ad22a247b20efc36722da017c8db8ff50cd6188c12a81df227a26049134c1780be46dc195833323021b9489e921f244e188c4c0c7190c8219c23dcc7b906562604199921f15c309248c0498186ce45b402f8035236e19ac3118255227a489c38c86410ce2244c95592ed21be0fdc1b78303167a48aa3dcd45b236d127e050805f1ff23fd41258241049e47448c0921f00b21ee41998875065218f495c811f02de13f48f6845727ea126424f92ad0b46519a017d10b236e00bc85b898115c2305c1258241049e47448c0921f24df01643dc83332865305e05591b722da0a74594c27715ed2b8602f803b013526064c08aad88ae47b24c0d2152216026420e84fd0a522b8242bc72d240d00be01788571302026407291b70112067c60b81db23a20fdc8c083eb26a5260604c90df236e03940558089182e076c0e1918107160fac15581cb1559215e017910b01324bea421c65b0c62519411d821b10ae0862059c63d043500be8db80e52216485401790df033e47441fb81d701662b1a09dc397053d02ce0ee91670b962c8c5958535165100be8db809f2216014c0558121005e4df40e1813b22da0a740f8827712de02cc40bc837102d04ee8858121242a092c01c92db013648ac03284d523da14a409d840109fa26044214a4b9496442a92ec63d0431493e2209206a1d317640eb815f0a5e107487451618b9e4b828afc44b240d456e01d8463013531d61b38361066631d28acc14d078616ac91d51518942489a8a4c43d089e453490f5145809e24728a1c65300ba0ab494951418d8e1cfa561c64508824d1c460930111aa2444561513d858a198494e513b858a49720b5c12102d5211e02d8846851f0ea4147869b014544e623b86cea26f21fc454405780ae0d1c1579490a25b1cb438b912ca26b0b9c18f511f8cca08ea88ec26b0c35446e2b885790955445e489866ea22b15dc2c084a6a1e713d420d50f185b603ac138809d01b943be30786ce8147028c1374a4b80a6292a876c5d911a542be32a862b0e6a1a2a007c00f215e51fa46bc72d11ad43a60f689391599439e2ee84c0a1c718ac34550c18b3a179285cc3e90751230ea1184fb118542d61c781d0a16701643dc50af8132003a856c7510e01429e3968dbd0ced428e2ec84c08cf324dc39692550cf1058e0b18814a1434d1c38b94069b7b24446dcd3011099306e952853c98331a5c9f948d78982235c33b4149829204ba58dc2272826109a58bd255044d2b4e2768418958712f4339847721452ace89384ff226103b60eb80ec907300ec1b6c62f082d03b696180ec816b15cc2f5400f816a0db40d2800f1072024c8538c7b214920e605a8b3a801f0db40d28ab3016a003c01a911510722c5c049808116362b4c85a81d715852c6e6dc9134962f1b9485081a5216a43a489a911703ae0ccc56490b3162d20e60d281a1006a20e40318dbd012642b400281d71635305e0ed83e707d608da58dc4a9251a07b4330823b16361bec05f84731836305c25384b50b823062856c00521de4394254872d0cc23224854c6fb047536f66de90a183ae45126ded0e725a2439241cc1a51b7a20e404990c1158707b45ec4839958620e48a24ac380ae0014871884d09522b640f688c128522b2446a832b1586428459b84c10b8217ac3869136a14307a45914dbda1d244d40eb9145012636e663d912286db2acc1b690a9222a428485684fd016a36e21b6cdbd156602d488a90f1012602041b68ad38cb608ec56984a886db445405a8ab321e2024c00290af06da001485790b5127207b455750b580ae42d487150afa1d244e40eb8c8722ce2f626decab3016a44540028dbd214242bc88f90aca147187420b4dbda146445405a8ab300c643c40498005095224e40f6866104761bec6de81d717b136f687690ef21ca) (q (ReplayFast.packedGroup 6 0x47b4325802f20d6000c7fc8ff500d2210c9a7916c9087011c4215149808a2cf2278c003236e489c017906b240e1c748a4804d22161edc90a844d09e2515a8a4d1b7244e000c903871d00d61964017906b1ff23fd496190df005601d4414882d24aa51e4445884523024b4c21e9149089a13e490a87b70a1618bc885883d024205bc274832b08324a740208047054a426c8b6827705b94b4e91391b7005e41ac96190df005601d400192070e3a13c641688d510564aac903806b1ff23fd43178455229a126425e847725aa4ab48518aad22da0104278909b245618a459b52c38006481c035802f20d63fe47fa92d12586009c016802922da426c318845508324ab48a684f3091a2ab2968c02f20d611349fe9214a58746dc91392070e3a00bc8358079105a235402292c309794b368b688438486210a961c477249f18bc851483d893220f2422c64d1089292e09f8024800746dc913802f20d642dc157800323a24b0c92a94b5249e46042fa8a4aa597235441652c38006474495a802f20d6012ca5552b5805e41ac013802d005645b486f9295849a18c4373c3150435000e017906b236e489c37380030056437c9fe9215252a20a48759456a52b00bc83582af009652da927c64d128525ce181924e8dd318b434446e7a36e489c157802f20d6012c93f882d111625cc38e92068bf71b9c2fd86e8a4ff00bc03a906aa49f18a4102446d88da1a7a924c2e706bd2286450836aa2bf18bc22f868ea1d300bc835844321d1456e32c845527a94546326804f056a453e03c9117a6720892878c65908b21a3a076c0ed23d943ae2269206a1d3518c8f650a388aa105a60bc66704752f6632588d380a200a4993488d805e41ac076c443240d00be01780ed034a4742232c72d088219ca0efcdb9230103b601791b703be4604232921f111a194c32691ed244e1edc250910b216e016419982ab01d92236469888c966f00c413b92fe91a700bc59b916d0c52234a59bc465243e077c8c08367005e093c0cd910b06c20ccc63c488d88ca487c0ef918106ce2cdc885836106661b9443892ab111a45b41278c78911b119490f802f27d64ff491590df060a223259bc19b005d2236019820490af13e421446e580b20ccc1134465a36e077c8c0802f0c8e1b948f68857166e19c44889255111a01642324b37805e1884469d3eb245522363238937044a42dc15691508dcb493c01793eb245618840ef91810c8e4e3a0efc02f08c2077a232c19b2215077e01786e5048245b40ef830108c917f646e856483bf00bc0ef84658342437a0efc02f0dca09048b691b708ca487c9f5922b0076188c0f880631ff23fd401992ed10ca21ac95589331226481c39686710bfa17fc32086450ec2489c8f684d327a21c7c25084150a16145485b84972216014c2c18121101e12440ef46e58dca00bc0d090df18da0c14180922b22da00e431d821a88cb1b940178ff91fea1194124888d0cb606848b693d521be48ac1838c6c8dcb00bc9f583670dca00bc0d083248dcb46dc7fa8ff9111a487c12080630dca234ca3246e59fea3fe4446921f236e090403186e50476234e33092270e321cfc65146e585ce0d9c01783e503360d7a2b8c2dd02db4cc433b402f8dca46dc0b680650ae2487c42b802f166e322439f865f236e1cfc5a784a1047642dc46991808ae300bc0b6857122da18c422e86590d1d2cde017816d0ae245b401c8ff91fea10f459b921f0c62430c10d85c7255a106487585a302aa492259bd15f24292abe0bb812e805f024c017416d805e024c90a91ed02da487c22286e51915234e1558c5a82db47b490a816d240e3fd47fc857122da22348c0824f0c621b948f69215236e1764469870d0e3a1a3432a9226911b093c01c806310851b9604a802e8ae300bc90a91b703fa1b94088920721360a7401882770ae247b421f888d08c6487c311872d124a191446bd2ab222d223690a802f0dca481c08881fd053a46dc84d82770ae247b421f8093189d15c601d84570942223431788390ae21062446d1b7240e489c38e921f0e7e112c66a46e5a40e223488590b7242a176490a91b70dca01548c0947d11ae487a372c6e500c22cdc557921e966f48548db88d78896235a570c9190ced2abe01d9215236e3fe47fa862f107210642d1846b25e22ab48a691ed087e4a7c5708c86955b131c9c3488da16e00ec90a815f00a6481c2ec86e5111a487c31788390832168c556843f23da430c263914e955b057c0f692f1155d223601790b700a6481c90a85d90dca075c0af844b03da024c5ec46e5a36e10f422b846323da4b9c90f45718b46243a24fc5710bcd02760498c8a805f00ec90a809d23da00bc0b6c43f240d00be90a802f013a47b4446816d243e45b48db849f0c5248ac2318aad167a1b9486f918100662cdc85181fe966f485413882772136481c94f85d9216e4e7459b449f82da487c8b68c1722da46dc17a81930332437c8e8803307ee127c10250a780ba194c42250a39b72219260bc463161e2ab6030915b04a2064c8e8830121bd05b68b68645088a188c0cc91d10cea244c95592ed02d92606396892f9b7a19ca446c09d23da00bc90a888d243e00e44978981048246024c0c445236e429c903492f80c251fc04d488d805e46dc1278199284a474204ec03b005e485404e90b708ae) (ReplayFast.packedGroup 6 0x191c33a42b18c2a1dd2006c00d057e4604017906b216e012c7f98ff705be0d3c90a93fd243e12348b6802d0986188c0168647009620ac41492ab24aa24941028945261a089c17283b505620acc248c64f10f60a1a246c2bf23020034022834f242a13b4017906b0c7a2b4c20c91ed087a50c21a7c00d091a487c90392d1069d1236017906b08a20d3e9a982bf230200bc83590b7105249541a7921f128a46da1a7c82926020b7c84d800d008a0afc8c080031ff23fd4317920725a221348f6845521461064246849d10390b7e0068045057e460485b802f20d60b7c90f8647069e2cf491586210922485422892d289230b7c90f800d008a0d3c59e922b005e41ac85b8029009613b420c863d22da124441584c2892300bc8358029255625cc0d191d0869f10f415f9181005e41ac85b82df243e191c993882924aa250c8db42dfa16e00bc8358029001a0afc8c0804b27fa485416f91ed0ca6111c2489325069d1246006862f0156011420c841709e61254317800d008a11ac20b42df8c5e003402290a308d60034317804508aa106427990a301561252006c2bf230200bc83590b70096000c7fc8ff521be00ac00691d105be01d4073910b15de194c32391ed243e01bc31784550e3e127424b851b0b06045c0208491082d2bbe85b802f20d6012c15f918121be00ac577416b807e0862073c82928f2495441581f30dca0ccc09085ff0442039c0b542dfa1be00bc83582bf230200ac85b804b05be17c4577c075105249549f691b690970c040ff42dfa40e437c017906b001a474401590b7009601d4414882d24aa222c42591b70e1a0afc8c090b7000624dc155921f05be1ce41fc922e909700bc83590df00560afc8c0800d23a242dc025807510524954001884b243e19548db82ab27da0884329833323da442c3db9215089a18bc22a868d1646094c1b48aef04122c3a425c02f20d6437c01582bf230242dc025807527ba2464323844f0ce9003686f800d243e212c8db4ae18c7a4baa425c2bf230200bc835802b216e012c49b887727ba130e9718078801b00bc835802b216e012c03a82bf230200bc835800d22da00ac85b804b105620a441692ab24aa222c46a91b705564fb442185f10ca648ac59b91ed0c5a426c425921521d6130a425c0030caa116434487b90e1a4d3491744c380061154a1f80410f721c3490390a3245e11dc09ec5d7098500368db90b7057e4604155802f20d60934318802b009601d4415882924aa52d49f685ff0ca647b48789215001a4abc017906b00560afc8c081f3216e012c40a809f213600fc10d82f5062e04f426a922a908718a418380750d3b219c102435580864a5215fcae1243e42a4017906b216e000c330804b057e442c34e91d106aa45b4425843d08be1154a2b921523da20a427e930108450d56017906b0c5e012c0168355060249fc18190df105248ac9fe84f5008a4c0490a8419087a1154a1391ec8d3b18bc001824726110afe570921f215200bc83590b7236e000c33081f7009601b42fa91d1057e519494e8243054a45b40168075105620b4955888b12e648ac316835505ea0c0486f812307ee0b6c13b869d21351d3e3a782f28d3b00f427a80250836030c0ae4355805e41ac016804b00ea20ac9558973245618b44149301040a17c4344834f805e41ac025834e857f2b8490f90a9216e000c33082bf06aa45b431890bc86ab00bc835804b005a01d4415882925564c0410285f10c3a1a241a7c455087a4ba215fc34f06aa00bc83591b715c2487c2fa91d100da42a485b80030cc2012c7fc8ff510860ea415f823b048645b4016830300ea48ac41588290dd24aac980843d0d3a17c49a3845523d91a76017906b005a000c34e92ff166e09c4051909a908705d442150bd84864c22421c38f05ea2b8490f85f523a201b40fb8ff91fea18bc421916d06060c0491590df008a13d49af8025217a106a9afc03d28850c76021863b063a086a9adc72d0ced489e472850295c32b848db50e980821052570d227240e1cb45704ad388a62b4a854d0b7236e42a487492270e1a2b865709353805e515c83553498c462cda966c63d008e106a95acae100f143a6386802f20d6012c001921f0d0e1ce41218247245e45b48e8802d07f249fc415882d105e4aac44592bb12e60b8491582772136010459e90df06020dba854c70d216e46dc00190a9243e1ce4903922f00064b348e88661269208ec15292b5005e41ac02590e900f220b4445934d87fa0b7a9a4d2cd23a200bc835804b00e247b4873c02f20d6110c95a90e700f14b36017906b00960fe4966807123da110ca2b90e7905a235487352cd805e41ac00186611ff23fd411d82a505be223c9ee927f004e00b496650a9800619849a490a895c34f745705349805e41ac025807123da11249a2c64526b54cf644582dca6631914224802d0c460b0a997c69d04dd235e31186410e32235c59b52d3a5a64c9e014804b00f14bee28a93e6a5d7011c20c52e9a68e47b2973c0290c821c5c161c2c300f1489e01792e320d5143e287850b0b05000e001921f005e41ac91392e3889e481a969d3dd2835489e8db92270006487c01790a120d54b0e4188918a143515c9ee8919259d192e27692d889e31904850400389e247b4446922709e247b48db800322864602001d22709e2))))) (q (q (q (ReplayFast.packedGroup 6 0x52161f687e0867f307419f92eb29071684932548192ba1f32a3bc14d28d10cfe60e9477067d51fe0679286a8ef167c975936728d151d62cf85c30ffa17aaa34c3cb24754f5e2cf93d6867f0cfc1b98c8aa8cf02ac06782890d5a36d23bcc54d270d0cfe60e92d125d6360c19f85a125e21de41b3854d1b8a0f54a2fccd70fea0b6435483ff116e252c3d885911b6d0cfe60e833f1b81443e0989154a1eb033c0e6433f867e1684975433fa42a0cfc2a6819d0daa36dc69e8dc51aca43d46dd875d292e371c3cb877f221d0cfe1b394970bde179c3f285b11b0634f46b290f51b76371c1ea82e5067d5176279811aa8b71d741855455899e04baa28c4370ee5513e0348236a89b0b5413086ab01620a1aa21d49f095151068a9835ca7a34f444a7543d8dba50daa1dc18306bd50de1f185bd0f9d50d62e185e8a8670bdc327543181260452a15d18d0f6a4642a13c14d0395509631b821890b30eec858875d10b225549fb42b18c660ac4369540f8c22503aa10c5950f61506e1308490a82b1d4426854118c9e21ec141540d8b424ed2a05c59d292d1216242855f0bbd502609881caa80f08ac164540392a221fc9ff54018c7618dc3e253ff84c20b5414353f78d5a16543d953ef87964a3a9f4c59512114f9e1e581cea7c30e1c1398308a1ef1d7487b53df8df603fc25553db81260dd40d853d790024ed29e9c5c30fc54f4646e84daa72711cc9c953cb84664e5a35cc6c10d72186a9e4c08b02394f1607f82c6a7870ee43ae87aea5a34b4460e53c1878e03340e5813f02960204049935d24fd4efe37b8740a3a30f248e853bb8b3a179a9ccc0c927314ee613180ff0e120fb416653ad857e0d829d5c65b0d114e7636e87cea73302f4012539381e64a9a9c7c20904a54e2e2b98494a70f17bc2f385c310094df631a8418a6df22b44a9536da4ee1eba9b3c1a325e14d7e353935387fe499c3d84ff79fee11fa19fc77f067e4d3e9b787cca69b034408e48418b422102991c7ff0bdd292e2e187fd0bd12106420923b007a0304525530985ca43de1dc90f70f5d47462cf91d0a5a718e420b52d1a5a22cea94ac3c725294b469698d83078e4b42975d2d11b054ba637d82c8a5a74a149698d82a5c7132c09752d3a52a4b460f28baca3a320048e852af900217ba94ac5a11fe54a166df81e91b0549fe06681cb053e0a640a58637043549362638524a45f0334943522b8b3e4ed290fcb95092948562a392f0a40f166c8f6c54d25e11cc636e8730867b0a9c19e51d18d8a4a3a8dbc95311a2177a8c0c6c701a20a7a398c7310f9d45b62e2925aa27b4ec4141513b910a0ae284dc3eb2135442e3bf8de8a1ef4a1418550eb864e0e7414d50e78156071286fc15b24751f467fc87d0a187237426b50218162408285ec77f0f9942de172864ea04342c48108482a1630ed42c780b1215304dc0e2509b81f6218a835c54d0b3617a2817d2810f99408646788549ff3239c4b04ff79166254a7f9c0cd03a12cf614c82670d9d2c8e27786d4914308ac16342178c62085a446c5a103a1128e251888d00ba016c810488d894640bc02c902289470134027805121ed01ee02784470ca601ec99184268937117486142df92e60c0c45041c9809601d2076c86728ad00be01e815d037207242c1400d80ce4932001cb23111a0034001802f20d63fe47fa84a3093603b4013802d005645b486f8631103a1062076c0ed0006003425091ed005e41ac903844305be01e2076c003001a2c8c25091ed005e41ac903844305be2234076882b10524aac980884d268e46042f88243048e46dc8b691d1166e00b44b98205213648ac18090df007a2cf2591c2df111a03b4006802f20d610f422a845f23da4854591882b10524aac980884d268e108c8c085f109fa07dc0348243048e442c8db916d23a22cdc016820521360c040508041249a437a591c43d26a52c6e0338b0f82464ae2577c653044922a69998b3685bf000c006802f05be41aa446c00d000600bc835888d05bf014416f488d801a000c16f921f0c8a00bc8358449268e00bc835921f0892231c419935289e701a489e434f8c4600b44158829255649544928205261a0ed413082ba863b00b499993488577191c027930d0576089a076c00d0006128407642bb85ca0f6415d88851151077e32386230e5a19ca076d1ed01da45b4001800d057e460432981df005e4d3c83541df801a000c250888d23d903b60068003005e41ac0ef84a101d9077e001800d03be0b7e25091ec83bf00bc83581df21be00ac001800d057e514c8c041df863a487c00182df005e41ac00682bf2302013c0219295069e048c0ef882915de01ea261c4f906562c6a0efc003001a0afc0ef431d863a130c86f8043062a02ca261c003001a0afc8c0802f20d6013c261431d8006003415f9181005e41ac027834f09e60b7c006802f20d60c74091922b0c4242ac577c0292136123605092b885bf0034033806b23da00bc83582df243e11241a78003057e4604246802f20d61124027831509e7437c261c02b2855123600880b2869f000c00682bf2302442c85891d085bf000c00682bf230201ac8f6865300ce442c017906b009e195431882df23a21a3c21e933a85bf18c40068003057e460403591ed005e41ac02793090e1a1ce490390e7245d0afe034913a8567) (ReplayFast.packedGroup 6 0x33442218f008c9309ec1c883a3053e16042b794e5092a001423e8c5085870e441d1829f0b0215bc24a8117000a11f4578423b84760a9410982c30c92223c62ac03b1c0d25369558888911f1c4c13d82dd11124aac1018747808e00ec70a4649807638e2161c23b054a084c01394e529920b0c31392ff10d2222c16e87130e4e3eea161c0272992394478a871305ba2224447883527ba01d4004891f016d08ee109839107460a7ca7294c929ae1c4ca6d87471c2a08ec9948ef484775394a6d87470c9238541c883a3053e084ca6b87132992009c11d82c3253a25341238efd18aa20b4655c88b07ee0b8262ad457004e16042bb856f0afa10f403a8051009a41f4766818322a525360138e1504ba3c341a48ecd009a01d430f87130d2a20ac3ec86b3123f11f400242c38c7e199c32d8f011e1a014430f8449058508ee11d8c548e8f189c32494db07220e8c14f821329ca535c38986952992080c434891f0d6611f4714864907220e8c14f821329ca535c34a94c90e26189c1018869123e1acc23e888b10da0b741568f2f0426009c2c08577094a10843a3843d08aa235c7d94747a7ba454c0c186df80ea013476f4649a9b60e441d1829f04265394a6b8713299215bc2bb85810afa25340138e511c0e189c97f886524aa532c3248e55009e2112324c6950e263944313802725fe4aac489886528f25374736865b048e4a7472e8e5103e2005c1c8839f008a18bc725831f0c360c043a389e51956243432486df1cf61e1c65e54dd8c8219cc21e844908a23984734804525f6454c2108e4b1c9e13e4195946b809a51aaa65c39107460a7ca658c5504763952a6dc03b04250abe15782dca9af532473a85810ade011476184951f7611f40dc81c3170108ee11d865b0e7d532e1568c4aa6530ab4326804f05ba4ca41124afd8a260d7a109c1bd037e4ae4109839107460a7c0de8399037e535ca6e94cb15fa0b22a65d4c9037a06fca6594db29be3fac1568afd1e75537ea6594e1037a06fc23e8fbb055a2bf479754dba99606f40df8e75055a2bf472a54c9a9b6532473854db84ee09ec7884e979d2e0abc1558f3e9d2f16042bb856f0afa3a0c1568e96a9af0e441d1829f0b0215bc7b194d71cb1084e1c883a3053e16042b782131ec63964a7294d7892a3be413f94e108fa3d5a109c1bd037e4ae41cc839107460a7ca6b8213058e537c0de81bf29ce536c01254e79caa392472882ab04f2532aa6dd4df04f60e441d1829f0426535c4ea860d0b0215dca6d84a68427537c1c883a3053e535c2c0856f092a12840de81bf042609eca70847d25723cbc7c88025000a194c02e860d0406105c4328811887a2042109c1bd037e06ec732872729ca394413c80250c321834309861713aa27f420b86fb0426025c08754e5837a06fc95c54e3a67201e2a70c1bd037e27c401254df87220e8c14f94d7037a06fc7388f3b004a07d43068f1104ee2754a6d8f9d0ca639c40fa8f1104ee2754018860d29ba105c21e896d26ae025c71a54dd8b0215bc24a54db8b0215bca6c8495082d536622b845504ad535e0de81bf15f953563229356a9a7014403c54d1a556533e4898670a99b191416154cb837a06fc4f08024a99309e472849078b4a0f1448354a189f65284a1154c784560dcc12d54c582aa0dd40d642138d0e095c0fa80250426186a35fc6b70d7e186aa61c1f903ee0b1aa60d287007a51a20c5c18503160092a5fc269059952f635e86b50c3552ee3b2876b0c3506361f385cb031a4b82a5cc6110c0e1dd2a5bc3e702f6076aa58c5cb02fa0772563c5cb02fa4b820c4c3e70312076a2bcc639229210641bdc0d503a50a262bc85730a4d0a16144837b05092ac655881e7158d52be1f7880aa95708ac165548f81f210dc25452858f3e1fd4a474c1d87961f0204ecc1d013a4a129f7c5ad27dd51a62d69468a953053419254a58ace15ac9ef545f875e0b4ca2f54a381260472a4ac63b043951de2d69476a9270dcc11782528ac7158c26c42cf8e120b2e1678397059552460a78f04a84f0f0ca13546781fe1bec16649098b1246dc484545f84c20a1a975c0ab0229027604e8d82a5a313443a883609b6f1ffc66cc6f92909027659d8c1d25d602746e392d1183a02746db85a107aa170ca3a94970bce15346e28cd928be37026dbc5a1242a520c1fb83fb07ea371c2e19475292e179c297854d1a7a335c6dd8dc51b8236dc3548591098a1d743d8894f12a2237443f84db02620c04a3381cca91f4dbc3d8543b8f1e50eaa20cd3d06d23592817c6d5237d08f6115823d0591027604e8dbb067f151c9ba409d983a2cec19f902f1b6e053c2a6809ca05f13e4a418d3d0b7a0f540db84c5205e1dec3bf8d65288236d40679287111a45546e2838d07161fac2c893c306be25240af819310b60764a45c0e50229510652d94831a7a16849ba852f2882371494394690176031c09f8197004a0d841178c8aa883163c2de87a10b4206dc3f5875d278625244a7924511ea2374a1b846909b61b6c09885c1094a48ec255838d071601aca20502f94b6520c69e85a1205e3714943946926ea033c05d80c7027e36d4012852f0b1e13143d0948b0f9a52363f293b4a917256c4ae88ab104211a4281841d291540be3f58591205e4f0a04ec33f013a06c2a45c5c101f2129aa44c3e90f31)) (q (ReplayFast.packedGroup 6 0x9dc9a4831d11ae21a443692ab0012014441b93dd122602dc33b84770e1a1cb4369888f0d2e3e824b5c96b0cc219747a3496ba006199479f488f9cca3eec99384a11d19206e33b868d8e5a38a213ec69722f5084e1098f5f04fa1a347a7881b1c3a1144a2b882b27ba4aac48c81bd037e4ae47018ef9004a188c0fb86750c8e3c9240dc2131ebe09f4346899b103607d40fb8ef91e4a0954311864713b619d4488946108ae3d4a40dc81b04263d7c13e899b0819206e0de81bf01220092346c27d04263d7c72c81bd037e06ec346899b013a206c0cf80991d52070c01281b9132d206e109868d037a06fc01281f503ee095c08e896a8f3710ac04e468d84fa14bc1098f5f039215dc2be9499111e3c943cd8f6f1036149c346843d088a454c7a9468da9321a349ca481b9ede066470e845128f6515a3cdd4990376206c70e845128ae20ac95586350f36102c04e499b88963d5a447c88f08a200ec70e488f8c8e526433a868d92324f7401d888e84fb084c7af827d0d1a00ec70e844f1ead1a3613e803b04263d7c13e94990d1a009c7ad8e1d1336505c03c54998c46011c77c541790564aaca3d8f6f282e1e6e0138047008a3be4754820505ea0c1c3cd8f6aa82f4aac01380471df2505c102547ba7ba24649cac6430ce9380e02380451df24bb4754499b80a2013c0268f531e4a4bec76a468d8c6a072213ec27d1eb50aee0de81bf272909f61098f5f1c0639640e481bd036606fc01281f503ee183477c8f250062188c323868d133619cc489891112324aac92a93dd25fe081413e8275282e4df498a84531c3a3d4c5ec93270575505e27684eb1d520c1c7b5499b83ea3be43068391073e10f420c84ed09d63aa4193899b1ed51a360e482131ebe06fc0de80250c1a185c1c883a303ea0a6477c8f57073e1c3439486d11ee61ed47b5868d087a10642768ea9064e266e1838a248d1b3d5c7af871703ea3be40fb8f251cb200c470181b30d1a387412b804f12d601e408b80e5069d1a360dd84610139084e0de81bf0d1a00941098f5b0d1a07243158e5903ea3be41c881b9073e4ff422f8ea9083213ac7b58327060e070c4cd42139cb207d477c803103ee1a349de81c9042651ec21e94d908c63d4c70e805128c2505aa3dc62b0d123d5c29785770ade1cec7b985e50bae2a1a4e1c9c303ca2912109c52f0426387434693bd28f551860fb8f2500ba194c0de81bb24aa4c0442384271daa13e40c8832b0ef9084e72c81f51df200c40fb8f250d1a4ef40e4804f042610f403c8829260211544268f52a77b06f40df94609dfb16042bb86550cb21292659c60f0dad1a3601381c90c5639641d183910aee0e641cf80470076011414c8ef91c3a3aa4346845f19663d5c77e8f25277a1a2439d87e10d1e091c7a7831f0602526427586d50d864b52a4ccf73072215bc3e08d39285b35443f58d52a77b18ac39a86889dfb3bf47a9915b8ca6110c9ab4efd809e1edc8a692c71daa13e47b7812119ba0cec357816e99673aa470e865b0cb2195c7928f531ede4ef476a819d1ede3c947548ef907220e641cf8f4f063e094c1ae8301190f0cd46314c55837a0e641cf81bb032206741ae468d98aa1a3203dc4fb00f5315601d8e1d0c5610f420484551ea62f64a168f668d1b00ec70e8f5b1eae113420642139eb618ac2bb856f0d1a1cec7b985e51eae175c2268c868393084c0e48f631cb231540238ef904fe00ec70e8027040621a4436883727ba32cc7af8f5708fa113c05b800900f132ce023804508be39647b18ef904fe3aa41c883a3053e16042b7839f092a3d5c96a847d09d63dac19383071965315601d8e1d1eb631542268f56997b219c03a4c55807638740238ef901da080a447d4571c3910360dd809c839307241c883a3053e084c7388027008e00ec02294c91e2238d475f840d18aa32f47e48cdd1dd2223c7eb945700ea11240278f9d25f63cea447c02719ba3ba43db888f1f3933760268074997b515c2268fb698ab39c441588292556495498092ff2692212c2f8861d0c523f5c7c18fef197a3f2462a8f9d22b6091c79d804f27da211474a84a11fd532f62c0856f09d612542094c5580a2111c1ab8c4f084e3fd41b984f92931103601d8e35008e3c44013840d08163144415882925564c0497f81ff269218a417a8fd71fde115422f8f9d1f920d5c3ba874b1fe9314621e945697030e440dc839f17023374628813719660dd418f491f813e02da0e4c39107460a7c10981c918aa09ec2c0856f00760b0e24a8e29047711f448f41c9837a06fc95c82c31dfa398411d8213004e39443138cbd10da4f7425081c91c913bf616182131dfa110c7324efd804e014403c882b255653947288627197b532497f8e508c930144391861f08925332161c2c30476084c0138649197a11f47d98f91008e0014671d34910da4f7425081c91d1932f62c0856f092a09ec039839107460a7c48f4b37889e12847cc46498b0215bc24a82c304f601cc109839107460a7c324891f823a2bc2324c05108fa3ecc023872326620012161c23b0426009c1618627166e21b49ee8649111f014403a46498c4e2cdc43693dd10d220dc13d802700ea002402580b708fa3a342508f90858708ec0de81bf0c924ae413d807307220e8c14f85810ade247c24a800505861c9c67186870942) (q (ReplayFast.packedGroup 6 0x16042bb84a507220e8c0fe82991c0e084c13b81c9001202dc09a862b037a06fc34b87350caa529c3688689080e117c2048e2d004a27f44f9872f09aa39143da8e3c8dc318ac3e4416f8392084c00480b7026a18ac0b7843d08861b847d087c98e6a4bd2370c5810aee4e6a0b7c213001202dc09a816f1cc206f40df86e125723942370c051039218ac10983a3072207f4016829900f220a4416930111aa1ba473a8735294e0a8c4268e5482df05bc10986e107220e8c0fe8299016e205ca708cd1008a102c5c087c91d5d205e1c883a303fa0a640de81bf102e009408e896c902f0e441d181fd0532084c01480b703720114204841116fe334c3e48eaf026e515c43381fe8f9300a402880b88dc3084c00480b7026a07242c083a3072215dc2b7857d29ca0a6483e8051005218ac5ec80791e2a20a439a94a726021b82374c71d097905bea2b88292602084c13b82710392002405b81350c5605bc5ec94e51e2a1cd4a5386e18546213477a42a38caa06f40df81f7004a1024344423fa94e12920b7c277037a06fc95c8f00826b39b47188fb31f3201442218029037a06fc95c8f0d017350bc45440b78012084c0e483a3037a0e440df80b703ee0094013816f1cda38c47d981351fb61c7431a92b9008a0a647868ebb04ee02e423b82a30dc23f14a2b882b105a4aac445884b05ba3dfc152842106560d241a58ee51fc613fc11f46e188a6454c2a18412854711dc0df81bd03ee00940228ebb25723c341c8839f087a1134258915308263f14275853f1fbe0c9c1838cb4817339b40df81bd25723c3413b81f7004a011475d8fb3004e0a8c2268fc525f63b9405c8cdc854739b40df81bd25723c3413b81f7004a011475d802728ae02e64158835038602e209ac1c90d2e00240b78e6d037e06f405b81f7004a199c10983a3072215bc31a92b922f60a6478681f104ee04d436986d70e6e4b747f38fb30aee15bc1cf857d0eae4b9420984531f8a17942eb8cea826b011475d8e311cda009c0dc84770822128408b8e9115e62aac4b7804b013e247c09a881682df072456a8455081a084c0e480b707220e8c0df81bd25720a64151845522a613e40fb8025008a009c33386e11cca3944725844d1cd24b1c3db8e7b1c9e01340908cdd108620a473c947927aa05bc12383371cb91b862bb858108aa12ac8a981bf037a07dc01280452572009c1c8839f0dc2001475a82770dd217d418f8f7906022bac07f818308411ba676f8cdd10564aac4259463048e3de2370c45522a606fc0de81f7004a011422686e10842305c12386e90e8f060c0d646e987320e7c96387b706bd1b860df81bd257203fc3708b291e291b861528455037e06f40fb8025008a4ae431580270cce06e42bb83990e3a2bdc13b8f091d424b1c3db87e31e3a3b3402681210dc21f24790873b0d111b864ca85fb157a264449380ad103d0a8e0df81bd03ee009402292b9004e381c7148e390e8e1c7413b94631c1e0e441cf82471c420c7c425830110d232dc445873b05c20fe472240b7842606f40df80b71c0e38a470c8cdb1c720ab4326871d25723854018827705ba222444392ab12420a8c97f413380f24ce442240b7816e395410981bd037e4ae466d87630be639d205bc213016e19640e4862b037a06fc0148133087a4ae43708f2f1dea113413b8f3327fa1edc7528ed1009a3374421882b1e864aac37484eb03fe104c17a86c30da91b8609980b719b600a402786e11f7611347e692c70f6e01d48018eeb1052194419d8b1699b702dc56a81c88dc30e8c0df85810aee0e640dd86db05923aa425545f3809e52b44224133842602dc32c81c9074606f41c88577073206fc95c845505322b54099804f009a3cbc79f8ef51da21c7413b86e319aa1f8c7a3873b19b61f247a54133837e06f495c80290c5601e4414882d1242222c46a81331e5e3cfc77a871d04ee22a426082e119aa17cc2f8873b0dc21fc47a54133805201e441688d51052495441592ab037e06f495c81b903e6211478a827703fe27bc4f68b7f004a0114761868902661c3440a80af097a3eea56ac735287d02de0048213074606f41c881bf1cda38c47d98f3719c63f6c95c82991e1a095c13b80b715a9338e02781bd037e1c74156884510e6222c16e827725723c3202bce551e7e3cac02b8e82960f332c5be81e717c92ba65748b0715da0b545964b0785a60b5c57a4ae995d22c1c16c8b008ec700b40148e5086af014499283568dbf090c345400983921b7c34b8009087a084c1d181bd07220e7c2be81bf0c6a4ae414c8ce31c0e3854714827700624d24220844b10d2389471688370cbe128438f8e0b022e144c48f896d08ee186c20986d70ec61d5a671c1bf037a002495c86df0426113c2248e6527c600146718f908dbf06f40df92b90012084c0df81bb0dbe381c71c8e150e3209dc9a4886911160abc16e8e0b054a3aa608e810e8dbf114422784491f5e39949f18fbb000a3e4438c8277269221a4436888b27ba0b741568f2f25f61b7a701c0ad101d266e0289330911f16042bb84a4903701743c04057813e015a05bc4a1022d002610981bd037e002470392b91c2a4d2495589131035002610981c9074606f41c881bf25720a6400492c30cee1cb473240098c6a00240df81bd2572515c9ee89190cee1cb400240098052) (ReplayFast.packedGroup 6 0x12540de81bf0cd64ae495692cd00d60c762a7846683671e6c71a802902c238140d98f11110e3f5c227862311523cec02792e700f20c741a748a982c23a5405580690391221e0b08e950156221c444cf3b00d20022443c8870bff1e6c71a80ab0bfd221e3cd8e35009e00a40dd807910524c0404e880f88aa21347ce479b82c23a54055888682c3058471a80e50b0202ac2bb84a700ca07220b0c0e50b0202ac2bb816125e600220b0c0ab02c217fe2c0856f092a110c2278f9d1fae18bc85180110391058604f804b1e7605847748029264e20a407482ab1ec5058679d804b04424c9c4149301109a3e742ff9255044e0cac0b045ff8c8e19447eb8ff508aa1b8a110c443089e11347ce8fd70f6e3f220b0c829260206f40dd884d1f3a01bc3cd819081d307cca5a9255044a088407485ff02c2203a443c05f039121a62218b3690cf079c604483f8c3e19ca161cc8116ee07945ee4135837206ec16181b9037604d241bcb590fe22cba41ac599077e1ec240fc071182d205e91f8aba8d1b16042bb92fc85870b0c55381e9156d0b0e0f581e515990a8e0f28adc8477110c5ec421387f239fa0efcf3b1dd23e747c18fb70ca6110c99d416f9c3a0e441d1816f053e381c71a827b0b0215bc161416f9c3a05bc0ef8e390e3a38a20efc697042619540b7870d0c5600240ef8e0b00ce38440348e1900d6389400e83a3072215bc15190af049a0a643688689087a24f4720823b25b90a8e0338e1100d238640358e251c420ccc151942884771f4c085870a82df084c00481df1c1601ac71280691c32194c0338e111c0e387402480110aee0e641cf857d0d1a09dc0b78e15049a38841ad8333102e1cd411d8e2d0a4a13f46b648179c3238741d183991c720b2415694871a060fe439d8e448d1b084c00481df1c16019c70880691c3201ac7128e1d009215dc2be82db1c721cd411d8e2d0a4a13f407c8b4a8477084c370843d04750b6e156949b108908ee109800903be382c0338e1100d238640358e251c3a24f48a18e411c72195c39a88fe842700240ef8e0b00d638940348e190ca6019c7088e071c3a00747188213055a38e47148441127a390432e823b0d2e4fcc71e8621130108ee7148e1d1c0e16041d183910ade0a7c71a849504f608ea109ce0b00d23874718821304b6382c10980691c3201240358e250ca60894439888b102e38d443892ab2692385431b801105b609c41ba821c85b7382c0348e19009201ac7128653044a21cc445868d05b9084e0348e19009201ac7128653044a21cc44588171c6a00440dc81bb02de0b6c10980f7157e07945544213837206ec5e981e516dd077e00482131c4a01bc7088e1d00e23864155839901ca0e8c16381de902f09ec39182dc8427039411f416f84e205ba0efc0e50376044c0eb8ac082df09dca128e14826b2ac459540eb8c1a009201bc08f00490026004803703ee02e2046d349267a21a201bc00907460e640df81bb011a03ac01b82c9021e06f40df808b004a02b604989d6806f02340e48213001200dc09a839107460a640ef8817015903ae04681df07220e8c09a8299006e002410981c902de205c0468213001204d41c883a3053206ec0df82a501d6043a0b7c1bb037e0a9408780ad01d705bc0758ef5055a3c52075c27701d505be72a82ad1ce903ae01d816e815b16042bb856f0afa1284730907d1f3209dc9a4872d10d2222c17083fd1f5602e439b89fc811b077c1c883a3026a0a6401b8009042607241cc82c7103e02b474b80eb106a00c413b884b269221a441b888b0c6a00ec05c896d011a025c20b8477123e3a2401d93bd017218d422b89ed107e1c3439b86f70d86280c50082e10fd63a6a425ce9105563cda41fc6970da21c2c4fe872d0e5e0b5c25b88ef1fcd20d677a82ab1d0103ae2c085770e6a50fc25340ad8426207c1cc83a3058e077c1c88135053207242c081b90aee20d44f0899904ee02b47808ef51d02015425580eb107e21dc56a8ef5126e3c3241ac009017306f40df80b8903f00240de81bf01720e641d182c70426395472482ab023225c20efc5810aee1074253841d07220e8c09a8299006e002410981c903be223c40b81bd037e00ec012881f081a20d413b808d012e25b241ac1bf03763c343968095021e1bec4c4481f87220e7c21e8441087e4df47868fc509d613b413b8fdf1d760c9c18389e2902f0724004862b1dfa1cd499b41df883a16042bb8e551ca2077c73684630dc212920efc4411b7a077a11fc581083a4d0a09ac009037a06fc0fa8039004900de09a81bd037e4ae4732800904260e8c1c88299000a09dc01b816f812602360de81bf13aa009201bc1b9006e023475a81c316d904d60de81bf257239940048213074606f41c881bf0532001413b896d017300ec01240b7883a223a004c16f1c5202dc7c88051047e084c7328009026a16042bb84a5094e207ca298f2f102e02e4002481f816e084c004813503920a8e21e86e0847f06f40df92b90ec505be0b784770426002405b8135039216041d181bd072215dc0df92b9053208fa0b7c1bd037e05bc15192b91c29205e12182be8f9303fc08b42a387220e8c0fe829902de381c10982770392002405b81350c5606f40dc81bf0f92383c44787350caa529c15180450d12009420389d502ba0dd412947c9816e)))) (q (q (ReplayFast.packedGroup 6 0x1e441588292556495497f88450be218a47ed89431fbe3a4427584a108cd01fe0748073015a06e40df80ed0cf2009c016849300fd19e6076883101d219e43c0880e8cf303a441886790f0301041104679906203b43c081bd037e4ae40028fbb1eae3cbc31186788f030124038806b1eae1e04797480f9e5e013c7ab84a10f033a34a7189448cf3013c3c040ed81d2010407644bda58619ca076c0e9015a124c418867901d206e40df80e104e212f40768924897b02b40df81b901c20a5413882211df23bd4396804f05b601e478a882924aa251425e4679906203a405681b9037e0004013802d044a0884396849301c209c414a8ef505b6203c33c84bd894212f2418c0e900e602b441888a9004e00b40158493037206fc07082951d4218d4457841b09da119a03fc0e1052a01fa454c8a929aa3e42454c04111524aac03980ad0b0206e42bb856f0afa06fc31a8493115e106c070846709d609c414a892520fa3c6402886450c4201e434c846491831cb44cd48a99056515a418c0ad037206fc7a98051044a01e441592ab1062124c434c04101c120c60568271052a249477c4225837206fc11248158b0206e42bb856f0afa06fc099907c901f06e40df81331e2912f60dc81bf02663a02112c027005a3be4099c493052a0382074c00901d2089403484bd101e04cc72a8f2b17b23cfa099c009044a01a425e80e9101e04cc03380490c8e2054014802b1cb2398472788a91cea392c40d933b0c4239743528e78902b191c004804900f220a492a930d102a0ab49ab8f52902b191c9ab8fa0826700240248f5f1cda3cdc7ed8029026512f6004822500d203a443484bd1f3239b479b87b58052514a25ec0e9044a20544348831015a1a5c004806700d2012400e83910ade1ed43229357268e00a446086351cb2399445488d50e5a197444492dd227212f23dac0e9001201247a98f910e5a1ed2418c00900ce01a402482a501ee23bc7cc8f2b10624c32477c009009210044778e6d1e6e00a4329914e91df00240248073037223bc418930d1e4a3954768872d00522b8c4c38ab9167201e412d8467105220b40d1888b1d4a0b740908e02906320c443b48ef9cca3cbc01494e3261921a64348fb308923e42454ce6d1c9e395473d8449127920563868009044a019c03480e9009201cc0dd87b5102a00a40158e6d1c9e395472584490c8a4cec72e81a308ce027240ac009009203a411280690e1a1ed4454881528a63cda3dacf991cc23e44014844f25690e7e2bb8399073e15f43ab87b50fbd22a6322844926ad222634b87d30e6e1c2a443cc191fbd203e4078449102b110c7d9480f9f32113c7c8422581d2445209ac64d108a089415a8e8481d301cc004807100d601bc0248117101e04d40748e91089e3a32074c815089e3b7c7328f2f0052027c15580e8902b39b47728f37109600a404f80e981d220a466e40e79d1a3b7c7328f2f28ae00a404f82ab01cd04d62bb856f0376027422985e70269203e1cc800900d60e8c03882c700de00740568f251d0a3d7c72c8ed51eae191c014844f22a24c9c7b3882927ba1a5c32f925512324f947b793f31ed61884339870d0e521c2c3e98f728f373cbc1558e8c80af015c7924425807e10922ffc33b0a2313fc6b74427830606aa212c637052a08621a7c111001105860088035001103ae0de81bf01d502b60568fb681cf03a441440d98ca24462057d25725fd02b62c0857702c2129c1a780af1ce201040b08e9501ce0e8c0de8391073206fc11080651e76009414d8f63058e036415580ac869f058407380af1ce20e8c1c8829b02360362110c1bd037e07dc038802484370d2c21241df853603620e4d33325fd05867b180e71e2202bc73883a3037a0e440df829b01b2044471a802d02c201ac0e4802503ee3cec25085f31fd5072605780411ce105860578e71037a06fc7ce81611e7607dc0348041004905860578e710746039c1c8829b02c203660dc81bf008203620b0c0e71e2202bc73881111c6a00b48ad40e7837a06fc95c80e71dd2077c7b140e7839216042bb84a71ec6017c71a81611e7607247ce80e7037624f47fa9457013a058479d81c91f3a039c8a18feb0cba194c024882927ba49549808919044e109c407832b09f23f5c954872d0ce618847f741df83923e7407381611e76019c94f8e94839301bc774806b1d2a019471a804901ce058479d83a3073206ec0e48f63058e0aac5e98c5b086631740b4851083933a5477480e702c23cec0578e71007e07247eb864726763e0c7b182ab128a1cb4439887711164f7416e807904e200ac45e83151d7d07267748e951e760e8c1cc839f08aa09347b182c71f060d6c155833319f9039e0b08f3b29ca01240e48e350886113c22682211f3a3f5c7e48ee900d64ff474a8ebf0056077c1268cdd01ce3e0a0efc63121e10726a72843d015e39c401f8391073e01947ce8441087e3f5c7e4824f0c624ff49f8821b0367069419141618b0215dc97c80af1ce200fc0fa81bd037e0092057c0ab02c23a542ff80af1111059632c868a815f06cc3cd8e3502c23a54055834f1fae0724014804f00f220a498092551056087c0f985810ade02ac24a81b9037601ac0338f9d1dd2077c20086530efa109c126816902ca2f6c5ae80af10290d3e3cd81b302c23a542c0856f0156) (q (ReplayFast.packedGroup 6 0x78a187c637068504961878124844318e411047cb808e49723cdc5ad18391e0623188388ec701c48a9474f808e22f2397c3ed0e0a08b494146e98b8a15342f446e583a2530406e46e187c61f32366c22b272d1aee2dc90bc8af3104c2d5857883c70fac08681e28d1b198c28c843a8cf30f1c42045f1819a509a2f2c80d1975175e06794908ac339ac7348582867349143e787cb0ac20ce432745818786073a2bbc0fd022914e623585a90d9a125222ec5cf01fa492a22dc53124e110be1f288a0881b17441f787de873f1bdc0714381a49602721a7c34f09550dfe022881d26f90d5e2d581d0869f4e2403584a4868f4e0c7e14343807e0a5410e43418916123c2c142bb8c6609f215ac34307020d0211fc37f06fa23da112c02d0c4642aa092c1250e9d088602290f28427126c2e3845d0c5e4fd441c85a3098e12b20b7c5a308d62ab20b0c84728261b9209ec5130f2d027e03786e3013d04d6183820481cf0174278409f8a2a315203fc1e51b0d015e056805700fe05bc073809f28b2389204fc09f047d039e03f805701ce05bc056813508ce22ba09ac05700fe38a47188e1d0e5a027c705816f015a06e40df813504423864155893710e6124c44580e104e20b7209ac04102dd027e02b807f013e01ac71280e71c5a019c70884fd00d2386432985770afa14940248e1d015a15bc714843f2286227c49e8e39118e390435d865d15de0a9444485e51c8a175c6f2409f81ce015c03f8e2d02de15dc2b78e290bce17640de81b9037e06ec0208133004901fe03f809f016f017c1a7409f815a027c346843d0269027e03f8095081901fe0b080ad00fe0024249936080ff022407383a30aee0e642be809f00120194031805f00c20b1c292807f027a084c7af8f531daa3d6c05b8ac48427039c04f80090732018c1d1805f058e04f403f8065109602dc0438ade816f02dc220844b1f2904f60438ad680ff027c00480ad0dc2019403f40e7827a039c032845b013e00220b1c0d10d9d04f6073845300ae027c0b740e780ae02b4073813d115e05ba09ec0e7015a16042bb931b026b22bc00440e788c2039a074c05d01d1039e02b80ad02de18d402084930a9e106a05bc79b1ead01fe2c0857700be12ba02bc0ad00fe015c21e86e1111e01fc05685810aee02dc004806b01ce12aa05bc057087a027e45780ac80af16042bb813d094a04f4056807f016e015c32d81f7068e18ac34b87350926186c11286ce80af015c09e80b7068e02b404f81fd1029027e09e80571e56013c04f80b7068e02b403f862b1e0200b403c882924aa21147d086970e6a195445784930d9e089430d8f91068e02b403f862b037215dc0dd84930836117c2a581351f2904f63c080b6826b1764099c9c31349039e32c862b0e6a10bc34440b782660d1c04f80570012039c05b8049003a02b403f862b1cc200a403c882924aa44540348f2b108a3e8434b87350caa1b3c09a861a82670d1c04f80570012039c05b80ad00fe18ac85140e780923e44110806f00d6039a05bc4770012027c1a380ad00fe01cc1d18399026602dc110806b058e045c5818ad51d2d02de004804900ae027c03f80ad1cc21b840148079105a235405b413388ee00240248057013e01fc056845508be39847ca802900f220a4416925511aa02dc32a911500d2019c7958edb02663eac33c94391f4d04ce397813c816f1ba47d04057813e0d1c03f80ad037a06e420e8051016e00a4015813300121d8c7258e6527fa0d547348e5d28ae20a4416882f2602235495d94231cf6195c02b92cd02ba11dc17a86e91cea19e4109836e80af01fc09980b7005200ac72593fd1cd20144a2b88292602508c73d8657105e4a9492a80ad1cca002420e809f09a614e429e84fd0bae393c73f806700da19e402b4133815a01fc1a380b7005a18ac0998005115e117c2498f090836134c2ec9457183620ba099c0ad068e06e40df8132816f02dc0b180ad00fe18ac34b873527020d1c0b180ad00fe014403c882b25561074112862b037206fca2993570be20ad424980e0856b02b434b8271052a4bfc8bd8ef4844b195439a86970c320aec09ac1350d2e0e442b7839f0fa64b720b1c00900fe1074206911500ce01a4028807910524c04028945308463b4427e845f1e65015e20e80571d2e2bba09ac5810aee0ad4385409f82c601fc22f8f57015a027c7a9813500a201fc31583910ade3d6c11280091cb200740148bd900f20d5c7b3882d1ede1a5c39a865511aa19e47b992dd0bae1b3c23b84ba8cf316042bb8889056b042c2534225815a0d1c04f8f53026a01440dc81bf044a124c0708271052a3be403c882b255650bc97f4163813e3d4c206813588863d5a04fc09f087a19e40358e85068e0884792804f00fe02b43708f67026a0ad443993c728b24cac72c409f8cf201ac7428347044201bc76a8f25009e07cc03981bb0f023964a2b8029013e20ac08b8437085e2cd4564897902c51e0603f9459015919e603f80ad28b200221a3c01100820022074c653252501fe05680e900fe10f445740ed83ea00fc012407f80fe03a47af80ad037a06e40df86350082124c457841b01c209c414a8f0d005a03b479b81f7044200947cc804900d201b403c8e911dca20ac41492ab26024bfc1a3893b0c523f6c7f1896b110d03b60168073009e) (ReplayFast.packedGroup 6 0x18ec3b8412982520ea272ec3ef03721e941e5927d1cb93e8606983538296072a094c35302513e762e487e09497292c2c14f9984aa094c04c86889f2b0e2c3e04f918b925212094c1291f21083e1ba820f011e094a7c8c75305e53e0e1db859321513dae2d5814b1ed53a460ba8e909eff494c35d4f7987660da44448855a4ce4c1a3d6c16911610be60da885505f2071213ac3b504ea0c0c17b87ac9ee74a5c5f44f6f81564a1a185c3ad06153dae06a81cc9ecf0ecc3d84e69821239a40124dd18cc64c426e6c261076a20623d9c3b90f650bfe945881905fe0a0a670c9290d2e3c82571cae31ba233b43558df095c733843538ae299c33734674480f8b9e06e493e85ab101e11ac9398ce09ec70f241d44f5f841a0a727adc20d04a93d5e37b89a49ea718dc367430da8560c348c74f4f8042007408743d987b242da7a5c78f27f13c766d18f1d1aed3d1e177835c86130b9418446038ace180a7a1c22b07ca4a0a79fc3eb021a530a178c7a705e20ea279dc01f002a036a79bc42b08cd3cce1dc89809e5f1d6c3024f2b83ea07dc12a4f25806a036a790c6070e153c761b48d489e330f441eb8d7a9e2b196430d4f118ff60e7a17cc30105f244dc1404855876a2152786c2fd05013a4617686cc85830b047484855909e2154327887f070f0e1c17b828091630f743bf93710d751eb645889550f593c2617683a89e03060c2e393f89dfb04dca2d4ef58cb62b4a775c599026e43da56ec26315ba1c2494140b3808e02ca774c62d0ee13b9601f803d063d3b7e6bb8df70efe3792257c709095d3b6e1d782828e0b1bfc3824ed5875e0a1a768c5a9121d316e1078c5a9d9b0f0c0b54219843200e418f416b829a05aca134dcd8d5a3732761c46b25313afea2182ca9d77185430787989d6b19943cc4eaf83f207dc1644ea9a7621eb2752c5c90fc5086618f8e8504313a8631b86d0845b08b41654e658c1e1b4228cce6500da0b1a257c519095d2afe3d38abe9ccb39941664e9b9386368a74bc5a3256d26462e68991069e15ac2398ac89d2b16a4361890e9d23029c9974e8d9d1a37d272ec5ad27de397434b80e286f716ac1e1837a9d1b37dc3f58da29d13133c2c14cd18786055c6684ce18b9e33820b5ce8502d60c7a742c31f0c760c8a4c8c5cd0dee2642741c3bd050e4ec43d94e818b521b0c3e24e7f8fca0e7a441c63712510ae61f08883057139ee13082809cf301049d34e6d9cda368a73ac6630f2939c62e7925a8e7b18cc316873c88db1bac2364e6d8d6e37da71ec6551c7939ae2d6946906321f12734c17903d939963839465058d39860bf93ca9cbb1034071865d25b9396614a81d2861b1c3c8c5428d87820c34146478d8b9a1f843ef86fd0f1939562b980c1254d394608481ec95bb1c24273866515b9393e173835a851b0a341d44e4b8782055c06981ca9c93252492286ba9c831dbc1904e3d8cae1f8a71cc42b1c6b171c2524e318ede0c9a716c95b0d7538a632b87949c4b13442c14cdb8b9e4b8466d924a856b226c15a4e21859a0b1c3308e1d80c6519270cc43d0ce9385612e825500c64dfa708c5b91241085636082149c1f1bdc3a14e0b873e30ea0adc5a702b533f62e383e90f1e33f223ec59508fa1ec2703c5ab121d270e4e18df49c0b0ba4091831e9c070ecc3d74cfd8dee1f8a671c3b1075e2e12670c10924951ade3f78dee88db1adc2364cdd84120a7266dc1730211334e363829c99a3083c18f4cb78dee2dfa15bc0e5056d31762e6947098b7054418f47c38d861f0a62ac5cd0dee0d3a60ec19d25c1306e0c084330a512c5e37c8b1698331be40714c17846a4a0a604c17d06850ce62b3938a85730ce415c400b82f2002a601c05f01352f6e354826105052f6601f80dc970305cc971410982124e7a5bfc5cd0fc12dde2a184c7276d2dbe4a587b0914b042c45241078a5e06ba080c10702010dee0ab837a96db21fc42a4b4ba71200449c24b378ba2496a59ac76f06452ca60a2815700492c5e0dc85cd08d616ac28c84a496070f4c1ea8bf095af0e741c783a315ad2bbe1ce838f06410406080802495d70504012475785d61d5a571c6a919c12646235834e8f1b1e344c84add85922b4c16647518cc61e6228cc7a525ae160c33187510a321e62564d23b1592074256bd27d223a0ea256ac3d507a2300a560c3d315812b4e0349464959300f406e4ac583a248ec01e938495830f446804abf85d60ea255cc60b0c0e1e62555c0410835292e3a8861a940717343ed49f3814e09ba4f1c30d0751270e3fa8dee934b17441f787e282b7056c0e947058e0a186a4c8c7870c35261e43f945e93031a9ca1046f391662202376c6ed0de6186a4b5c3c3247525162e384aa842b0f0410a894384c60a6a377c6ef0dea186a49ec5f12781210e019884282c3194c0b040e78882039a41fc647107d15662ac85629277111ca694927876a4f82278c44109e1119632284648af318e42bc492187c24e7222dc5b308b5247e3109394826b18a409a48fd87d250ea47bc087292523be0158cdc918f11448a248bd80aa4fb2370c5bd0dc11aee1ee86ba91531704a3848a18b82430244fc59d121d223e02e8aee911316449e14887877a4fda425c3c71fe521062d390de9073167c5254831808a2b4a40ec06f25f5205693b92f6901f06e447e43438b9e))) (q (ReplayFast.packedGroup 6 0x93c1208f3904963e0499d843d0dc63f9419a83a107360d747b083a509420b2467dc3f719f54d061278f6104823ce4749c2ad1d263f7299ec63f26554cee01c81f50736026466d809ca6733cc402e8f92a66f179c9c153338cbe4caa426c84d1ea94cc67b487171eb14cbe38b8f550cbe3da2995c7a90f4e07d431e861a9d270aac2508e92845308a43dd8ff0a5ff19143238f2ca0f74b3c9ad8fbc96ab09e497f4b4384f241ea59fc0630072090404d494d929a0b82214c42916aa1ab459f44298d561aa45a1405b80b6140421453278b3a4ed2992d2e101394ac623592b0a6371c7416d531186020c0c870530d865649543be530b805201e297ec02d00f14bee0278078a5f3194c9a051cd800a4734865c3072195472e8e583fb241120561d682d90d52205297bc58d15754bd616c83fea5e71b0c3fd87bca5cf0da41ff47698e06173425246c98d921da43e24fdf8f4209849b989209cb322243ae93d0851b06e4146856d1cb11ade3f886b6927700b449d43db87b63f7a748c3731d212e060a18b808dd3166c3744135806604d296ec3a300ae1a841c8829ea5af00b4002528587664a1293fc3c724fd31d60af8c74a56f190498548f180ba23c2954c3dd19f50bc60de82f0a53f10d446b529981fa046a949c515231d44660fb9118a5030c848a4831e982b0c8c1c5835e97ff2ffc35d8c1496df0ecc5b75271803200440704aaf82822aba934c1eb182530de2da85b70b6630da931c639083549762758322a4af4fa457652538ec612a291fd0510d1d48f62ba857f095547ce2e38524a31f01bc21d518b8cce186a555c041082d124e2498aaa84db09b434f5175916e0ffa72cc3c1062a39628b9c6070875456e1ca924aa2a70e541c58320a2a3013c85f513783ea44da8a2c5ad0f8944e627d812a91af15d42bf84a482b70f0c0ad4767889e235a0a4c4cb02910bae1758766a26f07e414d511d8d42015a557c4cf155d446633386bea12309e413b9090a1e74ab420992d90c720c92372c5ad250e028437250f18c5a18c419050b9a1721052875c62f0831437e1ee8344a18f1dfc6cd4345a69e0d12862c1eb15752ebe2c685890b0e2eba860c37504b942f619a8c78a1730f0c0ab8041039541460fa905092e325c4169896ca16f3aec55c86d69dcb3b9407050af812a046a855c0cb00490ba62359463094905261748148955f0ba45574cb38c0e32ca854c1e703d22e9a451c78b09cd1d9e3b388a2a107393c4db81e713392ac604b811a823f2ac408f8fcd206d2bae01e8aeaa0a307dc1294b9f9c82304a5b1d1d723e61124828486796c6219c5cf4b6383d207ac5b14b5da00607a40f58b5ca0730f0487550379c9e400e60981e7174d393e0f48e4183d62da2718c63508252aae31a8aaa864f0e541c5832698ff0ba4193478787d21e1c7a34b8987620ebc1d98b8893c7019401c809a86230c444f14c558f4a0b9c85c4bd382a205040844bd1a006366a308c43b0c2213425a5c14102a22292594c2e9028204ba56ed2cd064d2ac608f8aa7957621060f58b2e901f019c0348e4e8ea32ac40f581e9154d047e1e18841023d18562588908823f1bdc2e6811f095615ac93242158c22181c3b7413983ea07ec09c411f823e2f4c3fd861503721e9410a46158786203c08f861524c615ac62a94268c2b392c1e180cd01f203cc0e5814516524d740fa8298842b0fb456e9269042a08249e7837529510d5e6198531185d047e5e9880f07861fec37b85cd0c2a0e541f68b4b023e05ae0678356827318643068e40823f03cc07c83c303820bd40a6942724c64f6406385690ad61294210908302d61d44012812f033a05dc09c85d9023e2f448018c7e823f431481b811f22e504e609c8c8317a307a45e8475183ea18643068e3082730f0c931856b284e4f640a681c105ea1d4486391752072047e0278415005610f471c8077032220ac08f8138a1070dd40d8825b0f6e069a5a5d1590c2a0fb44078b4a97b30cec6024991a10609fc893461597a60f0c0dc86f70b9a1e9493e87e30c2a26423a8c14d284e4f640d44615878603fc07c80f30c2a2ca44b581cb0ad215ac0638751094a00943718c30962f07a456849918dee17343f183c30f4a06e493e8bd313222c5c085810517b2173437b8bd307861e940dc927d0fc6264458b810b020a42a41e18ac90ad6129459486630dc6072c3cc80dd006a144c0d450a987862b242b5875117b30bac3a58b29064e2f640e54991901e26425a5cb4b284d26461e186f71322509a30ac3c3037218544f98abea147364429b8d828ea338e43a884a49b97162c2c485871b95400e2988d9097a70f0c42083e90ff61bdc2e68bd30fc53fd62b4812e97a70b9c1e1814d06e23a125e8cbd305a62f42742c3230e962cd67428b349fe716cc281480f966e48dc08183c30f4a0fbc40785cd252e1bdc0dc927d1f9a3fcc7258cda9fe70fbc97089a507861e940dc927d159205f491e8ab904de2afc30d866326f13fbe2d3884a9fd703f4a584fdf8b7605a40ec487da7fe21f44904fdb8126046a7ebc3d30b7a1fbc3d082d9075a0984490895b12c64a2c6e688b91db60bdc1ff43e787ce11727e6c0fd246d0a1635580b10509020e04193509f93248494089809f8b4a043d84fbb85ca37327dbc17f04660d827d7c1cf0ee93eae2d692dc9f4f) (q (ReplayFast.packedGroup 6 0x1e9c3d1887309e34cac18a862119f63db4227935a862b0c5422786730e5a4cba18acf591f26197c9628fbc800f013c2fd8007089e1124126cf59126e21147de8f9309423a3a0f9c7a70f4621ca003c5fb00b61ea42bf87a7074e15d42b687a303ea18f4126800703e637447b8891f10e63db20f9c007009e3d544918f6d0e5618f43d387a3062e1ddc27a84eb1d56231c7ae4007a656013c4889301000e3da432f81e11ea9001e7ac871712324f7448987d90c7a013c32381f30f5215fc1d385750ada07d418a874f04e201e400380290056396c755830f1eca187c34a84f10d6618147aa84771ba208847b887491ed90c5618a891d1d55093602785fb0c8e016c1268845161e3ef4396883f062e0c548008ec50c4200ac58dc6730d331a6497d483f809e211431e8647044e0cac3d4857f074e15d42b687a503ea20fc8028dd11f46515c462c829260251b497c483f809e211449b8e9926561e9c3d1877b27ca19a4776806b107e39dc98593dd1232247c462483f809e0c3c0508fed257220fc09189191d8a4f7448e4b0f8bf6013c02d93452656197432f89370f4e1e8c7458fa927ca3b7458793dd1232247c4398fa4961f019c027930b00f2398c01580a1161e3ac2462cfa7200121ce18b8fa68bf7231402d824d024238cc79c804f1ec21e9c3d28fb5166a17ec7ee84a11f3650a4a29832b005200ac4968e6f1d7a3f94050833b16363b9a2fdc7a30f4a193415688450e3a521c43988d5296613042fd85d30fe2201c7f44b358afe15d491e9333094d231602d824d024238cc46282bd857a3e6a462d32b00b6093479c81211c663d8433f865f0e9e3f7418a8ebd005617ca3adc71305b519fe995865f1fba09c40278f6105b61c747da42bd88863ed202dc05b0242096a02dcd2d057a016c2ba839b074215ec0fa86311ae64cac33e86570cfe19541ae875b1c9a148c46287a707261e8c1d08543032e2cd2726c24b0f461e946b28dc51b8e37046dd87e70efe4032462d4411b051d6e1d0839b06ba07d43188d7315c21d6c4628fa88eb70e841cd835d0726111c221824b1f8639349fe84eb06463a7c3ad8f271d4e3a4c7a24e9f9ee23b248048e9387f20c1469c4e4d9fa61d6c79a4d2d9a5a0af40908e332656386c70f83a507360e8432b865506ba390c16493491c75194e28b87928987194c02e87a70f4a1e4c26187949ae71ea43d38f149ae3128471d4d6d805200ac72649598c7a1e9c3d188f08e1f4cac31e87a90afe0e9c2ba856d03ea374432f8959200a1c3c0014959a656197c6b68fed1e82187c0278959087a11445708857165613ac7628239200135b638787171f711c6e32c825a857b4cac3d28d2d1f0219f432b86551ea23e347c3824b1f1e1c6c15e4d2d824219ac12d4935a4ba2b82478c4eb0edd215e7cb93331f9d128e289879c80b70e841cd835b02420e942ba857b04b60904995863f0cfa195432c82c90a5a016c7c68f491ee23bc48028333268d016e251839b07420d6c42b805b118b0e941cd82c91eaa3cb49a48fa280b70e941cd82c90f4a016c7698f41066e14046828d730dba35b202dd355066a21dc462805b1dda34141568ed690af0e941cd82c907420d6c7a88f291db23ddc7c3833b0a024d723adc3350f461e946ae8d7f0fd63602300c33506763b62125c7a30f4a2012120c7a70f4a38a2090c7a707361e941d0824104964cec749835b024239d430083a107360d6c2ba87a50af614943cb4601887a2b841d0839b06b61e942a187968a2313bc3b741219d26215c99d843d0496090493785110aea15ec2968ae127d6134c27681211f1a3d247788ec928324022090c39307420c8c97f839b06b618047948ed91eee3ab47c5812111e1180697f86011da63cb47538f45066e14041828d2c8c030cd43008eef1d3e3b7431083050e9224d43be4601a16621d447c86010a023e94a0c8eb08c030cd43d186011ae234b43c1875b1d8d14462ba857b0a5a0e841cd835b26863e5c7bb8f2d1dba3ea41998510a4df09041258e9310ae4cec21e85750af6019495b85270e3e49ba9aec2ad19fd49be1d2839b05920e841ad926f08963cd47ae8f7d1fa64d247e752b780ca3a4c99d843d049600e41d2857f072615d41cd856d074215ec0fa92e10c7a4fd420b93eb16560c8c097923b043a009406292a701e6153455b526f9dc23d64798926f1ef52cae31e8830959b2cbc0f28aba956f1d445668b2b03ca2ada749c19b0482092c99d843d1d261b8c42b932b0c7e197c9ae8f351eba3df47e98fcf066a1c64156822310e64954a598911256d4d761208e932656197c99d843d04961b8c42b844b269f0e941cd82c907420d747e08f591e623dec7de9349866a4d1e1568d049d27215c99d819b1d264d0e222934188823ec2749cf9708963e4a67dc6211f7d215e1258241049e1e947c08f391ec233ec7cd805d0ca63a4c19583351fca4cac32e8fdd108a21dc46288570f2d3a4e7b08f811d260fdc6ae4e939e720e941cd83a106ba4cac32e82c91fba3d841568f8107ee343a67dc24f1ec2090479c824b26823a4c79c8f811dce0ccc1d0839b06b60e949a184a1059233ea9a1cf391f023b9c19983a107360d6c1d29346a683093c1208f3904963e0499d843d074a0e6c1d086e31fca0d7419a934126864d1e1638cfb9ec233ec7c05343a682) (ReplayFast.packedGroup 6 0x314003872b018a18f400387cb00721ea43d381f522863fb47ee867b255a1b1c6444669883a2c3c719410f8072043c3348e1f1c36450c71d46698cd610749958669018a001c01c87a500a2247c4628079005224bc21288991ec92316414930d118924be72d91431ced247e06280070e573cf47a084250476395a087c66b018a4cac00380390cba043c028872b1e7a109421692b48e570144995865d018a21cc02880390e564bea439c66b0c7a00e4003802b085a10940018ec1217e0af47c2472b80721caa216c63d0072001c0148d6d057a10b2087d32b0cba001c05980391c36390c02e90bf1c460c5c71f8dbd123d0316995863f0c7a00e4003857f0aea07d435080c5192e043c71987210c3e21cc71384a50cc224bc70d48739c3e0e941cd892d0cbe386c39f8e3b059221ca087c0070f961a841d28393053e3834652932b000e02cc023857f0aea0e842bd81f5094e1c1c02f81110142043c95c8bd3001604ba706c0070f961a841d28393053e235c652c0070f96115c4f180d12559325e21c932a897b197446b41498aea15b499b40c58d420524062442d9cde395c73e91511cbd052699581490d66197c39f4149a6562c3c31e87a703ea1bb439f40c5818a01cc99581490cfe12f458784670859150627d8c96897b1c9c3888f610caa3da221cc6b3161d05263908149085b00e40038c88829319ac0628073265610b423340c5818a1c84995863f0072187c25e40c5800e150499584390cba19840a4845308be031401c87a51f363d8479c8fe50e4e329464b877f2851150621c863d0f4e07d437644398292114c46b4149800e15fc35092ad0f9615b424a80d100722cea062c6a12656001c3e58047007215fc2ba839b0ada15ec0fa8541092a0344062854915c2052421c8e0d070110e694f932a82934cac00380b3087214540a492b89c1b1974296818b00ce1c1c0874541a55a15049664b1b8c8e1cb458d4d71855a2e3a696c19b264933ee935819b034a0d7a655c4a10701318615282ad103e386a5c7c04f229d2cd63d487a31ea50b862bf939082db1fac0b682e0961f195446b4afd8e72235a33dc67b194524de8bd88d6923b1e947ec85ed000519ee33d861a9133450c7f6485783264c923bbc4fb113252823adc05112391b9e3d387a50cca0d2c3ca42e98aea0e6c99242bd80861b9a01cc43d255a00e4003857526561954174424d809e1d6a01cc7770072093415e8e328eef00e4126809ba63e38ac2248f92807300e402f8575049a15fc2534039800e0e4c1d080390eee02ca01cc43d000e00e404d824d074a0e4c3e592ad23021a4433688571f2611147da4857889610fc7cd466d9f2e4d047e3424d887a093433687bb000e278c20e87a9074a15fc1d383930aea0e6c2b683a10af607d43e5863d01664cac9fa92ad125a374432f815523024a0c3bb84f725b64d3c22584f51eba215c79a8873855a31823bbd3eb0eed1eee00389e30d660e941c9839b03ea1f2c31e80b326564fd495685f1125a197c0aa80d123023ce47ee8ebd1cde3d8416482ad1f6a1c740e18b8e849b093433fc6b303ea18f44968f39000e19fc3e5424d889e11443dd81f50c7a4cac496865f1e623ef4995863f049a19c441fc7191eb10936027891124aa107412647bb887a1ea42bf83a70aea15b40fa861d125a3744798800707360e840598ae119f60c5c275835d1efa42f47e9466d8d6610f40038e330f964ab43dd861f0cda38dc3638ca28f7707d431e932b0cbe38ec2ba856d0f5215fc1d38dd11c861acc7198e2b087a2b84269932b0c7e001c05982f508961c5c71784eb1c7e1d243b08931299d128e71d8e1b074a0e6c16484a31c3d1dde0d081b28d6707d43188d7289470ab462c42298f4e1e9433184a28243527c57e8762800f001c3bb82290d66001c12181211c4e3e6c2278f928f3b32ac48a422984521acc7c982291eb207d4003892d0c6e08a43ce82431f6a3ee4391883e8c7724b47c942298f3a1acc003824303ea08a431d892d1f363d54396883e8453001c3bb87bb0d424cf43ce86b3000e090c7cd82291ea91eee99e879d0d66001c0fa88730c7a24b47d292c30f7508a69618228925b1ea43d3918a90e71acc00382430f521e9c0fa8f9b1fb2199c31b861a907f4b0c33b479d8d66001c0908e270eef199c99546b3800e10743d4857f0f4e15d431e917b094917ee33b84f51eb24b3c7de44f58e5a1c5c7b444658f4e1e9433283590f3907ce3d387a50cca1e4a02dc7a70f4a13d2003c121000e386c79385fb00b63cb4798813d889e4cac32f90a11e81016e09080071c36016c79385fb1e6207cc7a2862108924b0c2324007824217ec32380071c3e1acc4889255126e38343bb832b260204f471788731c4e20fc2258e2a907f4cac19589231c86387c1d2839b0cbe0b2471d883f055a10c468949238f4e1e9473a48738f4a0174222942325f251b4721413d8bf60484003805b1c3e1acc4889255027a390c9f2819d1c2520fe70f83a507361e941648e3b055a34a43bf8d1a8eef088c3be82ad1ae2389a09ec13d06560d349e68e12827b1e9c3d2813d125a389c8538e3a8d67001c090805b1c3e17ec32386050ce218840f98e3e8c4b38ac2258e2e8c0b1cb471544f58cc6144c3c940078bf6001c27a8449009e189227ac00724aa24442fd864700b6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12c22780788393014401681c8851b188c33941c38c4e1f6495586b104021eac17a877083670ef4354858b0f6105b6314830307ee2534100413d986614cc617410f8b36179a062cb5d058500e634b8f210d9d001e0fa857b0aea1e9c3d4800700721f2c31e80b326560bd4062810f1f6204f47bd816d09a64b347ac8c971f6a06cc333917b0cca3e4c7de91411f82148c38c854083671ea42bf83a70aea15b479881b327ea374471588a71f8106ce7988f93267251cc49f8fc10cba3ef20b6c0c5021e3ec4995803902da3ed435986570cb606ca0b6c0c5021e3ec4995803902da3ef432f86610cba06ce7c9933929423f020b6c10f018a3ec409e8f7b000e02cc17a80390db63d642fd891725764a941b7853d07f2174c1a3413d821e03147d88007016618f42b6857b062e0af47df84f71d6e1354649410f821e031409e8fb4821f043c00380b307260e8422f93fd126904f606289591f7e188408780c5265618fc00380b30c7a00e41c983a10eb20c8c59584ed1f264c5471580512719043e062932b0c7e001c059863d00721ea43d38317021e45ec09e8fbf1f7a18840b6883f0cdd05b6062800701660c5c7df813d2656043c3328fc10c421d243338f930c7a0af475b82f50072244c48c893127ba1d8426993150eb638aa09ed32b021e196c09e410f818a4cac08784391f69043e08780c5000e3f0405983171f7e1d2479882f5007218841598913122224c43b084d315c2114c6dc8f92827b03147da410f800e02cc18b932b0cba195c33180c500723d647c98fbf1e623ed47de86211035031600380b307260e8408781c3018a4fac27681b2818b4cac0628663097903169958007007215d42bd80c51932322c2188522818b04f40e18007021e031431e80390f4e07d4645831508ae101c14682af0dda2cd209ec007027a03143e5827100721e8c3d28fcb1eba1cb418a8ca31952329c7e7816d0e6e3f5218ac2db0db6043c003803908ae278c91e82dd81fa027216dc6db11ad0abe7cf84fb0005070e087863d0f521e9c9fa893703850a367d1900509f63f3a0e1c63d021e4fd446b92cd0c7a043c98a813d018a001c3e581c31f963d74363872d1945070e2ba863d021e4fd498a857b2656197429192cd027a031400387cb00720e6c3d283a103860b6c15782bd06ba0b743968ca3193231e465486c70efe000a0e1c63d021e4fd4995865d259a04f4062863f000e02cc17a87cb00721e9c0fa828d25b60b7437681c285b715d431e810f27ea4c542bd8523259a04f406280070f961e9c3d184d50ede0b6a16ecf551ea23c9ca398f70855f3ac47558ec1055e3b2216dcfa51fe23db480482af8d8e1cb42a0428d851a3fc47b686c703850a36310828d0e5a070c33786c712223e7c79e800326020174a11428d9eaa3c9c7b8805d0e92508c45f876083871cb4648413d821e03149958007016618f43e58575073615b42bd813d055e118c2308fd91f363f1c2128e6f05b64b6c15e828d1fc213dc75e92cd09aa1b1c16e83150cba3f9429184fb03862ed218acf391ec20e941cd82c91fba1c741568d1485bb1ea43d3893685b7043c15784631ec211847e3813d1f364cac31e80390f521e9c7c082db126e3ce2157c10f027a0314995800701661f2c01c839b07424ab457082af05ba3e7c7cd8f551eee1b1c32a86570cb63e8c7d4835d1e5a1c7419a8d6285bb055426982f5072615d41d0857b06464fac16e86570d22148c363891d1d821ddc7e542dd9f023d8475e8fc705b63ce433287771fc90b6ea3991431fca19747ee42af95c24ab408780070c7a15ec96d82bd034a14aa09ec4570f75043e31e8007021e0b6c15e842d027a19fc995863f00723e6c75886550cb600ac7aa8fa31ae23cb209ec42d000e18f416d82bd01660c5c087932b0c7e1f2c13880390f521e9c09e8fa51d6218840158f550e5a2c6c18a8f2d122a24648bd888b27ba3e8c16e82af11de0a947458edd0692513a09ec1f50c7a24b421684a3027a3c9a251d32b0cbe13d400380b3085a07d431e892d0aea15b43d4857f074e374416d8317021e031431f8039009e21cc03c93dd123213c2216c007021e1f2c138932b0072389c359865f1c3e38cc27a8e3b18c215c216dc10f265618f400387a90afe0e9c2ba839b0ada0e840fa82db1c4e388c4968dd10cbe386c1ae8e43066a128a16dc10f000e1f2c138932b0c7a00e43d487a705b6196c333917b1f363d547bb8fa309ea1e7496742db821e001c3e5827126560b6c33f8f9b1eaa3cb432a804f26363e8a16dc10f018a4cac31f8039000e181421282db1cc63d547bb8f2d00521cb45c7804f217e0ab47d4865d1f450b6e335932b0c7e001c3e582710c7a00e43d4857f074e15d42b681f51ba2197c27a842d05b63d447c38d711e510b6e16d8f27258641ea16dc04f217e3dc416d90048c0b001c3e5827126563e7c7b28f851e7a197c387804f05b63fb2087c41d0f521e9c31e89372656043c3348e1f0c0a1c7471986551c7519a608780c50072001c334872d0e3a19ec7f68f41084a1ed4497467ba65600e400386551fb23ce421287b51cdd19a6062932b0c7e001c01c8f65084a234c72d410f818a4cac003810f0cd219ec7b28f61084a195472d823b1ed119ee01c932b021e19a4062863f000e19ec32a865d1fb2109421693568cf7) (ReplayFast.packedGroup 6 0x39c7e1405d80f63eb403e8fd50f4e15d43d2857b00ba3d34892807b1f5a01f47ea84450aea15ec806852312f9017622280071e46188c02e8225201a4e54a029422844b1114433407d80f63eb403e82251c8d01f60d2806080f71ea43d3807d1faa01ec7f486590c5e4d2c30d914d002e150c20c407b80f640340038f230c46190c15d8ecb05564aac4898fc30ce21cb47ba42bb80fa3f540d180608557001c79180330f4e1e8c102813505ea4e84805427d94b6186a03ec07d0cb23fa4422807b00fa199c32c827d1e9a0aec1558e4684fb40347a6852f0aea0e6c1d0857b1de6149c1b285fe80fb14bc03d900d000e3c8c2ba857b00fa3fa4311827d272a244492a82df1de6149c9f287631e990b7e03d900d00fa3fa40038f230c4609f49ca891325560aac723802d124a0aec7a681f7125a18d433442bb800e3c8c8068fe90c464e54016869885570664030427d911601f603087a90f4e18bc30d8a5b28c6094403e407b8aea0e6c371932500b63f5403d807d9c8e11347e1407b80c201ec03e8fe880f7016c7ea884500f31b8c174406180c2391c13e807b1fd20aac03c8225800e089479142aba01a01ec7f4827d00c2391c0038f23044a3eb4155825d293d0aae7c780071e9a096485e407b9f1e001c79180611c8e0e4c1d082ab1faa0b7c806807b20160c841818d3d144a229c22382bb1e9901ee16f900d00c2391c1558fd5000e3c8c01687a90f4e18b41b5861b1ae6196c7d6807b1e990dae16f900d00c2391c7c780071e4607dc7a688a70602452476542df84fa0902155c27d0556090480642ab9f1e1e0c13e80070f521e9c1c983a10a220c846988a25066a05847a6427d80c2391c13e81f705563eb449680071e463e3c016832b05be18e480542bb9f5a18bc49642ab84fa07dc3d487a706d6001c7918061044a391a13ec32b1f1e001c79180611c8e00b41cd87a507423d341ae835b0dc63eb43be887110ee4aac9ee89731276402c7ea82bb0a2e08142f686231fd101e64918fac80c33e3c1d2857507360e842bd8f7500f2017c031806500c23a741638f4d1f5a3bcc1ad82ab066621cc806852d0a0233fa03ccf8f00f209f43c184c3000e0e4c1d085110642194c1248c6c8ca71e9c1cd87a507420d741ad86570ca5144600387a707261e8c1d085108f07001c79187a70f460bd41818ee92015130e13e8079000e0e4c3d387a30742130c288c62d0a223ba2261c241201a3e3c003839307420c8463682491e9a0cd4698427d9f1e01e413e82bb800e3c8c3d182f506060c048058b231d9509f603c93eb1fd201e413e926b1f5a001c1c983a1064234f42208fc284fb40340038f8f07360e8413e8f4d04aa0d7485e427d9fd201e47ba87a709863eb47e182bb0e5a11046898dc11b060b4c3a2874319ae1b0413e42bb9fd2001c7c78f7507261e9c1d08fc30e5a11046e08c8b1b061d143a1822b28820aec19044c39fd240347ba8f8f07360e8433392931de60d7c19b84211f861cb49908d7c80f33f5403c8f4d0f06223c4458f8f0af6130c3b185750a4e07dc49680071e460e4c1d082490c5a43c40c9931118d9223e03c8f4d03ee130c496888f049218ac88f86910df61d02447c7831faa222e7f4884588963f0a3c1cf8f1eea0fdc6c144c38f4e15d43d2857b0986449429144c39faa3eb426182e908ca25f480644c383ee1ea43d3844506d73fa40b0c65b0c5e186a03ccfd51f1e01e4779836b1f5a21140b0436b87360e8410f835b12463bcc10f8fd5000e3e3c2ba857b201a149c27f914d04aa31d203cc21f1faa001c7c78f7507360e8403c887511f20dac371900d06ba194419a84c304aa31e2261c7a90f4e453432c84f90f061d24805862d0c360fdc515436b9f1e3dd47ea807910ea4aec10f839b074a3eb41b584c3200e0b24156884507ee341a439c0070f4e1e9462c8e291c290dae7c780071e46403419a81931d960c041b544c38cba130c422c43f1f8501e63d487a500f23eb402e888f108a4d541529007201a1974385870d1f8610fc87640798dc640343288079117a401c2508e9c90d7181c3c948678cba130a41fc39b07421dec1ae8c72824f049c939838b24750dfe1bf849490370a7c14d80a125451b36131842f07ca0ea4366805700ce1a84a72829a811b09dc046476f8ede2c1c5c281e517d11f6605f90aa8f77031c93047b58c6e09f23cecdd70fe2362203fc867184601fc5d84777970a1aac5df476f8ede079c0f48b7c8edf2d7c0f58be48ec303eca5b475f91ba23323adc5a129191cc62b685750bd51cae1f08730868b0b941a2470f8b6a2482359c0cd05311ac63f493e88cff0f847ef42cb81fe0b2a33dc27f04ee467a337c095023919a67ff82791ee91986003800504f23d622a0c3a50a810dbe1b786ce8c7b1f9491546298c520fec1fb91a68c53473c1fe91888a23144418f460584f205b2159c0fb056517ee7e294368ae3069408e4541800e0a6a295c7f71c0513c608f8cb6897b1b0c9f744a382d648bc251415b819e056a251c6d327dd074e1e581d288730fbc56344318b5643d2216c3b326d90fe61dc927711110dbe06b86d0868f4664891827f20fd0c5e3138b54862b159c91d42c384ee425a15ec02d12e618a4181886b12661d7a159c3eb24950abe2e08582844716647fb883480f30cd415682228097)) (q (ReplayFast.packedGroup 6 0x1e8c3d280608097012c146822485773dec1818fbe844b0174000862f000e1ea43d382bb1ae6186c32d822504a61a42112c67d04490aee309923e851b012c02e814900ba092c2bf87390aea12943d1805d0f4a201c124c5470935091600382451dfe3c6c1828ea2848b4c7418183071d59078632d82491c39016e0038f1f06023b22025c00103c2001c02d8f0f1f023d841fb8093048a0a3413c804a851b3d841fb82ab15d909167b080071e1e0e941c98e6f053209dc576405b800e3e041c983a1048a4a0402d4245800e3c3c18183011fc2452475e423b86ba321a0f0c0071e1e3e041c983a104ba07841908fe10606016e7b080071e1e0aac626827904ee016a0f0c00704ba38cc7c08f6104763ed41228adf051a3ce40f0883f1fc90a364ed857f0aea24b440f863327be3f643938c888477001c12e8f811ec231ec7198f9b088e08ea122c44d047707247e341e18f4e0e6c3d283a10dc6198c1ad879483af0c0c69e40d9804a02841c0407b80a2111c461405b9cde012e4578fd8804f148c6dd4001800e00040eb80270c463bea013c0270002012c03d805b01b2075c79381e112324f74027800725fa3bea0f0c647266219ca013c0270002387a013c0d9004d075e03d80011ec1036603d80011ec2012c000807b01b107263d387a30c7223c206cc05b000e3c9c7ac8efb0c8e13d4227844b0c4619c470f8f5d12264fac9558f6d026a068c755405b8aea0e6c1d08f611e4e3d6406c807d0896128432f8f5d1d0e016c949924b1ee20d9476b81d717b103667b08f27000e3bec31186470cea244498080d909422132046c625089e11447d8404b800201ec046857507363d847ac804b03920e0422781a51c3d07262ba839b094213cc03e83492649012e3d387a922f6187402582bf06e613ca025cf591eba112c2bf85751d0e012c0e484a68097112c0038efb048a387c016804b27ba24649ca86e71ee10236000807b011a4cc47b0408d80f6000446b80071df607c47b48f610c82188c04681f70f4624b40e48245051a387c48992ab005a081431c86351eda3d9439f86951b86296479741c98aea0e6c3a69324811b0e6c1d08f611eb201f4227844b0cce387c7ae923d048a33ec569407d9ec23d642208f548003017400085750ada069499b40299e62112c79a40278aea0e6c0cc9324800301ec02e8007005201f40468001000a458c7878f131c2e3c0c0288649004e2b0a000c1c9013608ec489891125564c044928001005a0784713423ba6b63ee47c987230c8a0a320e4cfb51fb238cc7cd862708860722046c2ab0f521e8c31a86d10e6e235a03ec2ab000e1ea43d1807d0c6a22bc368870d0e6e02340028e171e06394c11d8f16811b09dc7378e091336398a03ec00702c20b6c03e8f131fb223047cf407d85b601f4020800704f21c9c7878f0300a22b0a014c07b00ba001c014808d05b60aec78782791fb10b6e0038e1704f238da15dc05d00f600a404681610e5a113c15d8b3905ba046a15dc575073632ac39f41618cc23ee2046c029011a128439f824a811b0aac08d8af680fb001c046807d1e25023613c82771ce500a615580070f521e9c3d18635115e1b4436b870d0e6e446412b82bb005200147338fbd1e620ab40464029874a0e6c1648029000e386c77b8f410ece395a014c0070c8e0b6c0b08e171e2e394c22782ad00522e3a0b0c62304ee058470442db989e312c22782ad1c750aee0038f0f1c6639bc7ee8f3904ee4ca2155c007074a0e4c14c88af0a81093639b8ce0838715d41cd8d2c82c3113c0168b1a80f71ea43d3807b03ee058203ec27b1ca501ee02e87a9074a0e6c3d282ab00fa01ea06cc39b0aea0e0203ec65909421ce4163870a80f7518c06c8007074a0e4c2ba839b0ada1e8c3d2825100f60b2414d81c3049a38ec7e78fbd1fda01f4226872713da0aec66a424d800e0ba416d8f0b1e6a38bc1268fca85d3001c0028f311f7209e4156871305d10b6e003871d05b6386c70b8e37055a09e4174ccaf13c20aea16dc007089a0b6c79e8f13055a193416fc04f222e4bf216dc2db0c5e35ca16dc00713da282c13c82ad1ded070e1288f5d1eb23da470f8f65089a1c4452d82bb1b81036600383a50736016c3db946304a20b240e18f271df63dc476b80d91c3d070e1d0839b0f6e0d943d382db05be3cc47a08ed31c361c74026802d00ea20ac317943f10624aac39d8ea71e7a04d434a827903863d1216fc34d05be40141748e42869b1edc7768e1305d300b42f942df85be38ec06cc02d01b10b7e19d934685b70e841cd8365000e3c5c0028ef71e3e3b3c156871d0676281c68182bb8d0635ca126c27904990aae02e857f0aea129413ec62f0f71090694b809c844b2bf4348407d800e3c5c13c8fec80f71cec030c5e71005017602e8fe900f601842ba857b00fa195c1208225069a149415d915e80fb01f403d8fad0aea15ec13e85230a5a066c15542bb80f63eb403e805d05763fa213ec27d00fa326402e8fe900f63eb415dc06104a20aae72384431f8509f602e8fe900f63eb403084f9044a403427d85011faa067477942258f4e1e94073c6570f2501f602e8fe90f521e9c03e90070caa18bc13e407d80f60b6a02ec07b1f5a001c791862300fa3f54222805d2272403202ec0610dce3d3403d8fad00ba401c0038f230c46) (q (ReplayFast.packedGroup 6 0x144654d846588ca289227ac0fb058d11963ae8a748267420c099438392a2255443f88b91daa0e0c1ff43a18742119455144ed94a229243f38a5489cb28645248f331479130e2ce921e894f057c458449b8c2e183406b83c70d9e44da244c09320a111963f78a9488530f541eb89d287431fac3fa8a98870325dc0f2896486d706e43d183cb24f90d963f58a9a869b29341a2c7f715350c8635a83210fc2159c2b9928f071e1a7a190c38b072e4a3c2b5869e85d31e2c0b042e1811e082c12942dd8df21f8a16dc06700de2b62162c42915e22bd43538af8857f006400880da8577171c215877284530064008822885571e7c2c888aa851b158c240424b8b8a018a122c3eb10c508ee07e81ec846f0fac07d81da84630b4c98342298b8a002c07a81dc844b18b4948420381de0032100c4cf030a149a0ebc78b0f0a186a04dc5a90d921e8c0dd85cf2562132423584ab0ee6026c27287c4839310ac8f941c384c64a6c163927b0f6a0a620b6c0ff1fb505862e487da81b3170c2cf87df01b21f82057c5a128690246016804f015e089a044c09101120092095c0a1007a0032091d24b02430e2c0e841058b3e17141e5923b111a530443192e10142003206cc65d09124a3a04dc6970cbe186a046c3d70b721f44284407d8e9e001203cc7a507de49ca038c4c50b661412031c59d0bd501860ba817f0fb101762e684710dfa12aa025c79918aa1e4a018c0410926106c013c6390f890006000804b004e00c402e866b000e0e4c1cd87a50742018c03086e3252614541ae860703360964418831f03920914631822518de31a4227877f1f8101860e4806307360e841ad82290cd601c47948f491e623b4c227833700c2386a038c0630cd601c2030c00707420e4c190839b06b6018412a8c6280e3001c1d0839b06b608a40388259034e13b400383a107260c843d18c6d194e31e464986010eba4022038c00707420e4c19081a1048a4fec6364063800e0e841c9809b0cd64fac190825518da01860d0824480bb00c4025866b0002001c12a8c8a806300c403c80310386009a018c07100ba0004025802700fa00c4155839b07424e0c170806100c6066c049802880c300ec0d080610a9a10549be889e80fb0174000804b004e00c404d407180ba00040258027006201c404d807100f3012c3358001000e4b22038c05d0002009c0258575073634b4335803b04964e0c03882c50e7e15349be407180620e6c33593eb00fa092c3868007074a0b3439b807108823dec0028fbf02c205b2038c0071eee3c0c7d286051f3d016e26280338b223962018c031006500de01d84148067199c3b1807107420e6c94981210a260d7c210866b03ee001c1d2857b04ba0b3408281a1025e00da018c3a10ec6144c1cd866725260d7c21086fb049500a688f835f046d009e046802903ee000400383930aea0e6c1d0857b004e24b43b180710c720c8401885271a7a09140228123004a027408183808063009c0468078804f00a401880330af615fc00385750ada41f402d808d01b21dec01340d9805200c4019857b0afe001c2ba856d20fa016c025808d03ee1ea43d38f1f0cca186c30e812a80b7001c27c84fb09fa3c7c2328ece806700040258029011a07dc00387a90f4e0e4c2ba87a5074215ec31180d90c72452430d831f0c7e199433a852312264aac02d8c671a7e34ec1028231006634ac3bf8ec880b7012c3118001005202343d387a903ee036431c861b22921994018805b22723ddc1808eb080b7016c7c640d98096188c0008029006202340fb821f000e1ea43d383930aea1e941d0857b0642036431a861b0c7e199433a8523122236ec6458dc71a7a4c042dc82310476211c6b284fb07ba0d1206cc00707420e4c0008321011a03647c281d71fe10366000804b0c4600a4018808d03ee15d41cd82010476091432293af008a244c488891925564c049ee8203108e0a3472f8ed900da048c06c428d860624ec77781931c7d080600383a107260004190808d1a7900c6046804b0002001c2bf85750ada15ec7858f7d0c460aec7cb93af12264aac9768eb922923f441468973040200c42b088af1eba09e47e542bb800e3c2c000808d005207dc1c983a1125a18e4190828d1a790236000804b005202343ac800707420e4c19081f705763c2c14682db125a18d47e58f5d05560afa16dc66b0cd90aee222844b1f26112c0468759000e0e841c9832103ee24b431a8161000a0aec1558cb8857f09e465c408d83ee0234222844b1f7e18e431d408d9fa207dc3358639125a19b2014c04b00520234025866b0002001c0148259191501861c9856d006a48ec9d340298002001c025866b04aa018416e802903261c3415f82e905b60fdc77d8f271d56188c32394d125d90ba600383a107260c7c1cd87a318e231941ae93a304890afe1c980070742000418f804b05d20afc63242e98726001c1d0831f05b60da463640298736001c33582550aea0e841ad92e105d200a416dc2db1ef900a601483331dc6112c77042e98aea15b46388bd503d2179c63b42dd87360004003804b0cd609542ba88570002001c1c983a1063e319c15fc2bf04890b6e2258f7a857f1e9c3d193a080c3018402e42bb851a112c15d428d9efa0c0c7e8423b9f4a0c0c7bb42259c86388c1cd83a10476386a030c5750ada) (ReplayFast.packedGroup 6 0x33c08e45eda64e1a5216fc60d0c2e158424d830d0da20e8430981f70c3207d409985ed0bfe1804332838b07ca05ac3ca8563000645bc8c1906d0ca20b7a1b5c27902650c36186836a82c70f2c2d681630c1a07dc30c81f500424f9ca3b87750cea1e6c740873b1592024c12b45d18c2618642e8843924b61e647ab45618ac22932339c54d021d158633989ab03ca277c4e5898b0ac2167c3f087d08853200c1eb84290d3213d44c9480392ee29541f183e1136e13d450447e18b8a4eca3edca510d5a28f23ebc3c302d51ed607e812289470f2c251478d819e381a3c5ca8b03d2273a387c3bd27d21ab489e436586ca29321a6c6f718b904e61e18138868b0d341a28a44841b08344a1470b8b521f12373c7430d2e1d1218ac31525c11b3e27c946a8d93181c20b4677887a19da264c4c9256113bea34863b09de20e233dc1b90b92131ca24467587964512090c1dd03b6159c090405b826e016a163cc8316f207945ef41c387ca098c16382330f460f240e19399037a3c220e1c3c90f460f9413192dd257e070a311c5c90c4519c633d90808ccf17c493f449b82c6126a038c53100e101e62e880788c47060c7a544e585aa1392190c7fb064108062e58200820b0dac08242dd87da0b72153c397054d15c60038efa83671fcc0d942ff876a0bfa13ac27f04e90be61dd82f885731e8415c44ed836e3f5a1c3c3bf1df90de61bc838689cb0ef45ed43a58b0242e2188c00706210e061ba8c5a85530fa43c642a7874a2b5a14bc16f222a06fc0de843708220092122c5c903ae1f7a101c7fb0f8507eea0e8203246d03663fe80d8826727fc09981638d9207ea099c29713fe07dc0fc816302660e2c1e392e9048904ce09981f903ea0a64066898a826744dc36381f903ea0a6400b802101b6091427a84ed0265058e14b89ff09360aa40b182a704890aa624d81f703f20e2c12282c701fe126c153cf3f070109164cc8a0903d60914506429793fe07dc0fc81f5054a188c4c586b30ce219d4524899d036a1e2c0fd816314a20eac1e0879f0b32289414b829d0156034451e84e50d4e25244a9918322de209415382a9038a0bf4327429783f6058c52881f503f21acc4ce8a490c2e183435082970d9e20d44a492450ae204cc5228fcd0e1e29522b8c59d0dce15c49c341fb8792199c0fd467585ae19d44d3824503ca07ec0dd89c68ce307d40fc89ff13161acc385867114991b261e486c88f270344669470b93fe262c0fa81f90d661e4a311c62313150e0634a8381048a26da311c1f903ea1acc31181330e161e4e8e884ec8e171c2c89b81630d42015c0fd470b83ea07e435983c909d9188e0dd862303f61e0c0b141fb83f207ec186870a8c47188c3c1c38b08b9188e0fa81f90d66188c36484ed100d1c2e3d18f628dfb0fb41d4413986ea04e2359c3c70d6513b61228a4c87430e8427641638c2e18340fc81f50532058c89b46278c4e2932369c55126c91a2e2a892f0861b262c385830d13b21ed418689d90716262c30b860d245e05ac36986fd0dcd0c361c5898b0c2e18341868783245e05ac3c986d30d151e0e186898b0f061c2c4c587b58f6a0fbc3f094ae8f6b262c3da81328f730b943d6430d861a200a3dac59f0fb51a2e37e87b8861b1c2c1c5898b0c2e184c30683ef0ffa1f5c3da81330b5a48bc0b586d30f8a1d6437e86e713ba1a2c18646fd8b5a1f1430686190df9200e40189de8fc3167c3f048038e16200c2cf880a90071c2c4c587e190161f6e31292f08fa3171431285e68f6b1ed44ef46258c2618340fb81f50126154431247b98dce262a3dac3670dcd1e4e4ee82d913a91e2e4ec89dd05ae275a385c70b13bd1e0e4ec89dd132e0b5c0f289d709ea26c2385c98b0716128c049870a8ecf15442f7470b9316046c07e922b02651bf67358fae8dcf184c3068f2b20a2025c34444a39316185c30684a286170da4172830a8d931b1489b464183ee07e4320469f8a8a4bc234cc3d707a6285a34ac967130a07a44bb4675934e07ac542464187da1902339c2450ce326ac2b0c1eb150d0d961b28a9e848b19c412285470b7e184c30c856122da05f43ca85270ad24d922b0c561135519c64d5824508721582122c9ab03ca272c1228fcd131519b6259809c8cd3184c30c8879291232da333d11d226d19960fb81f90bfe4f14300466181fa49b2122c9ab048a45b42b0c1e5139504e60fd81f50271091612283670ac1091654f8365048a29f435d8a32848b0d944d581e51396258c45c895b12960f5c4d583b107fe2a6c12284658b361982122c9ab13161c9423281f503f220d4350924301fa0912330c54d26c909168b38245002e00844b8811b0232066c070859d26c9194e2e18db682730c7c0aa81388a47148c4f3452b8b1614aa311c1bb0c4519262d492f28c831be416444f583ee07e41f584f48c7f1e8413086dd057118ee3fe879a8c4f2a6c3fa8a908c4b1a2412b46238f4a0fbc93e4345868a2a1a302c1352191074e2d681d28c0325dc4b682d9131117fe2ff89e114120b6450845ff8bda27a416b89fc8bdb0b4c16a8a488aff1f9c490457b909242c22b6c6190c261e5453386ad00062a7c519877f14f9158e2b18a0113fa1a9c4f845638ac62a543558a6a8ac71ab43548a648ac3277c2a0c4891315148e51b86a91461145e8df827922e1)))) (q (q (ReplayFast.packedGroup 6 0x10042018a350efe140c47288db115613640da8131135a43a48aa44ef882a104c0089172811b13bc046858f0b3e4bc4111c54d14ed023604681b7044616f427787a1080a100c47a88c90aee120405592870cf113be046867904461f1c38688052819088e2bb8661153a088c31d84ef154118ee55083cb056615e431d466188061bb22bbc08d03aa0acc33642238cf2023604689ad0446167c23b92870796073c0184545827e126a15cc2b910f5088e54e89cd0b8a023415984030d4e1fd42ca83b313022544467847f090e12cc055899f12f216843da408d939a02343fa85771f9a1982046c08d0a8a3f341118661a8ea263a046c98d0476057c1f392971fd602322bbc7ef1541151615984b313763f344bc42238806088a159c671139a151427c898d0b8a0acc3778661149e08ec1f3815f011b2a8450a86dd011915164c686ef0cc2293c39a85850b3a16842cf85770a8a03f434a457788062a0c53089a315021fbc35383b1130225444678487012a02ac2bb47358d3e29fa382c59f10091bbe33886b98dde2732330c6b90cc21bbe7e6898c8cc319c433089cc8d2b10ac49c46618dde2a844c6823b02be0f9c52786610a8a2a7451a8a7f0b721a5447387eb12c21aea330c98d0476057c07e83e7149e198449c86db085602362028401146a29fc3bf808c8ddf1f8454946ed8766165435387f51fee2602372c2e706e223f2368c56903911afe9f486ad12a2233c24346b98ce2273234cc5c50b4217aa34ac40508021dfc28446718ce2293a33cc1e5135919c60f2855125e216844d64115812a0452334c6a71069088e35382228ccb26bc53785d7132903661f480d88aaf430c2b244dd89ba155c27043119d1a0c443fb87f11c010c4674686651b5d0a2e14583108ccb1fa46d840ed84c60e34176829b01da49ea320c403080a22aa11ec3e50479189e035914c8c4b167c3e2461b8ada42d49534619a12219c230bc13f0ad9184e6a48ddb0eba37d2093c3af25e900362e7846b0b560424093839b07264b84006923a824f06e409385828c1b0f2c37246058d421f949f7460185ca43da168c39505a117ce06883388bdb170481541c3889e515a00bc0170385091600b8244852f005c14b41fb802e07ea095c0170255026e00b809a8453005c1144089802e0222030c01700c1075e00b81d681b3005c06c45d1802e206a2b6c0170f75158e00b87d8801b005c0064561802e35ca2a0c0171495148e00b8bd28a2f005c5a54511802e2baa27ac0171f55128e00b8dd08937005c734400b802e002a244c0171ca110a600b87048743005c376436b802e336a154c01705510d9600b88a48213005c0844101802e04021a2c0170d710c3600b86ee8173005c05c418b802e062a0a9c01702a50bf600b94bc85bf005c35f4273802e52ea0a3c017028d07e600b939883ef005c33c41f5802e4fca0e3c01725c9058e00b861a804b005c012405980b250e209cd44b0f8103762eb80cf26fa130a027c1cb039a0e2c011c56725c100862e185a10bcd00762d09496802f158400b80210046262c02785d303f207d435984f501ba0072027c0230ba6008400b81630c1a008430c89df0ac2008c4c581390ee2024c2e9834503ee07d48999179207a46fc016804f00ea1444415814f255618120b1c8070ba22032099c3e124a1037652682d31425008e00b89df0ac22a1c2d08023071648ec06e81a3168d03760fb81f504a606845a340238b8a07dc0fa92e126ca30740cd82528043277c2b08163061900764f48a0113f21fdc0994017838e277c2b0860d03ee005c0fa82df003a008ca4881590042024c2eb82570d0e105a010c641002e00847a7834d01b9008e4ef8561038e0b7c00e87ff0d2a277c2b081c705be007430681f7002e07d404982570d0e106200ec6130c1a07dc30c81f509360c347cc880d02720dcc2d0877104e6144400e86010c4a4e1a00ec60d0c2e1b448da8523242a07dc8bb8613003a008c30c81910f3243e419d91bc85bf0b7c0b184a285bf183430c81390ee20b7c5bb866905be183430c81390ee22ddc0a7861303ee007401181f51f320dcc13981910d2a024c12b88ff03510b7e306861902721dc430b81f50a220b7c24d86d10c4e48b48b8836b237d0b7e09c85110c1a18643b881f703ea50341a2869501260e8412b41c793be15840e382df0912503434a42df8c1a277c2b082df038e058c30c81390ee20d9430b81f703f207d41b982fd0d2a1acc0498257074214444ff8b770bae1b5c2b6878b14a10e860fb81f5230a45c48df906f026600b42f9851724621cd491642fd93be158416f81c70c1a058c30c81390ee20d940fa82730a2245c48df81330a2e09dc91684932139071e4ef854113be158416f860d0c32058c1ba88070ee2168413981c726ce48ea139c5a10a9a053c24f84f6838f262c1ba81630a220f1c1c586190c1a1dc41b387e503ee07d404994a30852095c0678739038e3abc5098a2514ea27fc54d82d307f1071e4db8a55036e1e841e18a1914a227a41d586170c1a07d436b8a3d0fb64fa48da916b129209dc139864f21320bf40e390dc85bf158418688050ac2277c0fb81f505be095c049860d0c2e126c18686d10742180434a91b9264e158a16fc9df0c2618343448099087a183430b856109360c3436883a105be46e42b185ed0bff) (q (ReplayFast.packedGroup 6 0x162c3cf8405080623d42fe4695829a2abca13856d030202040d4461b836e27322fec949090f2224513440183d225fc4df83858c3652c40a5813f0f150ace35682b2801b040c006407180e226b42438641070a29fc4c685fd0862162c3f485b50f421014201861b080206dc0f488f512921a541d583c70f6227ac3568a3e8d2b1fa430d84010b16100c20285b50f4206dc455895b286e1b6c47a89010bbe2524218923b039615ac0668a690d6212c471c89ee880310c42c587e90802072c05580cd0d7d100621883c3080226d434a89be8c3705f456394b1009e0e541c580f524763fd42b645fd8fd216d43d08131008a053c35a86950bfa06dc0a6813f0c3626d235aca4103d2052c09f89bf0c371e2ca584385949e19044d6807103d2186c5408983070a270230dc61b13a225a4338d3e728fe00c230dc17d158e52c41ca838b0c3651a4027923b131e031c2b4812f0f15186e0a5813f021117f620284030b2217f4202859109b1155e0f489cc8aab1fec9f786b50d7a19c2243caa10c821ae40f48a4e8803169c2c58fef039a02ac35f41858fbe1f8c37b880c828b4fa4169885480f3133c0c28145186101c64d6898d00f2023403893e702b2073ca48838d0716031c05d81db0802121c53685891519121e046858b0b2a298a200c0ab011a10142018401151a298c4e289fb0f3e06dc2dd86ad11ea232424344018156101420185b3080206dc54e879f03d223d446487348a0b05d40bf856c88031e644e841db97021e2c00581da80e301e4383803100e10e16a349287017653042a24071811a01c42c285550ab6372c9328557151901c6046840508021414098814b027e01c44e88a8d14f21e2c3ca84d9246e28e446c8aa511c61dfc7f940718a0a04fc0a58131080a100c3cf838509b2236446f88e111c6233c41380710156033437689bd0c3626ca376c0cd015602343cc87350de6298a038c14d027e052c098808d00e2271451087950eba28bc1858a4680e304fc0a5840100e2057c4e681218f1604821c2c08d14e226fc3c58795246e28b43768a7b0efe0e12282c08d080a10043b88a7114f226fc52f85b30f32072c0278a41078e057c3fb89f50a0a23a49f44771811a1dc45468a63138a1eec3798a468f7702342029427039628841e3875d13f61ed626b9317110d1bce04684030156031c05d80cd001627ec11b86ad141e121c379945e8ee31ed44e887bb018e02ec3b847bb8f06072a3dac5b3080a10043cc942703960f1c3da88e50a0a057c02789b9136a1fdc34a47b5880a236c4a584d70eba287450d89e50fee4fa23ccc0ab018e02ec06686bf0ee3002c11d46bf880626e44d989bd0fee1afa383c0790e0e00c454e47078b7606dc046840508061e7c3839265284e17c42c280ab11ea232439a81e913f6186c5314735880627ac30d8a3e8e0f16ec0db87070aaf02345388557144101e604685ab131a175c0679265250e10c47b5813f0ae61cd44e28a8d00f229c451081b70aad1cd60988735153a26e43fb87708ae707441c5878b03b6048c0bc857300151e2e07a878a8f2b52dc0c4878b81de00923b8c405137e00cc4da47358b661c1c0f48a528e0f06dc0f48a410aae286a377c3eb0202076a34ac5910d2901e62d5808d0b7216ec54789c5246e11ac7b580790211155e3cf8405080616443ae85568acb002ca0f418981ea06221c2c5b3080a10047f9856510420e14a4046ed94f21fa453d461b8d5a121a0a3c1471e0915ce2b9861a80630f2c2d6803103a60114110841b0c6a19d2336c06522e64fd2320c08d151118eea0f928728d204ac91b4565880a1004320450389021d7c26c42b3880616547fb93e8811b023452742239c7a1a22046c08d14d216741118aa10b86179c1118aa1131a0acc4d68fcd0ddd0ace1118aa10b8626340468a690b3a17ac3f29475153a14bc202843102d604c41e18a270066175c53b4223931a02345348405056614bc281843128fe05ac0988a9d07861fac51380330445140e159852f0f4210142008403135a06d42a3822314fe164c2dc856511ba208426c84d70a0a140c09881370eb2057c3bd877f144e28d41738371182903767b580dc8bd32dbc4ad434380824962159c08d05650436235859d037617041a1810d11521dcc3839293231e228428d87e50002160a159d37b14d102360468a93056618ec99142b38566166c31d92f085670acc53b45778b3e17a2159c58f0cda0acc2e2925b08ee2a844c68feb0aed1a56202867991121d7498c42b38cda29dc4c682b314ba3fac376466d8cda29dc34a86788ddb14cc53f46958b420acc52e8533242a29fa33cc679139919b655087a1011a19b453989c90b7a1a540f289a88d2b163c2028403036e23d446c84d90262135c2d0896b28d2288c3ae8a968cdb18ec33689bf03ca4dd44d0466d8b1e2a843d08405080627340db85bd11ea23644a484d9026219e42d0866d153a1fac444896b144d17a640085e88cdb0acc40083cb0af21e6a31dc63b15421a544d6866d0dda0e7c377c1e51399190632092268ddb02343ff8a928d2b0074336467183ae21e2336c08d152518ee2a3863a8cc3057c11d463b8f4214bc23b8405080629fc2dc854d14ee163c2bb916d139a06dc0f288f5135a2364a4184d709b2289c098875d28d22a722bbca7714fe16e43d082b3080a) (ReplayFast.packedGroup 6 0x3d9a118cd5f27d232fa0c5c2d315ed055e1308474828b0ebc11841218766051203cc5cb00f2048406380bb0f16062c0ee41218b9601e40ab812103161e2c1364475877606d4172857a82c321e43c2816082af0f0c0ab81ca84db492c1cb87990245074e23a826c80870874021803f03a503b613180ec9087013442143038e861d04254862b085610d434741c981a60722177c68302c508ce18190ca81db08cc07694e5075103b6177823501d91c6e3d185a515591a4e30586928c6f108431b468588ce0104342841a8c6f1c6c238c25b08e2094a27bd3a309ed18ce3198636910f181c8774723a3421c4c8fd871924051c4e389872323f918de59e829c8a2b08245779274853f145456c4299853e18dc14c487b965e1fdc5ab48738d063d6a0b0c08d03ae058c3788160839315240e44871965e1fe45a947ed90e21fe43fb8dfa8e071fb43fc87f10fee37fa174c70305d121c66d487f31b5d1fb643887e90fda36aa438cdad0fe636ca433cdb10fda36a2431c5c919b1198e331865708cd215e2e985e490ab0f441e98d04831f063c622484d8b1616345d444738b1a161c5d044718c621a220e3c5a508e211cc0e3815309ed08e690591cf22fe483486c823920b521260de8e88908f00ec02281a8908b119c317841a8dfb1e9413186fc907f0f1c91d418f8f7630ba0c3c18f030e009241cc5490d0e026479b48279a7236bc3ae8d9090372c444448b4890072d245ab875d16211f8e9698b768fb70f5c1f092a88f3315ac95340d383021e62060c0c101a51f6637d8f428fa3161c2c48c1e8f8b152460d47bd8eba307a3ddc75d17f91ece0f48b2e8f6312c496f479982ee00923cac795162e2cba3cacaa70cca1dc65638395296205f4081849b0a8a51523a9cac7072a05f45c0848881cf0bbc0734735a92a0c3c33a46f384560dcc7a346ef8f7a1d6418546ed832e459a082c3eb02091bae00d843a8d734a2c1d683d304c23c346e640d381a600921a8c3e5280d0c561a887531d6904061f58263078e199418a86ef0202002c72a924a862b05cc09f8314856b0ad44ae46b58c163c1a358c551277519ee2d08665078e07dc91d80190a8919961e38fa08c834ec44a3461b8dba04ca2fec0c10ad2126c005812e89e335143ae8dd888030fb4278400d8b9e3dac2d5800d03da100409145d58d4e1aa466f45b58f4e4afa2b9c12f0049156e3f58dec80e301c4486455789c64ac2294c627246913362c8875d0f65121e1278744890343a496c915485ff252c3cf8f67260a156c17f404b957e012a202c8bb24ce049a201c0b128bd03b61a280ec8047392c9329427029a15a4060800b00460e54097849a8803030c00543ab87661fd416b907886a715b41a9437d87d21e3c0c243218c72104a038c0710c8207ac52742b381561a8448742a18ff63e5465b41db899a1d5a046c6eb064101c60468071151106162e6818480e326b40ed8071149e1ae44c683850aad035606180d5004908fe2b6928683f710dc8f941db83b64f9c54e41db8a52162c3cf8071080a100c2ea81db047e252447a81b7056607ec15085310d62186c2b9843913290ace2c58403080a1e7c03885d50a5208fc4a488f5036e076c26981cf2922199437683930cf6175c35885350d6908fe0ed85db0b1608fc0e783ab0f5e1d645bb82b3147e290c203853514750ace11f858b0bb6073c1d587af0eb22ddc26981db03d21bb42eb84070b6908fe0ed85db149e07a40fd91590542222411f8a28854326fc2b9897e847f14c44448a1f087226d20fdca6f137a297c21c853114c1076e2ec85db0baa162c3cf840508060acc39a81db11ea232424080ab03f5076e2ea85db0bb21cd42c5823f0d420acc23b81b703b6100455081b703b6176c150804101820df42b289be86fb162c2ed837d0f5e176444484d5144e0534759440193ea28144d98531087227da0fdd491284e1bcc243949113ea0f1c0e58a41029607a420089bf0bfa0fbc0fd47358b1608fc35082b308ee1e7c20284031292254447a88cf090202aca4894270de60a86a4892cd05411bce53d8a290de62812150d427292206dc2c582a10e6a26cc4da86f3878e5024379473587de2b1c35c42a1a92227d44df83c70542507c0e582650296002a383c04126d51bce202875d1112137e98b84de8b6b260c29a89788a5301c429485b48d7329fc2988a768b6b29fc2da85350a621fa42ec86b903d21bb415981db14ae17f44fa80cd0cdd076e0ac81cf292225bc4d9838d0716031c05d81da8ddb297c4de897b0d7f1e0c0e746b9948228fc0ac82b313d516d653f85350a6216d435ac5fd080e25e22dac0cf0ae616d40f49491148115ce21880cf0b5615ca2dad4910b691ac62c5879f080a100c4a488f5036e270435880cf13051ac62d59073130615ce7b5813f0ae508fe202840308fe233c4a8823f0f6117f64c1853112fd16d64e08531137d14a63f485b50b161e7c0dc8405080614a40e7815929222ddc1c583ab072602ac3ac8ac70f5e252447a81b702de1afa294c0710a5e29dc29b85fd02fa2b1c1c283cf0d6214a421589788a531fa42da85290ef61f344ad894b111225d2358d4b102fa0534a138aaf035202840448a5c8bfb16d42c5879f080a100c35885fd22b2509c0558969036e23d42ec88c9090225ea358c52f0d2a17f630d87e90b6a))) (q (ReplayFast.packedGroup 6 0x34740f78c9b012614520f7cdf10b2a0ecc1eb87a10c122b8c6748ffb1ece0484130894907ce193c9228d75065e1aec886817d1bc500e61d582050f8e0ffc404870303de00e464f85950af625249228c3b07ce22d435d89428073024c15c86a711821f1c16b8309007246e215cc0930a2a30f20f7c3ab040a1f1c1ff88090e0618245718931012641b40f78b89187616c42ca857b129249141f388b50d76251c33382b91299199e7f58ce48b632e245e18d2119da02c415c887d1af216c492d41ef95c618240e081ef10c220b4a2b84b324110eae10283ff075637bc0ea869d04c61c3c33380c48e1f100c1e38665019a072ca18813f117d1a763e388090e061824571892323710eae10287c707fe1c0c1d58d1d0d3a24f40f28bbe8d3b37c4571870f19d10eae2de83ab127a07944b343f581f200921d5c7c710121c0c3d0860915c624c41fa81e5036e0eaa1fac5bd03ca259c04981b707ae1e841b991d3126a0fd44b489130d3a223c67b4969a84e053428281a68d3b34846768d4b0d3a21f24b3cbc3171a0ecc44743ff9b460ffc64e4965924a2f024acc45d04760e5c0b98179001607e49c949439fd6325245acd011c2222d23d6c3d71efd1dde17283690f590ffe102816d07fe48bc20180930a2a30ea201c1e517810ffe3bb894307fe37ba15cc6dd05ae1fbc15c43ff99c630ec49c83ff07ee2f0468f87ef0dba256467582b984c20ae420149598fde330435580b110fa16e445acfeb1ad50ffe3f78ce307ae0ffc45a8d1e929b3fac68c48b5916e4a2c45a92450fde38444a38ceb08071aac20149479fd62eea49cc3e718751dde3e38e6d03ca1f1c3bb8939177d1dde0f285bd03aa024c4a18ce3171a1dbc3bb82d70dba098443e81330156522a4a1c7c712734f9ca3b82b190160ac2491c2d919d523065f88515847603f40b9817903f2044a184c6dd05ae46ea102cda3124608141848def0d4e37d2184c9391bf237cc381851504c60c2461f8519846e1d841f580fb02e605e428c81f928610c2613183b31302253c44a894705c235ec4a183b31fde17c44608ddd1a9a07f43ae83690611251e333894383ca2f12170c22b1d221f041b982e08a2b37e41d98df30b2a348c1e982d726a60d9c49e8bc503ca30fc1f3845d047635ec1c5817302f20da465085151a9924f61e3893d0cca03340e58265027e24fe01280f9022524e66f793b911160fcc49c82d71a3d24ee0e58131261124e60f2880d17823fbc2f889378c2640ba102c9230c122b8c1028df30e06202467782d9237124ce1fe8936925f24cc8dc420592461794102892f040a33a468e89231be22b8c445870f836e098416983d30b2a1e7c1d781211ece1c3c0f2894912a22efc327887f05ee517c34e8d46926f0fec8c6493585b233b43fa893387ee474a102c9230bca0812452c081004921b61738ecc840b248c571860904091a76055942687ff049c1ff82d7195908164e1880d126224b410243f39f9a30ea102cffd1ff608141d5cac10d3a3c741d583f28d3b0dd48e983f51a3e37d46758bc10b2a3d9c452942687e7352c65a8f1d024233da1d5cd1f075a0b5c98388b7129626046768fbb1af10816049906d1ffa3fec1b991d307ee0fd41f9891323a60fdc1f48b7f05521b6c30e83ab042245bc016820510da4f74a2b84b323950eae6a58cb519ee0eac13084b30e1e515c016869c922737d46758d1f0b2a15ec1308912926317ec8dc492f9f9a30e2170c0f701e20b84012492d9f9a2492491c9231f9a37da491c923124b079461d49238ce22f020a0c14102a200923afc08126a1180e2d6926527ce0ac69f782b10f3517ee16b8c5e84cb09949c940a98a8602a226ecd49026e376a1dcc3b90bf511f63af84dc88f311f423c936e85b708ec07e82db0c061c7c56c491f8ffe525c99186f710f2180c9bc874301f24b1a48ac6ad122a4fa248ece4927d1245e35693e9016224564c3895092271c3ca1989489223189c255490d871e09a456448fd9c624b543a248f981fa0462478c1b9078e1bf2474c5950af51e663cc8d888c5b18b43a248e78db608f217ec2d716a50a861e585ad0ff61bdc150928f10f21d2c17e86570e85238e5f982d917c50b3e07f822b059d231613488c491c30de46e648dfa18e357228cc0fb0a3208da042c0f90109235e35d8c0491a71aac6d547e9812e0472042c08502351bd63f487f7179d08b637a822c919b08ac12c48c9a4ae2cc2462c3e5267d230e25a8c409183098c359429987ca06e41e38263019a49ec14c85b5068a0c3460b48bf81e203dc01240ed800e03b2433cd5127d232e23f4cba90fd22eaa35bc5d310ce1adc3fc8dfc917b03fc37d8ebe802f03fc00b430381fe1beca558302916712d448448a78d562202452c0ab2805220625a848511024ffa242c58911a222cc24248998c2a0272319c3a10e810f861f087a11f75145610481f919ba18cc28a488f8fce3f22202c7f508090d4e00a83528a8b052c2a2457b8fea15ea0b0c7fb02c11c4e39387128e6b00fc39a46f387ca1bca264c7a70991222e3f68e9a8e071c0c6d048158b421a2a336c4570cd91f06131842e84eb1e7c13a4383875e0e0a3abc7f5102913d61e584f48b970f4c1ea8bf484e71fec04683c50b9609cc2b487bf0d7a0bf40eb87568f331fdc6ea45cb878a09cc3e0457b8d4e) (q (ReplayFast.packedGroup 6 0x2cc42b680810302069c1ba8c848edb0b14011876d0ff61fc43e18273188d1fee3b687bf0e96008c0f587fb16d20f0c0a681cb184e202c3cac0cd0f29202e1e1814d039602ac48a8bec8ff73114a3b8e408fe74df43c647bf8f7e008c0f381e90f062e9a3e1cc130fee31123dfc02318261e0c72046ef81561bba3c1c7d722b21d42162c023058a1e0c62081e91b511e0e2e9888b0ff21e0a162c023058a1f0c0f48c330f8607a40f587bf16d11f0e6cd90030f7f0f0c2c0816b284e1a54063854908291e0ea3b90028eeb034414e43bb87761aac058888088130aec07c80f308111db60118c128ed7171ca2847658eca0b5c1698bea8ecb304416a8be4858b008c2e98b4d0f2a2ba43a8947722b2182440682c523711d863f988b28eab0b9c1e1814d284e141414744098812009225bc58b036612dc8db474b80462fd40f48d0e8e7b219c6a047038eaa0bca011c0230e6a1c0a29acd9b0a6a360a39ac0fd1fb6320a381c023165d08c61188d54881f103c81545fb8efe2c720b7c16f080e0002011c0230bf607ac5cc849b81fa173c22e823b071605cc0bc856d06a609b424d46bd81a2528c05945b195c21e4a264c3c50b61103e264840f074117ee0118fcd00461af42fd46f5822a375a377c3af05a639ea362c7f103d62f3235ed47703d603f435ccfdb16f117ee2fd83ab004517ee01181eb0bf61fc42de86f48bf707ac2de8bcd0b7a07ac5c381eb0bf604542de81eb01fa3fac1f3869d176624745ce469d9fb62dd208acfeb022917ee2de8bca822b03f42e7823b02e605e408a45bda4ca509c06380bb01e904563b9856328e2045438f402380462c222d8c76d120e3a0440545a58fee3542011cb11004651dc8624023a18a008c43d9159284e02ac5ab857b95ee24545a045738fee2f2a29cc77f0d763fe422d440d8b6a1342059c0b30f2504a61da83df04e9038e0dd87a507de038c20692370252507a288c5bd02d21dfc86f4491854e0b221d4c08b033e15ca197c7e507d232dc44543199f9a1c0a17dc87f12a222ea159c6a106710a0e9c9893e84eb0984354879f05060bdc13a82b285071e7ca0882fb1d520a0a160c06909510ade00a801103210a261e683a882530b040944189a0a62d8c2229044805300a41ad40ef990217ec64d403981de00e43628189065d0a1e1d58c3a846f06bc18c81a883bb05fc0ba81f88313034476840f5801615a42b392e103ba0e5407a878b0a2204ba0bdc0d3051103ee068853881df33ac6d1869d1fd600e435c8287078a3a043b587650d3a03ec077817b07ae0ebc3d087c30fca06240da8d771bca347c35d826105a6256c4af87ad1032221464e832d056e3f6a07dc0fb07d608dc186811b297e022c00543898156528a0c4c287078a1ae40b58bc082f700e414383c50d72080c6fb40ef85ce52dc0bd818906e203bc0a0828f834e08660498218824b049414742cb8df60b2a143cceb1b461a741c48039050e32740498fdb294603bc07a80cb02a612440058b8103520e342758e808923169424844dd81e252fa0a1c2ed02864b8a1c4cd491b461a741c492971a3d0e2635e85b10d3a1cd478c83b5007209845e081b51aee37dc2bd84dd05ca1e843f28287071216a436188950ddd1cd601c87fb011a10e420680e315721bc40b1874b0c920a1a387c7611a3d1af601c869d296e05ec92d818d0d721b0c19c81110e9e32741b983ff04ba117c2a946b99b460a1e1438dce8d3b16c44b28da28ccf171c302c8490ac517a619c81f50fbd16c6a3f832f9b9e0cbc6d144918d8612422cbc2d318bd12462b184908a3302542a781b08a2b03fc55843ff8126497a1f9c3bb28990ace16a941a810704740418562807300e46d1428181f2158a01cc039252e145204dcedb05660a0201cc3f307fe00e461d81bb0b521e8c235845d01fa173c7f5823b28e20e2c2c18173281e026c26843f387fe0fca28ac3ff1875124624a841108de0092201c09325d50ffe1ff840288eb173407f8ec280ef10f403b43ff879605ac01c4043879616b4a008042875725640458514865f0a1c917840318760c2c64e4287850e0cbc94b8924865f2f042d683cb24764a1c30b808101ee046a143cd1f050e0ffc64e809303ca4a6461d4287850e33aa185c09325310a1e1d683ab07a600e419782d304c20a1c2cb80b103ca37dc3d0851905f222dc0a287e50f4202c40da82611aee30ec17284750922376c35085a50f064a3a143cdf70b6217a43f283ad05ea2f0478e8d770b5a0f2c91d879b1ede04c43ac8287061517a616983ad05ea2f0478e8d7718761eb41c28de48b6337dc3d0826105a60eb41e981b70b621f945e08d77250e4fbc17280ab0d4212422d8c1b70af70bd478e8d77028a0f8445b428784c20b4c44b889310fe22dc143860502890eae1d581e51271146616983b1036a214435c81c487570eac1ffcbc128ee35221d5cbc105ea16b41e5923b250e1cd430b88f719390cbe1508bc103ca1fec70542e9996e0e2c0b0c7fb0dee058439e86bd0f7d09ce3fd82e904e50ae635e8774840b0dc443641ef87660da417f91748073373c6d182050f8e0ffc4048703075600e40f78df11872165460487610572378c6ba8ae30bd21aea0f7c1ef057205b45ee42b984c614620f7c60915c646e416c8f7280730eac10287c707fe202438180391872) (ReplayFast.packedGroup 6 0x6cc3d7887d0eba2fea1efc3e307be3442298ce9101ed050e0ba814289931dec47344b78126531a239c04f17d90f768588b6d07e50eee3b288e2876f013c08f8bfc876b013c81b423184622fdc0f38b92846307a40f58b60809f08c41f7804f076a5244020836a84d3095c1bb4231809e09a41188b4d0a86131c0be81fb023e52c40818153031a06a40d58753011e0dda0e3c4c70a86071c38d4269876e0f741dd8231009e073c1c593e70b9e39c413492e108e6057c58e84a785ca0da44584475a5c20b941b484a688e72c944648e4916290ede1ee83bb009e524405593e704622bec5a28b5b166624541db43dd801a0eea1dac3b5046221021e7ce711ac90eee1dd823115ed0eee1188b5904d208c455d83bb036a08c435d895b07c24a5c58443bb9ce22c721dbd29716150ed61188aba874b44148fc84fd23bd08c67e68231074a0f9c6ae43a5846207ac02786bf07ce2e72118c04f1fd61afc1d2823103d6366a118c23117450e961d283b50f420f7435d895b077606d494b802305ca0edc40c8d0f04c2333a1ddc3a5009e1afc5d343b59b620e961d2877f0d76257444d92970046198447d43a583d6013c35f8bcc846307ac5de4157875a0f3a027c157009e18ec59b800d074a08c413492971bbe37245828b1915e62c9c1b48120874b055c027941f02be2cdc1f784390c764a5c0118231169a174c0c2877b08b62394475894b113a222459888fb163d013e1188b490462055c1da9297074a0eec5a6817d0ee2052c020804e8777008c7388b1d0d76256c4a5888916ad0e960ab8231074a1834a589287079616b456480a528d204fca6087a30376047c2e985cf091221bc33a802f05621e6c39b911a876b08c45ac43a5801a055a118c49b02ad07561b48b9c82af07540ab83b50749055e0ab843903aa08c494b83a503d62d342988023026e13140198aed164a2cc45808f1107762cb20abc1d502ae2ad41dac1eb164d055e0ea8231074a07ac08f85d515da2c3459287a10b9e4a5c92d8b01162a1f6c0ab43a5957607567e683a5076a07ac0ea8feb1b1507561da81eb074a36540da811f1a664a5c1f38d091aae075471643b5874a2ee47f58bb51742047c5cb8b83076a4a5c1f38b8b1736100616983cf86d21eb21d2c231175e0e940f5811f080211cc3d08475252e11747f583e7079e36146648d0b02ae356223ac023181234d2239c4011fd6367a200c1b50b6614c42628db10f4209a409b83e70476057c29c8d55197e42c4427885311ea23742ac43a587ce0e9407e8feb0d390e9607e823b02be2f3429c8fdb16e108c608a8841022a2aea0eaccc707c2355a08fc11f0b0a499497b811f0b0a49942c4858d17660bd40ea80230462047c2c29265114908c608f858524ca393a0eac11f252e11d42c292650b0e16342c585d303aa07a423984c9109907565b584c916c9047e17a82690f2a456425b823103aa0e943aa947722b2047c2a4869483ab075425b87950b02509c460823122b251dc30481d517da309c2e9880d01560bd43df93e90d5a254c24284b50802304448a874a8f7f310c3d986ab241108c611887bf0f2a509c05592650ad6159c25b875522b251dc0ea8c45184e075417a93e9129249149ef874b058a24545ff47bf8f2a160425b81d50f7e2306297869506ad1efe3ca9477096e1d548ac81d5124630dc5f688f70bbe230c61347b3988612d4614479583aa2e7a3c1cb6703d63042320c2b724e24a8407044b785ea09a425b45d5957a07ac59942b5856a1aea25bc1d515a109a694b802284632fb40eac1e9215207541348231165e17543aa8783096e13e408fc6f7023e21e485b8740896f07a413484b7046117560f490a904d208c4a1385d501560bd466784010e9619046d445d584d207a46d744b785ea10043df442f896e0272118d0a90b0207543c1826903d216dc17a87b30eaa244c1f185d5058a1e5446f87cd12b6252c118842f1b21175613490a90f66244c46087550b0207543c181e90c12248c46f87970baa000c6c78cc70d52364a491c6950a920e922eac60907c616dc46f87970f9a000c4ad894b046210bc6ce85d51b31244e0f48db081ef226443380f7120f158c9e48024920303941ed44ad837a132c256442f82d214e2134d4772151083e04994c481e30dd4173822b1d223984107802501e209a4217431b87860dd418d8007226923de4808903248a252c47b93e91802308435d8c2a91ef301c62486bb1869231635686a918490c6e1ba83c305ce3a4418d8e6119a20092460d4a524c91d561b88754916b4a5c60948b380824b4a2f2d49f28ca196c23344018ba610042f2431b837e23120b3c31b02cd22962c68ba6913309a4078846f017e4a9a44bc44323c1224e880850123ad19d62d6886f0ce9221656d86bb15cd220607c80f308220092256c7a50b9a12b243ecc2d03662f9a436c68708cd219e08d81190102158a430caaf029a509c05d80c70ada034c04081a69017022c45247fb825606ba320c26105aa19040d942c5858a008c3df81e918651efe1628d9a8edb02ac48a42c58eda07a43b682c50f7e079c5d387fb155e174c9329477284e15ac188856d0dee10dc71a47fb906e09cc43d47bf8eda16dc3df802303ce2e9c3cac3c3029a072c3fd8d890f2a2cbc66786950a5e152444c47fb878605340e59477155e))))) (q (q (q (ReplayFast.packedGroup 6 0x2f1a071c0b30ff201f43f285d3111612ac18e8de908720fd2059c0b300fa174c445947f063a366c21c9002816701f418e8d9b0872174c44587e50956400a03ec07d063a1f9405981eb03d20ba46198e5d177902ce03e87f7063a37ac21c845a80fb0c743f2807d0166140c43182730aaa08c2059c7e509c2366c431826480fb1f940b0850300fa023410186490d860e2c316824480fb0bd43f28161016601f41e6840b01c6120a03ec2f50fca05840598ccf0a0617242ee80cf02d60e2c1c78f9d0fbe11b4378878502f60b7c2f4882700fa481413f909282c30bd42ee85db0fca3f3437b8cb70716140c0b0948f0f86079c20581cf06a6209c36a84b50829140e18e8d9a896b15248fb43f583d21e0a092c3f102490c7625a831d07ea1fe43f881eb03d21e0c7e68bc8896b12d418e86c507e90c5618a8db087eb0c745d3873507e908c6011823085971bec16580ff24a513862d28d38896b12d40f484b503ce0c745d344b5896a0c747888b9e896b0c742058e7f0907079c3e1431d89061f9418e947f095748bc3014483863a1f9425e879b07961c1c943447d88fa120a18ec7ed0ba60c7418844a98eba1ed218ec283063a126c22dc1e90f850c763cc85890fca174c254831d065e126c2e686f710f235743e1877b1b5e06dc0b485b30f3e3644262845b11ca23ac455885f08d20f6c07284aa863b05642c0831c895313e43f285d3065e32dc43c8ab90716073c2094487859603fc37d84a9215e1d8a242c0ab06f102ce06886c70f2602cc243811c8813121420444b181560472256cf910dfe0912242c015039111fe7e6809c87eb079c93440bd817a0fd20e4c4cf039111ce1d58b68886710cc49e803088df0ecc9af4433a06e0eac018441185ae055a1f1c59107c50ad63bf82b486131fbc184440b8ae62e9a18ac4f911bd07ce0f9831485630eb4158431b829a0c6a1efc6b71cd90ede2d184ac876b0f541ef439d8be21d52162c0f90ed5099617a82c4825b04b438140bd817a099218ac39d062904e63d3813885e7186400242c38586264413d8b428587457416191a8854305dc0c182f2851b024ca518fdb03031fec0d8411f812a42bc08e80a110d1021604a8549215e047405080c701a606a430b843308361a04233404f988e235c61940318062333c0188b2f006213841da804f023e174c04287ab051a1ab41db82a1012a06cc36a8827030217649028493023906060d988270daa152404a840b242648640c0873b027e42bc08e846700d615b2150c09d054210bc85142a1a7d22544467895311a21ab415084b1121212142db80ab2922302a1dbc28d010a00c41da804f023e11bc1db831d17a2104218ec095029e073c782854f0a320e2c1c781a90a0a0ddc343831d0e9e5364a3384208823047c02783b5006202143d5858b051a4fa44a4894f11ba11bc04a885b1826366c208814f1e0a153c28c81a90a0a0ddc6ae89011fb510464138d91098a135a1dbc04f0062021414683b70d5a1eac27085d30c12203420887611b5111be1db809d0a6a18520c0c549012a06c40d48177030606041bb856d0fd110be0a78f05018e1f8a205c609101a0d5c90b854308150a3601884e11b110216018828d1b5e0ed4a349287010a185a205c6d5104e48b2146c04f013a00c42708d891b5e00c41da93e728d24a1c09880ab051a36421dbc5b30b6e30321abc6ad11a500c60f4803108e506ce0a783571e0a102c05d80d2806307a4018804f15a100c60f483b50366013c23f8357185e06cc23f804f085e0edc0188bdf01264fa44a988d112a2233c3568589054211bc04e80ab0a9224541ff81af03520d9c09886010a2a2fba23fc04f076a06cc217803117be4fa44a988d112a2233c3568177030215b4a488c2f08df0a843f4809c806300c40278c4486af053c2a184c7039e3c140d581a9071a02ec04083a8854312c42c487b10abe11fa018c3b509c24f9c018428d8b1212c429b828d1206177c2af855d0a050a3646588db051906ce0f4804f15a20ed4150814f1e0a02ac1ab842f009e06cc2378c44885f138402781e9184d06ce1da82a103660fb40e7838f28ce0d5c42b81b286af0ed49f382a183d2013c27081b3184e0d5c61982a109c2013c617804f023e1f442628c45085e1eec98c446f922a2fd2150c4e1009e1f441da811f00862b4423782a1118511bea34813f047e020494380ab17fa0a842d985df121622e44828823075e310416c86ab0e66229c158866b17ea2f7c2ac8c0485630f4497341b38366013c58b41b3876a138402781e903660ac40a793e7039e3c141c5838f01563114613891528ce2fd2158c1e9009e138408f87d105620d5c622842f129e237461787bb09ae1314619442fa7d214ac3de8bf8856319c41da41b383d20ed40278c3709c2174c0d993e7101218241588c4108de14bc2a7842e88df1aa490b84118bb24822158c7bf185106ce0f4804f186e138408f85d30fa20ac44048609082206cc36a83570bbe1ecc3dd88c5245906ce3e883af1206252c0d98c448823307c61686ab096a4822158c4e1076a047c2e982b082f7172429c87a50372150c5bb8e9708224e8c237817a8ab30dcc46645398796080a270c4e1165e013c58b84e185060ed21f1c75d11124c5c270428382d60e3c218813f1ed6033c2eb9393050602243f941b3823e) (q (ReplayFast.packedGroup 6 0x8d601185f9007108c684d916d0462339c6788cc3082232c2102c20517d908c63f78cf0840b07945c341f780464f5c01c4159801a2d34a588159158d07ae19f81f28187053c5bb94910a8622cc7b581a920e6030c06941d78132062a09cc5c907da0b74164826b03ad04b601186d50c264752082c023190104060118dbe81d31084160929c81cf07cc2d0800d242a2d3206ac023126d02963f586ba801b0034a4181f2811b0c6c102400d801a2c42043c4c50b2212a2006c00d0fca010ea0681f28043008402187f50fd637f2021cda90fce36c2010cdfb1c021fbc6d7400d83e60034010865300862cbc0438b1d16b22b442e283eb08e9021e00686530119010e01081f30b4247b400681f307ca010c5ab8b49103613143ae8591129e23742d092f10a5e135a021c5a103720f2c9f391d103d6200448681390f360ae49f74021801a00840218087252e0292043c043010e1eac402802103e636a46ae8db10d76256c4a58f33264e3622043c043004207cc0438b57001a0414052cad1011b2c743bb8b58810f010c01081f3001a0a9418a8daf1aba36c408293e705ca16e435d8c131b2214444ae8169098a208428485070a6603a2021c1f30b4251d43bc81f30b8651d401085a1001a2d5c021808d16921d7458e8ad107a20404043408d96920f542dd81b70f3e1e940dc84c50eba1644444894911ea11a42c1812d11e2021e58e8b5315ee0da43ab404383e60084a3a8b570f3e170c2d0800d0372364426285911112252445a885b1aba06dc2dd83db11ea039423484ae804307cc2d0800d037245b4010808700861eac40286d515a22d245ac85bb036e1e7c27c84c50eba1644444900b1292491447a86e108d21dec57285c11d221bcc71240878b420292021c1f3011a010c9438b5680872d5c01081f30086021c572408d801a07dc0468ae4814b4f9c2a6880526b1021e00684f91d220dcc05280d5010e39847db80e70ab102960068e9107961e8c1f285a109f206e44868ac90b6a029426882ae811b042c3e0402183e645b456881f30b8616842f581f3011a2cbc2dd8235001a13e457b8b5304be0e341c782310a9a0082118c3d51036252442d823115c9097e35482d90b7606dc2e187a5001a0f942d084f9037222340e7923b01562d2409f84c50eba16449428e8308d2097c2068582846b07cca3a8b5684630f9411583730f0e0d6c1ae815f0e0249e40ec408d83e6003427c81b9078e07dc33286fd003602320c5c023193904960118d76815f008c67540a3804630ea006c1f329060034588402f8146509a00cc0231a910036006801903e600bc5a3854d1a2d003601781f309a6003440a8480803307cc00c85a125e215345a44019824a2cbc00c802f03e645b43ad84c50b424bc42978033031622244a8887f07a63de41fc80af198505661c58ac4803300640174125805e07cc2e285a1024a2d5c1e5946903d647442bb8ac50dd904960f9802f024a1f9434c4125965e07cc01781590cf600bc8b681e909f21e5c57491c1100a049411841598c762d5a057c13106021bbc0e6402f95a207cc0578b2f005e2d6458487eb046a15340ac949115ee02ac48a937b168108d60178b2f015e2d643f585bb036e07cc3cf82f510362d244a4894f098a1d742c8924511ba23d440a85c1286e11a459d86db0a660d3c88784da815f2b440f9801d165e07cc2d0802f102a08d42a6815929224dec05780ab0fca15ec584423587aa06dc5a98b4916122cec3fa82d7098a14cc1fc8033025204c441f8af6845f008c76f41e78b221d7423d84df0999036635486a7198900be5ab81f327ae2d5c0178b0881af008c68f402f965e07cc56893e701b200bc3cd93ef0f8e0bd4a5c93a906122d4a017c7a10b7606dca34813f0796223405593e707a61e8c1d687e516a60b5c490895b12c622e498381e715ee035c0fb802f024b055c58e402f82fe1e842dd81b7075a0bd427c82d7124225844b18b41169222e42c784c5260e22b457283670b8211a411792d1005d0366a3483cb111a1e8c0dc80d904621e6c9f79475024908c63fe8b5881b30f2c06c8b588407008c6ed41f380462d420f5c8010979079e94588e0830f008c650417b804637da03ec0231be900c66d1802380fa008c21981eb157600c403e802308662c5a0b7c38b25c1046607f85c7058a11ac302811881db098c1f285b5061a098c1f285b5250608d40768345053505860b781bd074e220414b40e3830e149a046c36509ce1c240f3403180460064018407d804610cc597402382f608c40b080231826038c046807c83cf07cc168408da8ee079c101407d811a01f45884023811a1f9460c8022848b029443740c18cb60d8200cc265027e1514122801901810996332836b072a0f1c0e585fd247509162e7814b027e1514084826c811b0234118c07d106d080e03e8aba83d317ec5ac408d811a05ee03e8870811b1f941cf80e3011a0bd403e87e510f21d443cd84f527ce52e20b0c7e5073e01f458b40e380fa21ea059c7a10f3e380203ec0b30fe201f418e8ded03d607a45e68385188d02ce03e85d307be0c4418e8d9b016616a43d18e9508d60b1433340b3863a366c0598feb200502ce2ee85db00fa1e742e983110fca1e6c9f793e7250e51a43ac86a11b2202ac098847c80fb038c05987f90ba601f444581eb28fe) (ReplayFast.packedGroup 6 0x82c91c862b04ad03f62df823b01fa0a7c2f541458b8a0b6c0a240e38f1e038a0a2c5eb1f9a201209ec30d054e0b3209dc62b247104ce3d387a902c504be31886de825311c43484127871604ea083c023178102ce24c850e816316643cf81b503cd026e00b8030810f4bc407f8ad924da42bc08d80810e3d005e011801700b62f046f2892d004637dc01c831103ca30ec04381151b9d021e01180391bea02c448e89150e1e35da02dc03328ea00cc00b8fcd025e3f3402d825f010e026c0f28c45188216643fa82d90d5222ec4aa88b90562301409e8953104a254443f82d9075e02c414281c506020e0a04dc1b5075e09c42e581e517ea31141dd8c410fea041a043c5c3281619cc0f28c45184e2164617405b8b862e645e5805b178e021c5c8909b16d20f5404d81d50eae19cc36c409b97322f2c5e3808717220b3c5bc40878d521fd41e982d304c207bc17f8b9d116e45b40a28b69036e04a202dc5c32646502c339852f1766021c5db4033802e00cc6f68bbd1a8a06d40f28c3322da426c6b78d1b07c20b4c45b82b10ab61fbc6f587e11bd100ce00b803322da426c02d87e1013602cc6a98d291b0237f4169812705621f94374824b1bc20f746eb41279a5237f445b928b07e61bd2059c1b50fc2426c8b680b30c7a16e484d83af024e10040ab82d91a49049e84d916d045235f468282d90dba2484130813312b60394945916707e605cc6b38c7901ef158ca1840b38b7221541d78cf91a9e34c416982610fde1b74490867f0f5a257c196913a81370ebc5e68b99173a2e445e387ef0801016e019909b22da005c1d780b308ca026c0da805b1aa638046948d811bc209841b482e507b20aca02dc017006645b484d809b08ca03dc2e2805b0fca1d9c16d85ea80b7426c2e2916d075e049c9dd852f00b610041368d2680b735fc02d8d68824f45b411d815f094e359c6bf88591ad103de8b6942d1aa234c448e81151a81026e1d78bcd17322f2c5ce8b910fd61002019c0170066167c04d80f703ca2ff462393d718820b643f78157180a049c09ecc270a622f7a093c6ab0b821a2c12086730966408461740f7802e00cc04d81b5075e172c07b8bfd188e2fd42dc82d304c24f5c62087ef124219fc30d895b12c6039494588b9024e0de42018bde81ef005c01981e501372f345cc8b6901362e4407f86b8813706dc2dc83d70b3e0ebc169826127ae2f1c27687ef124219fc355895b12c62ecc94588b901360bdc0934033802e0ebc019825f01ee121c01081e5188a3104623859905b21aa445d83d70b72055c9a98949180a0d9c9228bdf0f9e13243e6410784ea101207bc5cb04be02cc90381e5188a311c5fa818f0b321fac1698261085a0be41c482c6806702cc00b8271179a2e645e58b690fd607e40198b91020e2f1c40282d90d522de474891b901ee1822083cb99179600cc2438b90806706dc3f583d7075e0b4c13085c10ce62edc1fc8889129225445bc864f10fe1214a514017840a008c0fb8017178224b46fb401784d607dc00b82970066041c1d58cf2820f426c7e687f522da215438688051b0234a4374836905ae0fe46f04033802e07dc1358297020e09cc00b81f704d60a5c08382650b861fd433981e5185e04dc26288890066254c09e8825013a3e0c04a84b0820f2e1c5e684730b86041c9dc8b90820f2f2c3fa82d707aa2f2c33986d9176e164426283f911120d9c0ea894f16f22374049811d03ba041c26b429783ee0a5c1528fcd075633d2159c891070d0a9613281e5123e310214bcbc7123e2f32143c0950d2109ae0fb8b991aa607947e68bfc83ef07dc102cce7177a07941d58c3283ef005c0fb82050f8e1c34402826b050e33cc1d58272850f008c3e3870d100a0a1c14b83ab19d50a5e2dc83ad0fde45b484d824b0dd209b4682888f1acd0a1e01187c70e1a201449285b9075a1fbc3e38287052e07945f682a51292491402782e117bd0a964448f33106a30bc61386a10be641aa14bc1e517e90a1e3f7857f111e256c0f2894b17da309c41a806301a20aca135cb8717960eac5bc83ad0fde2da413581f905c22e42135c023178216e44479327176507de01181f7178233ac0f2828683ef07dc102cb9904d632e20fbc01703ee339c5c38cf3040a07945f642058fd645b42e2909b198619cc13641f783ee0eac09792070d7a0eac10287eb188a07945e54205890e0a5c1528bb7179616442628b79040a14bc33c42a58b721e8413981e50b3206d46178c2703cf04dc26288891292254c47a882503ce3e0a14bc29703f22da214bc27304da0794602427383ca3112136c1b5075a0f5c3d0836905ca1dfc0ab86bb1dd6256c4ae8d171032226c19e4205a94607741ff41f7978e0eac0f28c40802f07dc1028017173209ae1d5825f83ca2ff200bc01704be2f341d5826583ca311a12fc02328ea00e200bc0230072167c1d591ed002d07e65ce81d50f71005e00b812f986607945de4017804600e42cf82310fde03ec34592f10a5e097c132826301fe005c9778fdb02363afc04081a10336388438f81f9072a4a3409742658fde0eb40f28b91176e2ecca1e82d7098a163c4ad896311b622e426c84d7060a4c1a12fc7c7185e2da409b84c50b26136446c9245009e384400b8bf4846331040f28bc6840b32e401181f7007208141188fcd19e9))) (q (ReplayFast.packedGroup 6 0x2012116c5c10a964eec94b822c849b17043b18349084217d45a786350ce64a5c358822d856e106a0e8c1cd0e9a0d2421087630a2a07ca0e6c1cd0bea066423381d1013a03f459d421f8d4240e20e6c3490bea066423381d1043e057c08081cd0bdd08061f693d2839b0d9c0e641d18bea06640c441cd8fca37040808dbb1aca1ffc15a8dc6827b08b409e418f8f4a08020b5c1e5059d04861b481f2803b00743f282f7281a209c17f837f031d007617f882702d60bdc0c783e717320b5400e8121019e10c40e68899023a04fc40541cd8862033c94a85a10b8250349ba878d08d644fc12688310949048617b9295197205ac00e8d530b420f540db8d5107661e7c6a0873d12924914370877b072633e448a8261024202ac327836726ea07440e682e30662065c1c5835f1a610e4e17b816b0b42485424342d5831e0f9c0738b9882d70bdc41382ff031e05ac16a837f83ca2e6216ac5a1270e1544240416b85ee209c17f818f100606dc6a78d511a8616442ce9215002e033c0b5843110964e1c27881b91ed60e4c65c8551098a16ec16a86a9250a1784234837e85ff0bfc5cc849b01cd0bfe0e0882705fe200a1f3c1e5104d0f36035814120710ef61d983bd04bd0f2ea0f8067246d09c60848b4c82d305a413842ef83661fa4067808480fb072403e405580aa495417743c58072222a1a7c3ed085212420a6c37102990206040834e831306241e583c5079a411a1f2cdfd221635f21f0c25d2756094a1efc60b10d50f76896912887b3154433780950303060408d43d7a35a1c448d743d38b3e00e2157c59d08d60aba1ddc22b03150c663d183ba85df19343ee4027882638c401342759b0637143f58dc6840b19f41774201862200020e4c03903e5063616980ae82133fac084854703e5042621c817d108e05f4a5881030212133c0e491f3086a0634100946f04022e043498418825b0c44403812c835b4b6420a803b035901e61b483d904be0f5c1e9831907ba08143eb807907ce3f341328275052e247409d43dd86320f641e9836904be0ef494b81d5043222ec4a48fcd07ce04ec31f8296863300e4386831887b30f4c1ef86a907b20ecc3fa83dd1176254443f93ff015623e21efc369015d0f7608385bd07ad0f6694b80d687af3fac24d809a87a700e403e43cf80624a545d343cd8796110482e43cb83120f14225843f20910f16227844d112d0eee3d2802100010dee1bd87f2831306245b18451088e47621dbc44305910e461c88dc0876b15a424f43b1959e1a7c20c43af89f613f488443ad8a1e18421d4c6390c490e9e5de8d9b03ca30ca118c2311b510e8e3cb822f246507661da81d8873f0dc43a34315a6fa105492c870a816b15ac05a42db802e209a16ac06326fa0ce2168c56b17290b36499892e848b15349ba42198432097c16b82d0847f09ac16b82cc84330b5416c81d482e705cc10c422980820db210cc45d06d208ec08a849b1fd60e541c5809b045208fc1ae8218847f05440aa8414843308640d84229832e0674956831e82e73fac11d82db03364a620a2c8df062a367a07ecfcd079e03f40808feb1b0608ec0b98229047e005c1e2859f1b8e1fbc000832305ae17140dd8bad1b760ec43d6836708ba045497883ab11f219cc1ca8197048903f6080870d100a03f40a2439b8bde1c142f342db85b64bc21c8c7ef1b8d048e11485c50b42185c0a5878b024503f607e85ee8647426c2e281bb0e1a3f341cf84d308ba08ec08a8feb075623e424d839507160e6c1c882db25e2065c0ce824500b6343a122cee5048a0c8a1cfd09b08ca345a1c8c6d30aa2167c40285ee830304440c0438f8c0e39920efc6a9125622ea085c10b00130024a7283a30722015c35081de871300345a642998b721caa046c29901190536173800d029a0f0c2c09477169a44d47428183084e0d840d38549167d0d361db88810699096e343825a870f00e440641ef820a090416c81ee870b18bc31a8744870723bc357946a86f3222c40682e902590da649e83ab06390d9638987230e3a1cb490e435d86ea062a1adc73f26d21d121a9c09303150d3e0cc83a885830b04135434580460cf61d993528583055c0f282c0865b0a0c08a831d80620c6e083830d83ca028a184c46326250bfe7f580168047008c58140ef804603ba17cc0230b2d00e6011803885ef008c309407b804601ea178c02315c50ba60118f1c85c3008c56a42d1804632b2167c02317e10b360118d208593008c25d42c180462f0a15cc0231b9d0ace011853a854b008c260429f804614f214dc0231a5d0a5e0118d5a8523008c6bc42858046363213ac0231b2d09ce0118de484e3008c6f3426d8046303a135c0231b4909960118d8684c7008c69b425f8046332a125c02318d509060118c52841b008c64f420580462e920fcc023191d07de0118c8c83df008c64d41e7804612fa0eec023097107560118d0c82c7008c6f74157804630f209dc0231b4d036e06d8f430fb21f040ab813b053a082c0b1415782ae082c3e081639d220d920abc22b06e6095207fc6c11ebd036e06d80cd01cd036e3e080db052208ac076837304a503b605081111e49036e3e080a11e86098c1f280ff01da0a6c106803f061a036c17888be81db1a84360805701d903fe7a187c10456098c07f80a1057e3cec9b18f250ba2) (q (ReplayFast.packedGroup 6 0x42ec015805921ca01340299127225200140398ab300ee20bc9ee92a512320a7c33b84d50e420d9489780b3225501ce0069029010e42ec015805921ca01340298073224d021e006902900a6449c04391290722001404486a5225e18840e1882f27ba4a9448c82b30cee386427c83650e52191c899821b22250226006902900a6449c0439129072201648728ab3056623cc419800d2052070c894408780a6449c006902900de003c22a912280e70acc479883300ed0166006902900a6449c037800d20520164894845500e6448a037c09d000901660378087001a40a4029912707220164203866b0ae23be470c86770c42187c897912b08ce0bfc245848f000a21bc24e8364810f0034029866b0c8e190c889913102ee097438a4059801a40a40299127072219ac02c82212176001408b9113118e02249ee861f123244ac33b870d06ca1ca40434117801a40a4029912707220164002866b02ee097438a91310c8601bc70c86770c3e1c341b287292256021e409913280df00348148053224e0e4448c93dd18a10166006902900a6449c1c8866b225e1884007912300de001402c825d0112444c2f2881f0306045c0438ae4811300348148053224e0e4432381e71c310166006902900a6449c1c881772226191c70c891927ba231c0ca90ba801f00340399028801b089c22b912308c644a4322800d00a6449c159805911d900361138095044e003422b9122801b014c89384fd21ca13e400782270ae2064c85d800d03ae0ed4044817120e9022607680a1069202220ebc1d7044f014c1ee42138b7e3a5a0fac099010101ce0299127078a10740398053224e001408081f50c5e0114628882d105e2354952829f09a609220fac05100a6449c85d802b00ee20bc952821303ea44bc26a829e8427014485d802b00ee20a49808053224e439427e83d483eb089c02980730cc607d4414930124aa01441098ebb09f20f52109c32b06b2084a113c053044e449a124c41b08ee0b22113c07b2261084e3be911281671a5c20040538166154402941e792324f740e14059a6020f5a029c0b308c240a4229912300a2014c8948645022e068c85d802b00b1045e12e818a8167014c894800507560dfc891902924d6066c0d281a127d644c48729121217644bc1928337060a02cc3368547003102ce2a68543024a1d8c1b0405380a640a4059854d061102ce02990290166094404040b380a640a4a3e911327d644bc9fe90bb0f020c248908325060a066c2a190e5001e0ccc14d8143110207ca029c0530009016603b88111051014e029912308be0eba029d4630f6e439422c80b3022e079c123911304261a0c113913100b221d4194833b0ca240a402990a527fa189c36790ba844f02cc22c85711df24b1c00885c10832155c92742138cb223fa0f3c2530a8e1d8a08bc249016715c477c82130166429400287b721ca40a408b847727fa50fc85d870d03cd02ce00287b721ca11642b88ef900d602cc211902927fa50fc27490bb0e1a089c96a44238ae23be4109411781ca07cc9278041022d089e23b81e680a71edc8728053044e21dc9ee8251205223bc9fe90ba84ef09dc01c880d2265107e1e380e7109603342c2893a8823418c8ff83af23d110362e193ba88172d0457b86ad16ad101632f918e8807079408344018cba07d202dc54700b50fd636892f087d71ffc3b341eb85e60b0c1d481ea81030fac04082c6833f2ca456583768103062c073819f0b4248ec1c69155034a02ec1da808087d7067c0d28199031600ec2e292e1072a4bc47fa848887cf15b478243dda24e3be42b8800506f60ea4894821322450b2621e82c8856710f415942a5887a0a9214fc43d053d0f5e21e930287ab10f421141dd887a077204ec44d01390f4e224809c878b111c04e43b1888a02721d7c44301390eae220809c875310fc04e4393883e02721c8c45101390dfe227809c86f7112c04e435f86fe0d7a1b2d16507b9038e2e480e282731be409c432388be0d920a6c39d0299056e0ad837a84b7025c12d4123827e048a0c7c7a3031d04be32d812e863f4abc01c43098c5e0c2203cc32300f106ce2ca8478810b06cc04241338266150217cc2f904810646702831f226a456c0c8437f875e441c280921086cb153496a435fa1fe478427f91ea869306f415741038206002a1a3c11b03e50b8e1b2872305c60f5a198d37707610bee17d84e485ff146c28f834085c71c8c38b8721236502ce32c80b3087504de63e8b73026e319207dc0fb01924f2216ac4b301390b3e00b8da8856b48ac01c40fb8072170407d83c9056a0b3c365854b08350b3e1e4803901f60ad42e086250a96498a15ad2b30752105a13dc3d30b3e07ca13bc70d04eb0f140f941e783ce4b2c477424d861217fc20d422d83d22d320f5c34703d641dc13c908a83d709dc13d914683132d5c5ac87eb165d04062338189013903f61c28418813b03f46e3809d1b0503f623f8b3a813b027459d80fd022a36d207ec1011676027407e8dc10fc2371484d8d1303d60eac47c876d19ad07ae08087c707224f5c13a41cda52a039a0bbc06d039a06640bb81eb023a046c0508041004907ae0e6817d03a207ac0e641d1959a2b420e6c349039a1d34210876303a2139c55c92970a2a08b45a6800d156d07460e885f903a217bc0e681d1049a) (ReplayFast.packedGroup 6 0x46c0a180f90ad902262ca816304ea11ba014c1f303920da44038311011202a40b1802902c21824178803123720b64057416183e6024c0b18369058a063c0b0836705d22abc2b187c9043218dc8d3903d075e466a0b0c1f302c20da40b7816d043105be0e4919306ea0352014c0a9039207cc1b4811900520a0c06240a983160724188807d03e60da40b780a90ef60ae405793e91292491405186e102f5028e08c80a281530724403808902de20e40f98369039202a41ad86e7070a1b5a054c1f30b8e4b540548097249d05be19681f281130724188880703e60da41178797238205bc386920d039a024c0e3907108ee0a0c0db8089013a489404d921b0d0619f42a982eb05be18ca0e6c1f3117a079a0e3c1f3012641c40db837f075e48948f881bfa29a00441b641b7854a4b2c628416f83e60724403831106d2058c1178797238248340b7872d0c5e48920c7c2bb01e610220b7c22f0f2e47040b181c90e3a1c9c1d18929000504660c5830b03e503de87580978076025a061c253031502ce2ce93b50fca11ac2e082c50d3e02cc2b14079961201e4692403985aa2d4a00fc24d003e151c2e3867326f6053200fc1b3003d00a613a880903de00a200fc1f306d200e4061837d0622201c2a1818309f20cac00f837103461b5417b90e122220e0c837401f81860df440383110306069c09885430a5e007c09680d507ee098c14283e304d5007e06181f30306069c0c780f70c96046400f40c382de17dc1b980c3021203120b7c16f030606bc28e837106e607cc1b480390622035401881ef06060be20b7c18302de131c780862303f61e4440381c7035206fc0a940c18d220dcc31780c083670d4c0f9416f83e600e41c38019100d030609980c10d1105ae182801c82b709f439d81d3040905661b98080826718bc4ab40e980760c5204bc0410239023614e8af680bb18bc111405782a6150c0d493db05420a22025c1a725c6202a017c16b03a900660b7807d0f5600642e686f7005e0b740c283e90316012c307805d246a03a407c843b06ea096a025c04b02b200c418d802f00fa1eac0b7878d03161bdc39f8687030a0e5410d404b831600bc43c873b02b201f43d5836902de06141f480a3072a00c42e682dd0dee100c3d5804b012e0a0c36b8cb304220732025c15b043500be03e87ab06d205bc37b85cd003204cc017824b03720f0c025808d04bd012e37b85cd1c7a1a1c02582cb036e14a402e402f8062056418d86f700ae1cfc09985cd1c7a0da40b7801903720f0c02581b31d7622f401741b3873a05ba02bc07d0f560da40b780310dee173400c81590d42015c18d83c3011b06cc62a808d0d3606de13789f3265906ce75d8ab90dae11ac81585ab094504ce03e87ab06d2173400c815907320fa43ea8ebb1572383c9df86d70cae11ac09985ab063905be1b4807d00320564115816f090e0a0c01883bd04e602bc3d586d505ee1e7c051820301ae0ae40db85bb0b22131413082d30d5a46448d18e8307f606ca125c159063908ae00c809a82df05bc03e87ab06d200641a9811d019e05341b9868703f3047437b848706b632cc18781cd81d2095a0b7c07d0f560da400c836702b20ddc243832f020a008c17c824b07f207e2092c11d018e046c0d4861700d608aa00cc07d03e60064092810706ba2182092c03102b20c3200cccfd02b200641bb831d01ce528c0ac801906ee0c7407380cf05de43a200cc159063a0ba4073816f0766049400c416f82de033ca51810482df02140a6412585c2049410182e50f561b5417b919107fa107c7c4879f111225244a7864f112a249c05741599f9a07ca091c5510a9a43ca005c28f039a17142d081590246455491d80c70176002c0b7428f893607ca12fc73f05c6058a126c0e7049304240e84245870e07ca11ec02d197a25ca113c02d197a0c5a0a5cb2f05fa2c2209fc375002d0376113813f0296053c06e80cf0176185c405811b029a01ac2a8822b820218bc1264227848a10c42d0868b029903760a7811d0cde068406e814c844340741d59018835b417c1d791e2805700ac64c40d99b5e036466686a906ae374a0a6d0e9006e047207bc0f70b3616742a38371030606b207bc1f3045609ec372880703062abc1b8822105ce15ac21a843701ee1d0c3a089450c5603cc347880b028200941cf83810a260e2c92440f7845610dc110827b0dca201c1138183155e0dc40a68567094208f49fc83610b5e03dc40f423d8f120e141d0422b84f61b944038183044205342b385690a5a14943c887890a8616bc16f83850c65089ea52822184f6062c1108aaf01e2024c1b4808303ad088613d880c84370f0c2bc92d915b9075e13a81d702c5079e17c810483bb00c459b831a83af0bc430482192371070e01c826b0cd2254443f836907e6097a0c9c30d006100a630482f12371007e3af8029003e03cc4334029828200a40ba806110160472014c37105ce069c1478093071600a208bd13f262a0472059c00110910226396837f18a24b2c0ee4087874a224c27f84fb21f901de18090d480e742141d8908e80df0dcc11594c70252195c32a823c80b32b8412e40538b821dcc84f9334809b151c944402b98f21dfc654400f915209f4450400d801a003c0298059035d003e006902900a6449c037800f224611540069029010e)))) (q (q (ReplayFast.packedGroup 6 0x48e091800280b7016c00141ab87d6000a0d4c3f50005003e00780028327084c001405380a6000a026c04d0005063e2068002831b0c8c001418b867e000a0c3c2af000506161ec800283030cc400140b5816a000a0bdc3b5000505be168800282db0e6c00141698da6000a019c0330005058e240800282c31a2c00141578d62000a086c10d000505562f6800282a74904001414fa776000a0a1d247000504f6261800282774f5c0014139a64e000a031c0630005043e0878002825f22a4001412d9142000a094c6e900050486a418002823348540014117a8ea000a089d49700050446a058002820f4c8c0014105a70e000a07cd26d000503ce8aa800281e3152c00140ef8b7e000a06dc5e10005035e29f800281ab153400140cd8a8e000a063c5c1000503162cd80028187154400140bb9002000a05cc7ff000502de3fe80028167171400140a38bde000a04dc5eb000502262f38002810b178c001407f8b42000a03ec59d000501ee00193bb012a19cc0a64075835606a4049808080df0804001406d813a483a032d37b00050126001846b0166000c567859d0d3e125404b937c8073000c2ce85c10072490408880b70aae045a01cc0030b82019433680b90aad00c61d583d320b100be44f8002805b000c00087e50e6100a6978800280334ed4001400da6ea000a003c0391681000e00381f30506000c00c827502c607cc0e4800d02420bc43048387237248a438c9220801b07cc1b481c900321824178827503e600c400c800302c607cc0f78219096e1c240144007820e04640c940038032001c001865b00460eec00640238c5e1a22006c01902c600340908218801b000c0068247003207cc1c3812f0046196c13a816304ee40f48c9802d18a220ac9558973237e23fc8d5802f08aa470403d919a805f18bc0038003039207cc1ac8225041e4e92006c01903e60e1c001812f0cb609d487180ef00de46e2003c029000e028c65d4007805e000c03f82430242078432d866b0032058c0f98421253a0864024806d00d2003403e810701360bd41c3801902c6086413a81c903ae40f48cd90fb08ee00b403a8007105620b495588d503fe0edc0ef402f800601fc12182470c5e048401481e10cb6006413a816303e607242e4802f0d120e1c210929d043215243e2903d23260124036800d249a089411e91be80ff000c0f08ef5068d01f600c827503e6072408980cf05e21824018c387237100be00c81f3070e0212001c003004700640f98093050d001e08c81c902ae05a41484003800e000c1b3801904ea058c08c81c90146008c0eb8219005e01f4083876f0b321aa41a2803080fb17fc0f9402f86ce006413a8119039207cc10682c10bae05ba011c0030146001c1b3801904ea058c08c81f30392008c106823f05823fbc0b740238006001c1b380230d4201f408380310b32006413a816302320d1416b802e80fb18ac0f983c7019a01fc03e402383e6008c1e380cd053a01fe1aa81ca80470d9c0f9934d020e00640b181190176008c03f802f05ae022205dc107003209d40b181f303aa070c13240a380320912042c3ed0959001ea2381f2800707cc001862b010a094c00380a301760a54149820b0186044c01488bf05da1b3205dc01903920e3c05d40c3814607cc04282530006006414a872f0fd204a205dc0190392220c75086b50d360d3c1a88028814707cc04282530006028c14a811c814700640b1800303920e3c30481f3010a094c0fe8275023204a43f480cf020e0b043b782fb005d021600181f3010a109408e4085800618ac00c811903e6072404286090bfe0312042c119018a01f600c81c903e60dbc13386b280df0724106801902c607cc35386a903ee1dd41204003818607cc037934d003207cc1c3811903e601bc03e87d7018a02140fe80190266041c00c827502c604640f981c905821dbc17d86a9005e474c8c182cd000603c419a8296810b117c0f98181023901f6037863103e6085c10e8015010501be03e801903920bc413a81f3070e075c8dc81ef0a2a32ec037802880fb18c400c827502c607cc0e48387057201f4082820d0d4e24ba03ec2b9003207cc1c3827502c604640e4938f00fa0aa41bc82e91fde02148e9407d857200640f9838704ea058c08c81c9005201f406d85950d4e035c8c191b905ae0ab41368263077204ea042c6a70581015e44390e280971d7c43380f3120d006601881f306d2028c0bd80190096121c0f9401983e6006405d8057020e0214217405780960fb437c8ea50f0a228c0f980190a86131c26e87a5023207240e080c50126031c06a8139027a0a9c034815309ee15bc02b40d58d0618d412f40c78a8605549ed40bb8176012c05181f3005214c40c3404b814605ec025810702320c3205dc1f3069a0062025c0d7031a07cc00c9491029e16040c58fdb039e0e2c1c680c70176169c02580f925c6035207cc1f3003207240ce8067030a009426584f6809707cc00c80f92922053c2eb85810316024c7ed82e9039e0e3405d81c9051a14648c4804b206a150c03383af03f245348c340f983e607740a1814f01ab1d7c1f340af8e8a1d0c08d811d09420404054c4930a9e22ba051c1c90f8e0c44403802903e6028c0f28107073a06cc05480d507ee07240f98029073a06cc054812d06e6062a054c1f3023a) (q (ReplayFast.packedGroup 6 0x74c0dc81bd0096029a019c01d0012035400f866c803b002406a801f003a071c020841902260f7c01981c100cd00ce06a80410832181c00f8389034a066c0e880b303da4b8402f8e791806246c439401d803a002406a801f012e071c20c90e902260f7c06785b10066012403380370a02366c64c813f00b1007600480d5003e1c3400e802b232a025c0e388af24b243a457080fd0226476c8ee80cf0b62001405d827905b600cc02a825d18ad007600f800901aa071c457804124b21064570811307be1d1400f80d50176070403391eb23de452c0d081a503920c9400e91c68013007c0878389008a01dc01a80ad00a6017c00480ec815b019487440098012031c2074077803e011403b8101015a028a03bc2290201011600f810f0712019408782bf0876181c555401f819a062c084801f021e074200fc0c3003e01dc0d8842b020201140c0401f8186007c0d440af81be00f405080e0803f07d406181831e6e1a1c00f8376814f1d8c0638ae1002a06ec12b80a6815b09f40574033834210c40618093034a035401987cb06860c92019c093019a00cc641406381ae04e200ac07d03a60d049be8063002a00441d64037806e02b2037c40500dd000600084ef03a639141bf8fe6815f11ac063891102a9000e0018b4c815b02b48114037806e43fc1bf90fc809b01348e6402f805e02bc8e1837f238902be1e983af239102b681383ab2049022e0e5808b219e0ebc869409f818e1292045c1cb02a20dfc866406f903a2504277809f025e143403e802d1079019e018920120ca0ebc8f54063891638c2030cae50336035402dc11d0093010420c860b0a1a43a408d802d00ce03ac0c34037875e0f4c881402fa08240fc1d590428057030c06a80f7005e016c06a80cd018600ac0d0809301162b840a692590cda4df498a8431064a2ae400b8037194610c40888137028a072486d402b8186033406a805b005e00ac02c809726fa0124651402b80b2046c05780b90f2e2b8404b937d0e7e003c25084f3005600c48b490312362089c832402f80b60354061802f00c2024c02c406181aa030c030809708310186017806300b6035406680c30026047408d80af01720f7c0a6863500c24eb439f402f81aa00ba031c05b0186018c34880c10c5e024c0bf817507c20474246811a80c7016c06a80c315c2053404b925926fa004c08e811b0092033c05f806100c6069c8a9880f0281004e06a801280b70354061805b029901b601b806280b703540618ae1034a047406188af00b501a600b8c8280b7069408e80cb034610c408d819d01aa033406190eb068610640248055002e016c1b98c8280c70334167405b8c0e0ddc55c825700d213cc3b1929d0e7e016c03783e480ab030c0d2811d0196035420c834321d6068c218819d005a03341ba8371064e2ae48b080550afa074c02d802b022208c202dc0312212436c9119065108645a202ac1a5023604740ce8b290501012600787210e4e0b8c81d83af288a465a01bc0c3002600bc1718ae1006e095c12e803986e6517201bc0c3002604740a680cf00b6320a017c0c301ed004e0618037002615d400087e500c5004e0618037009200e2007c055001e4b548758041005d003e0078013075e0f1406a91f4801f004c02a800f015a476c7cf809d035a138c0c3818c8027015400780ad209638dc82a83a9035a004c036814301ed01b606d80f7023a025c271944906d9004e0078055002601b483680d784fa0552036c013001e412c82a83a9035a38dc02a80ad00da1f94009807d0672026a036c04103ae43aa009c00f00aa412c82a83a9035a4ff41b692d5008240540088013203e051c0b84055801e015482590550756418202ac05506fe0ebc8f34055a3f60f4c8ed400f815a0154007813501ae01f4063846b005e01040ea812d00da43ac556827d122104d67ec862f0ac1035e0078055039e035c036c06d23f5035e08792ad06da010414e8af705860274179400f80aa4184317800f0826105c0628011229a035c014400f8c5e38dc056846b005e061c020841909c6064c313800e80ab077402a905f06f6415202ac1cf00aa142c71b80ad030d015671b80ad03b61d8c8198e37015a4ab432584ef205a407c06284eb09c6031c41e90690b06405c09a849710ca015483341dd86fe0e448fa837f015a073c7dc81dd0a16061a0eec0ad039e3ee40edc1d303af138c0c341d581aa03340e9c02f030e010420c860b0c0e1bac26841cf81aa033427741cd88c200da0e5c2212035072686883ab21ad00c6018904f06fe477a0a8c3d30756406a0a7c1512119043e063810f029e05320e3c0c500fa43a2011c6590045070e32a802283830e2411681b79ce207420adc15b01aa38c20b3c93d28d21822053caa9261e029a0adc0f91c61054684383ab2129046639d80a281f3031401440efa1d60c2402281b0814f0a8c5eb401d8602007203bc1c100ed01ee07381d080ef0334077807b15c901361198076803f007c21581b6803f06dc32c80cd003e008c31785610d1e0dd40e1804d0232028c0d881af0ade02e439c81510a42034c07c815b014e145c0ed83f102cd070e0db86590c5e1a3c0e0c18b012609220dbc18b019a03bc0bd852502fa060404b81d0830318bc0c040a18cde028408d41b3818e01ea06ecbe103ca2dea001c0dd0005) (ReplayFast.packedGroup 6 0xc082807d007e015c15b8641207221143188164801300140008017021e19bc1bb850500d10016000810f0cde06cc0018005031e50fc34240058002000c004400181aa030c014800500b60004002802901860354066800f002202dc0e080151ce21e5c0378066802b0004002819728d20742008c0190001003e00180c3004600b2000c00501860354066800300022014008800f038604cc87589a5056d003e00280c301aa00a40ce800e80230354002819d0186000c000880501b60fa402e8029001f01640304001800a02d4000819d032e00a406180d50006031c09c84a50386022c091800e800300140ce81970052030c06a80cd00061edc3b19293080a1b8c09c82151406221c01080010471003e01786d502d60042002c0c301aa000c00281c30046055496a40058052030c06a8003000a003c00a801b023a033c0548115058e01641ba806c8037003c01480c3019a039c0e88e71283e07043cb8066802b00a406180d5019a058c20a8413012e0744738941f15720704018400f8186073c06180030632035406680c7002a00a40dd81b9037a074404182c6800b000c06180050056001c18c80cd001e006c09c815302aa42b43e9883b0216061a00dc00f000a00ac07380030186001c18c80d5019a006c0c381bb03a1003e06680050056000c0618007063200a406a800f03823f8c00f8066801f0014015941f00f500160618003063200a406a80cd1f66001400f80c30052073c002c03723b2030c0668033169a0e4c06a905315c243a47188413000a423c007861d04fe00ec9008ab9065602448be834b006e03540618413019a00ec9008ab9006638c40078ae1000a43a4847827f20a647645a683930c3a0cac048917d06b2192c0d3403b81aa030c5708005006e104c30e864b01160c848ff830720a64b5c0198e31001e43a4847827f040e21940f891d9019a2d341c980030a021d248818071033a47245a986a3057900ce8ec80c301aa46740149053023a014457080a90066001201bc0cd1f6a3ecc0c38155006e42b409c4037a40211ac06391d901860354066802920a601445708005006e01ec0e08e7107960fbc0868c1d283e1da494e825900c100de829811d233a02a4019c227001d00a60cd801280371a3400d94148027004c073802903a1004e00981b2805308ec05992e10716507c01480030066055c01b80d501d2201201bc0650067039c05981e303da4b84a0f8e71006600d41388003000e056c07684f903821e5c0938ae9234900d613d81608067000c014941f100900a601481b3012a00ac04981a1034a04e40b982b50006050c31482c700fe048442581670daa209c06c92048053010c0e880b3013604a403e81cd0145006613d8018803f031c00a401d818a03540144017830a043a004c0c702d9000e00b8009003e2d3401f801f00060e9a00bc009018600a400480c3003a06cc00b90af030a00cc01a83710242039405187e502f619bc0508107003e01f4243803f023e0324422806b004a05040cf815f006e252442d9245008a013a01bc03b003a00d400480c300fa061409080a3003e121c01f811f078219bc06481070366028401b8585002e42bc3f2831f032a02f463f87591c06037201dc009003a030c03e8185006a0dc409080a3003e121c01f811f215e03943f28107063e06cc6d7803b0eb208dc0af804712921c941e7404790b649145ff80458b76076201fc0c303664a6201dc009003a061401a8371003e030c0838145063e36bc0d980a10cde028c03e8487006e16148578121015603943f2811f174e00ec4ad885d17fe1b841ed8d6080770efc428894b038a20d4098821e806f01f42b78371024200fc07080f507e20a2a01ac017003e00d403f8068806b058400440338066002200bc0090cde42bc343801709421cfc2498033818e03c200ec00903562d6400f83890012007403e816903a10076019813b00121f1c0c485b9003a2b943438099003e0e245a092cd1692430458880b1157500ce00480c502d22b4400f83891599007609d8b56802f0024061809910d9002600e80170012007c05180b9006600d4080873b027a4ab401b4035821e2d340408159033209443cb80448067007c00b806501f213ba00ec01f006a00743b18033255a06fc12c803b0d920d8a019c01700c9007600b800900660072022c35f010e0eac1bd81c123c900ce03e890f02aa1cdc096401d802e0074080803b006600d400f810f0712002420b80ff102d007602280470039011600b8009006e005c08c4037821e07ac0464033806a005c0048037008a093ca3e8032808b053c03983a906f6422201bc037008a42141e29010808b02741d4900e806f423484383af202500ce01a82530066095201ac017021e2b92019c03b003b005c0b780a3001203bc1b6873b2579005e004801f01aa007401594a3023a02040d080f315c24fac0028325009a005c69c401d803e0e2406a8b4900120074019813911f900ce58e8abb036a164c5a684c50a5e1f9405d80b9010a036c5ab8b2f16b207a405285b903a2256c4ae894b055620847b384690a0e1a8424a815f0816049c970401d803e0e240db4011882200441e983ab20ad0046826837f23b90026008801d001200b6031818c8023007400480d5003e453400890ea803b00b400480d5003e007401981cf115e))) (q (ReplayFast.packedGroup 4 0x2b941b380198a46023c0d8400d818e003200ac003000a2d4c0048b4111d2255445c8949248a16543fa86a7002e0f44158833d16260d9c35d80151699005e0088005157600140f28ad0802b05f4007401384f6009a007c001001d004600280e6801f004c0d7400d80020222004c00100c9001600081b3021e19bc020800d014205ec051800300120414402807d0022005400283ff01c601a2002c00100060024082807d002206cc002801d259a043c3378041001e04040068493002e0ddca6c803905c608c200ac00300020024082807d002206cc002801d259a043c33780410142046c080806b004a005c0bb817504d10046000810f0cde06cc08d80050202010400e800d0142038493192cd09260f32004c0010469001600081b3021e02843378003000a0314203810527ce03ec4344005800206cc08780a10236005c3378003000a01d401e8009046e0504189806b108a124c03e870b0209003e00081b3021e028400180b30aca05b2004c001000a01d40d9810f024a19bc01e815d037a028c0a4817b0012061c0574009800206cc087800500ea19bc01e800301a250fc4224005800206cc08780a1000a025c06940058002028c0b78003000a0024960949d0cb2027a004c001021e00d4000801700120dc40908005021e19bc0d9811b0256) (q (ReplayFast.packedGroup 3 0x2d4c3f7800104f600245a08af705b21aac00881d102c2042494b8079000e0a645a6400b80020f24269827b001205840094001800a2d5c0028017001a03140848b49000600145a98009168223a44a492450fea005c7388b4d252e006c0008b211c222bfa000c003000a031c0048017252e2d34006856b16a62d0447489551172254c4128949248a16543fa83b3001639c435d8abd16160b5c48b9307002a2bec1b383c1001e22140bc82090002455c0c883970262050487392a68003003c00080190205006e00180050012005c94b8b53168223a44aa88b90fea0ecc738800107de48dc1b58b1d00f2052c7bc93071622) (ReplayFast.packedGroup 0 0x145978005000200745a44001800a0004001811716b1000e00180050016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39333 : (runProg 6 (evenMask 217) (s39333,get4 s39333 0) p39333).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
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
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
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
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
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
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4021 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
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
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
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
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [12] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [12] 0 0 (by decide))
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
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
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
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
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
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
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
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [27, 57] [12] 0 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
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
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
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
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [53, 63] [12] 0 0 (by decide))
  have Z6687 := (m.poolC false [53, 63] [60] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h20 h60 h76 h80 h88 h96 h98 h103 h104 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u29 := Z1466
  have u93 := Z1467
  have u34 := (R u98 Z1712 98)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s39333 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3304,Z6692,(R u1 Z3 1)⟩,⟨(R Z905 u20 20),Z4362,(R Z7806 u104 104),(R Z905 u20 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5249,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2499 49),(R (R Z5872 u60 60) u124 124),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u76 Z172 76),Z3533,(R (R Z6974 u88 88) u104 104),(R u76 Z172 76)⟩,⟨Z1116,Z4687,Z1116,Z1116⟩,⟨(R Z1946 u34 34),(R (R Z5368 u20 20) u96 96),(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨Z2666,Z6114,Z2666,Z2666⟩⟩,⟨⟨Z340,Z3758,(R Z7370 u104 104),Z340⟩,⟨Z1321,(R (R Z4815 u8 8) u96 96),Z1321,Z1321⟩,⟨Z2209,Z5527,Z2209,Z2209⟩,⟨(R u103 Z2829 103),Z6366,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R u76 Z547 76),(R Z4025 u8 8),Z7625,(R u76 Z547 76)⟩,⟨(R u29 Z1473 29),Z5093,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2326 109),(R (R Z5706 u60 60) u124 124),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3020 u60 60),Z6512,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3333,Z6766,(R u65 Z29 65)⟩,⟨(R Z957 u20 20),Z4451,Z7836,(R Z957 u20 20)⟩,⟨(R Z1786 u39 39),Z5279,(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u49 Z2524 49),Z5986,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3582,Z7054,(R u65 Z221 65)⟩,⟨Z1146,(R (R Z4727 u60 60) u124 124),Z1146,Z1146⟩,⟨(R u103 Z2022 103),(R Z5411 u20 20),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2734,Z6178,Z2734,Z2734⟩⟩,⟨⟨(R u1 Z408 1),Z3818,(R Z7501 u88 88),(R u1 Z408 1)⟩,⟨Z1355,(R Z4848 u8 8),Z1355,Z1355⟩,⟨Z2235,Z5579,Z2235,Z2235⟩,⟨Z2852,Z6398,Z2852,Z2852⟩⟩,⟨⟨(R u76 Z606 76),Z4163,(R (R Z7663 u88 88) u104 104),(R u76 Z606 76)⟩,⟨(R u93 Z1495 93),(R Z5141 u96 96),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2359 109),(R Z5743 u96 96),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6586,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3413,(R Z6831 u104 104),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1018,(R Z4527 u96 96),Z1018,Z1018⟩,⟨Z1824,(R (R Z5307 u60 60) u124 124),Z1824,Z1824⟩,⟨(R u49 Z2576 49),Z6022,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z281,Z3645,Z7208,Z281⟩,⟨Z1190,(R Z4770 u8 8),Z1190,Z1190⟩,⟨(R (R Z2055 u8 8) u39 39),Z5449,(R (R Z2055 u8 8) u39 39),(R (R Z2055 u8 8) u39 39)⟩,⟨Z2773,Z6216,Z2773,Z2773⟩⟩,⟨⟨(R u76 Z488 76),Z3857,(R Z7531 u104 104),(R u76 Z488 76)⟩,⟨Z1384,(R (R (R Z4873 u8 8) u60 60) u124 124),Z1384,Z1384⟩,⟨Z2270,(R (R Z5622 u60 60) u124 124),Z2270,Z2270⟩,⟨(R (R Z2890 u88 88) u104 104),Z6436,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨Z671,Z4231,(R Z7687 u88 88),Z671⟩,⟨(R u93 Z1531 93),(R (R Z5184 u60 60) u124 124),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z5783 u60 60) u124 124),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,⟨Z3207,(R Z6624 u104 104),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3471,Z6869,(R u65 Z116 65)⟩,⟨(R u29 Z1044 29),Z4599,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u98 Z1859 98),(R Z5336 u20 20),(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R u113 Z2614 113),Z6066,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z298,Z3715,Z7291,Z298⟩,⟨(R (R Z1227 u8 8) u20 20),(R (R Z4793 u8 8) u20 20),(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨(R Z2162 u34 34),Z5476,(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨(R Z2808 u39 39),(R Z6264 u104 104),(R Z2808 u39 39),(R Z2808 u39 39)⟩⟩,⟨⟨Z524,Z3885,Z7550,Z524⟩,⟨Z1410,Z5060,Z1410,Z1410⟩,⟨(R u45 Z2305 45),(R Z5662 u96 96),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨(R Z2970 u60 60),(R Z6472 u88 88),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z774 u80 80),Z4314,Z7776,(R Z774 u80 80)⟩,⟨(R u29 Z1568 29),(R Z5206 u20 20),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2467,(R (R Z5851 u60 60) u124 124),Z2467,Z2467⟩,⟨Z3261,Z6664,Z3261,Z3261⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z3314 u96 96),Z6704,(R u1 Z8 1)⟩,⟨Z920,(R Z4378 u96 96),(R Z7811 u104 104),Z920⟩,⟨(R u98 Z1751 98),(R Z5259 u96 96),(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R u113 Z2507 113),Z5956,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u76 Z176 76),Z3546,Z7003,(R u76 Z176 76)⟩,⟨Z1121,(R (R Z4699 u60 60) u124 124),Z1121,Z1121⟩,⟨(R Z1950 u34 34),(R Z5378 u20 20),(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨(R Z2675 u124 124),Z6134,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u103 Z344 103),Z3763,Z7386,(R u103 Z344 103)⟩,⟨Z1329,(R (R (R Z4823 u8 8) u60 60) u124 124),Z1329,Z1329⟩,⟨Z2215,(R Z5535 u96 96),Z2215,Z2215⟩,⟨(R u103 Z2833 103),Z6374,(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z555,(R Z4034 u8 8),(R (R Z7635 u88 88) u104 104),Z555⟩,⟨(R u29 Z1483 29),Z5100,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2331 45),(R (R (R Z5722 u60 60) u96 96) u124 124),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3041,Z6521,Z3041,Z3041⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3351,(R Z6794 u88 88),(R u1 Z36 1)⟩,⟨Z962,Z4467,Z7845,Z962⟩,⟨(R Z1791 u39 39),Z5283,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u49 Z2531 49),(R Z5998 u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z244,Z3591,Z7086,Z244⟩,⟨Z1153,(R (R Z4752 u8 8) u20 20),Z1153,Z1153⟩,⟨(R (R u103 Z2026 103) u104 104),(R (R (R Z5416 u20 20) u60 60) u124 124),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2749,(R Z6186 u88 88),Z2749,Z2749⟩⟩,⟨⟨(R u65 Z446 65),Z3826,(R Z7506 u88 88),(R u65 Z446 65)⟩,⟨Z1359,(R (R Z4853 u8 8) u96 96),Z1359,Z1359⟩,⟨Z2239,(R (R Z5585 u60 60) u124 124),Z2239,Z2239⟩,⟨Z2857,Z6408,Z2857,Z2857⟩⟩,⟨⟨(R (R u76 Z613 76) u80 80),Z4175,(R Z7668 u88 88),(R (R u76 Z613 76) u80 80)⟩,⟨(R u93 Z1499 93),(R Z5146 u96 96),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2363 109),(R (R (R Z5747 u60 60) u96 96) u124 124),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6596,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨Z88,Z3427,Z6850,Z88⟩,⟨Z1025,(R Z4538 u96 96),Z1025,Z1025⟩,⟨Z1828,Z5312,Z1828,Z1828⟩,⟨(R u49 Z2586 49),Z6030,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z285,Z3671,(R Z7237 u88 88),Z285⟩,⟨(R Z1196 u88 88),(R Z4774 u8 8),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z2115 109),(R Z5458 u96 96),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2777,Z6228,Z2777,Z2777⟩⟩,⟨⟨Z495,Z3873,Z7536,Z495⟩,⟨Z1394,(R (R (R Z4886 u8 8) u60 60) u124 124),Z1394,Z1394⟩,⟨(R u76 Z2277 76),(R (R Z5644 u60 60) u124 124),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R u49 Z2895 49),Z6444,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z715,Z4239,(R Z7706 u104 104),Z715⟩,⟨(R u93 Z1535 93),Z5189,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2420 109),(R (R Z5799 u60 60) u124 124),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3216,Z6634,Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3491,Z6875,(R u65 Z126 65)⟩,⟨(R u93 Z1082 93),(R (R Z4611 u60 60) u124 124),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1871,(R Z5346 u20 20),Z1871,Z1871⟩,⟨Z2626,Z6074,Z2626,Z2626⟩⟩,⟨⟨(R Z321 u8 8),Z3722,Z7311,(R Z321 u8 8)⟩,⟨(R u93 Z1286 93),(R Z4799 u8 8),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u98 Z2173 98),Z5499,(R u98 Z2173 98),(R u98 Z2173 98)⟩,⟨(R Z2812 u39 39),Z6274,(R Z2812 u39 39),(R Z2812 u39 39)⟩⟩,⟨⟨Z531,(R Z3983 u8 8),Z7555,Z531⟩,⟨Z1414,(R (R Z5070 u60 60) u124 124),Z1414,Z1414⟩,⟨(R u109 Z2314 109),(R (R Z5690 u60 60) u124 124),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2989,(R Z6480 u88 88),Z2989,Z2989⟩⟩,⟨⟨(R u16 Z787 16),(R Z4326 u96 96),Z7784,(R u16 Z787 16)⟩,⟨(R u93 Z1592 93),Z5217,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R Z2484 u80 80),(R (R Z5857 u60 60) u124 124),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3267,Z6672,Z3267,Z3267⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3318,(R Z6723 u104 104),(R u65 Z19 65)⟩,⟨Z924,Z4406,Z7821,Z924⟩,⟨(R u98 Z1756 98),(R Z5264 u96 96),(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨(R u113 Z2512 113),Z5966,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u76 Z182 76),Z3563,(R Z7011 u104 104),(R u76 Z182 76)⟩,⟨Z1138,(R (R Z4710 u60 60) u124 124),Z1138,Z1138⟩,⟨(R u98 Z1968 98),(R Z5399 u20 20),(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R Z2679 u124 124),Z6146,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z380,Z3793,Z7396,Z380⟩,⟨Z1344,(R (R (R Z4835 u8 8) u60 60) u124 124),Z1344,Z1344⟩,⟨Z2221,(R Z5541 u96 96),Z2221,Z2221⟩,⟨Z2843,Z6382,Z2843,Z2843⟩⟩,⟨⟨Z564,(R Z4045 u8 8),(R Z7640 u88 88),Z564⟩,⟨(R u93 Z1487 93),(R (R Z5112 u60 60) u124 124),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2335 45),(R (R (R Z5735 u60 60) u96 96) u124 124),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3045,(R Z6570 u104 104),Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3357,Z6812,(R u1 Z41 1)⟩,⟨Z971,Z4498,Z7850,Z971⟩,⟨Z1799,Z5298,Z1799,Z1799⟩,⟨(R u113 Z2552 113),Z6006,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z267,Z3596,Z7091,Z267⟩,⟨Z1160,(R (R Z4757 u8 8) u96 96),Z1160,Z1160⟩,⟨Z2041,(R (R Z5428 u60 60) u124 124),Z2041,Z2041⟩,⟨Z2756,Z6200,Z2756,Z2756⟩⟩,⟨⟨Z459,Z3843,(R Z7510 u88 88),Z459⟩,⟨Z1364,(R (R Z4857 u8 8) u96 96),Z1364,Z1364⟩,⟨Z2243,(R (R Z5595 u60 60) u124 124),Z2243,Z2243⟩,⟨Z2864,(R Z6420 u104 104),Z2864,Z2864⟩⟩,⟨⟨(R (R u76 Z617 76) u80 80),(R Z4190 u20 20),(R Z7676 u88 88),(R (R u76 Z617 76) u80 80)⟩,⟨(R u29 Z1503 29),Z5160,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2382,(R (R (R Z5751 u60 60) u96 96) u124 124),Z2382,Z2382⟩,⟨Z3182,(R Z6604 u104 104),Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3452,(R Z6856 u104 104),(R u1 Z92 1)⟩,⟨Z1035,(R Z4546 u96 96),Z1035,Z1035⟩,⟨Z1838,(R Z5318 u20 20),Z1838,Z1838⟩,⟨(R u49 Z2590 49),Z6046,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z289,Z3677,Z7263,Z289⟩,⟨Z1200,(R (R (R Z4781 u8 8) u60 60) u124 124),Z1200,Z1200⟩,⟨(R Z2133 u97 97),Z5464,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2782,Z6242,Z2782,Z2782⟩⟩,⟨⟨(R u76 Z499 76),Z3877,(R Z7541 u104 104),(R u76 Z499 76)⟩,⟨Z1401,(R (R (R Z4895 u8 8) u60 60) u124 124),Z1401,Z1401⟩,⟨(R u76 Z2286 76),(R (R Z5650 u60 60) u124 124),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R u113 Z2933 113),(R Z6452 u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z721 u80 80),Z4247,Z7725,(R Z721 u80 80)⟩,⟨(R u29 Z1554 29),(R Z5193 u20 20),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2424 109),Z5809,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3237,Z6644,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3500,Z6883,(R u65 Z130 65)⟩,⟨Z1095,Z4655,Z1095,Z1095⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z5352 u20 20) u96 96),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R (R Z2650 u20 20) u60 60),Z6082,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨Z329,Z3729,Z7316,Z329⟩,⟨(R u93 Z1299 93),(R Z4804 u8 8),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u98 Z2179 98),(R (R Z5503 u60 60) u124 124),(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨Z2818,Z6288,Z2818,Z2818⟩⟩,⟨⟨(R Z537 u12 12),(R Z3994 u8 8),Z7565,(R Z537 u12 12)⟩,⟨(R u76 Z1442 76),(R Z5076 u20 20),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u109 Z2318 109),Z5696,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z2994 u124 124),(R Z6488 u88 88),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4334,Z7796,(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1604 u96 96),Z5230,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R u49 Z2490 49),Z5864,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3274,Z6680,Z3274,Z3274⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3323,Z6755,(R u65 Z24 65)⟩,⟨Z932,(R Z4426 u96 96),Z7831,Z932⟩,⟨(R u98 (R Z1762 u97 97) 98),Z5272,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨(R u113 Z2519 113),Z5978,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u76 Z187 76),Z3570,Z7028,(R u76 Z187 76)⟩,⟨(R Z1142 u88 88),Z4718,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u103 Z2016 103),(R (R (R Z5405 u20 20) u60 60) u124 124),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u113 Z2713 113),Z6156,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z3799,(R Z7493 u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1349,(R Z4842 u8 8),Z1349,Z1349⟩,⟨Z2229,Z5572,Z2229,Z2229⟩,⟨Z2847,Z6390,Z2847,Z2847⟩⟩,⟨⟨(R u76 Z599 76),Z4134,(R Z7655 u88 88),(R u76 Z599 76)⟩,⟨(R u93 Z1491 93),(R (R Z5124 u60 60) u124 124),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2339 45),(R Z5739 u96 96),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3049 u124 124),Z6578,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3376,(R Z6822 u88 88),(R u65 Z64 65)⟩,⟨Z984,Z4507,Z984,Z984⟩,⟨Z1811,Z5303,Z1811,Z1811⟩,⟨(R u113 (R u98 Z2556 98) 113),Z6014,(R u113 (R u98 Z2556 98) 113),(R u113 (R u98 Z2556 98) 113)⟩⟩,⟨⟨(R Z273 u8 8),Z3619,Z7174,(R Z273 u8 8)⟩,⟨Z1170,(R Z4764 u8 8),Z1170,Z1170⟩,⟨(R Z2051 u39 39),(R (R Z5440 u60 60) u124 124),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2764,Z6208,Z2764,Z2764⟩⟩,⟨⟨(R Z480 u12 12),Z3853,Z7515,(R Z480 u12 12)⟩,⟨Z1375,(R Z4864 u8 8),Z1375,Z1375⟩,⟨(R (R Z2266 u12 12) u60 60),(R (R (R Z5605 u60 60) u96 96) u124 124),(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨Z2871,Z6428,Z2871,Z2871⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4211 u96 96),(R Z7681 u88 88),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1507 29),Z5177,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2394 45),Z5774,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3197,(R Z6612 u104 104),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3458,(R Z6861 u104 104),(R u1 Z102 1)⟩,⟨Z1039,Z4575,Z1039,Z1039⟩,⟨Z1852,(R Z5328 u20 20),Z1852,Z1852⟩,⟨(R u113 Z2604 113),(R Z6054 u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z294,Z3707,(R Z7271 u104 104),Z294⟩,⟨Z1216,(R (R Z4786 u8 8) u20 20),Z1216,Z1216⟩,⟨(R Z2158 u34 34),Z5471,(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨Z2786,Z6252,Z2786,Z2786⟩⟩,⟨⟨Z503,Z3881,(R Z7545 u104 104),Z503⟩,⟨Z1406,(R (R (R Z4902 u8 8) u60 60) u124 124),Z1406,Z1406⟩,⟨(R u45 Z2299 45),(R Z5657 u96 96),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2946,(R (R Z6464 u88 88) u104 104),Z2946,Z2946⟩⟩,⟨⟨Z750,(R (R Z4270 u20 20) u96 96),(R Z7770 u104 104),Z750⟩,⟨(R u29 Z1564 29),(R Z5198 u20 20),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u16 Z2453 16),(R (R Z5840 u60 60) u124 124),(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3254,Z6656,Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3506,(R Z6951 u104 104),(R (R Z164 u8 8) u20 20)⟩,⟨Z1108,Z4667,Z1108,Z1108⟩,⟨Z1928,(R (R (R Z5360 u20 20) u60 60) u124 124),Z1928,Z1928⟩,⟨(R (R Z2654 u20 20) u60 60),Z6090,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨(R u103 Z333 103),Z3737,(R Z7340 u88 88),(R u103 Z333 103)⟩,⟨Z1310,(R Z4811 u8 8),Z1310,Z1310⟩,⟨Z2189,(R (R Z5518 u60 60) u124 124),Z2189,Z2189⟩,⟨Z2822,(R Z6354 u88 88),Z2822,Z2822⟩⟩,⟨⟨(R u76 Z543 76),(R Z4011 u8 8),(R Z7577 u88 88),(R u76 Z543 76)⟩,⟨(R u29 Z1469 29),(R (R (R Z5085 u20 20) u60 60) u124 124),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2322 109),Z5700,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z2998 u124 124),(R Z6502 u104 104),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4350,(R Z7801 u104 104),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1624,Z5238,Z1624,Z1624⟩,⟨(R u49 Z2494 49),Z5868,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3284,Z6684,Z3284,Z3284⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3311 u124 124),Z6694,(R u1 Z4 1)⟩,⟨(R Z906 u20 20),Z4366,(R Z7808 u104 104),(R Z906 u20 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5253,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2501 49),(R Z5907 u88 88),(R u49 Z2501 49),(R u49 Z2501 49)⟩⟩,⟨⟨Z173,Z3536,(R Z6975 u88 88),Z173⟩,⟨Z1117,Z4691,Z1117,Z1117⟩,⟨(R Z1947 u34 34),(R (R (R (R Z5370 u20 20) u60 60) u96 96) u124 124),(R Z1947 u34 34),(R Z1947 u34 34)⟩,⟨Z2667,Z6118,Z2667,Z2667⟩⟩,⟨⟨(R u103 Z341 103),Z3759,(R Z7371 u104 104),(R u103 Z341 103)⟩,⟨Z1322,(R Z4816 u8 8),Z1322,Z1322⟩,⟨Z2210,Z5528,Z2210,Z2210⟩,⟨(R u103 Z2830 103),Z6368,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨(R u76 Z548 76),(R Z4027 u8 8),Z7626,(R u76 Z548 76)⟩,⟨(R u29 Z1474 29),Z5095,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2328 109),(R (R (R Z5714 u60 60) u96 96) u124 124),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3023 u60 60),Z6514,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3335,Z6770,(R u65 Z31 65)⟩,⟨(R Z958 u20 20),Z4455,Z7840,(R Z958 u20 20)⟩,⟨(R Z1787 u39 39),Z5280,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u49 Z2526 49),Z5988,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3585,Z7082,(R u65 Z226 65)⟩,⟨(R Z1147 u88 88),Z4730,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u103 Z2023 103),(R (R (R Z5412 u20 20) u60 60) u124 124),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2736,Z6180,Z2736,Z2736⟩⟩,⟨⟨(R u65 Z434 65),Z3821,(R Z7503 u88 88),(R u65 Z434 65)⟩,⟨Z1356,(R (R Z4849 u8 8) u96 96),Z1356,Z1356⟩,⟨Z2236,Z5580,Z2236,Z2236⟩,⟨Z2853,Z6400,Z2853,Z2853⟩⟩,⟨⟨(R u76 Z607 76),Z4167,(R (R Z7664 u88 88) u104 104),(R u76 Z607 76)⟩,⟨(R u93 Z1496 93),(R Z5142 u96 96),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2360 109),(R (R (R Z5744 u60 60) u96 96) u124 124),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6588,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3417,Z6833,(R u65 Z69 65)⟩,⟨Z1019,(R Z4531 u96 96),Z1019,Z1019⟩,⟨Z1825,Z5308,Z1825,Z1825⟩,⟨(R u49 Z2577 49),Z6024,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z282,Z3647,Z7209,Z282⟩,⟨Z1192,(R Z4771 u8 8),Z1192,Z1192⟩,⟨(R Z2056 u8 8),(R (R Z5451 u60 60) u124 124),(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨Z2774,Z6218,Z2774,Z2774⟩⟩,⟨⟨(R u76 Z489 76),Z3861,Z7532,(R u76 Z489 76)⟩,⟨Z1385,(R Z4874 u8 8),Z1385,Z1385⟩,⟨(R u76 Z2272 76),(R (R Z5635 u60 60) u124 124),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R (R Z2891 u88 88) u104 104),Z6438,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R u16 Z682 16),Z4234,(R Z7697 u104 104),(R u16 Z682 16)⟩,⟨(R u93 Z1532 93),Z5185,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2411 109),Z5784,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3208,(R Z6628 u104 104),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3472,Z6871,(R u65 Z117 65)⟩,⟨(R u93 Z1070 93),Z4603,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u98 Z1860 98),(R Z5340 u20 20),(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R u113 Z2615 113),Z6068,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z299,Z3716,Z7307,Z299⟩,⟨Z1254,(R (R Z4795 u8 8) u20 20),Z1254,Z1254⟩,⟨(R u98 Z2164 98),Z5477,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z2809,Z6268,Z2809,Z2809⟩⟩,⟨⟨Z525,Z3886,Z7552,Z525⟩,⟨Z1411,Z5064,Z1411,Z1411⟩,⟨(R u45 Z2306 45),Z5668,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2978,(R Z6474 u88 88),Z2978,Z2978⟩⟩,⟨⟨Z776,Z4318,Z7777,Z776⟩,⟨(R u29 Z1569 29),Z5208,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2473,Z5853,Z2473,Z2473⟩,⟨Z3263,Z6666,Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z3315 u96 96) u124 124),Z6708,(R u1 Z9 1)⟩,⟨Z921,Z4382,(R Z7816 u104 104),Z921⟩,⟨(R u98 Z1753 98),(R Z5261 u96 96),(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R u113 Z2508 113),Z5958,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u76 Z178 76),Z3547,Z7004,(R u76 Z178 76)⟩,⟨Z1127,Z4702,Z1127,Z1127⟩,⟨(R u98 Z1956 98),(R (R (R Z5379 u20 20) u60 60) u124 124),(R u98 Z1956 98),(R u98 Z1956 98)⟩,⟨(R Z2676 u124 124),Z6136,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R u103 Z345 103),Z3764,Z7390,(R u103 Z345 103)⟩,⟨Z1330,(R Z4825 u8 8),Z1330,Z1330⟩,⟨Z2217,(R Z5536 u96 96),Z2217,Z2217⟩,⟨Z2835,Z6376,Z2835,Z2835⟩⟩,⟨⟨Z556,(R (R (R Z4038 u8 8) u60 60) u124 124),(R Z7637 u88 88),Z556⟩,⟨(R u93 Z1484 93),Z5108,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2332 45),(R Z5732 u96 96),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3042,Z6524,Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3352,(R Z6798 u104 104),(R u1 Z37 1)⟩,⟨Z967,(R Z4470 u96 96),Z7846,Z967⟩,⟨(R u103 Z1796 103),Z5284,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2549 113),(R Z6000 u104 104),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z247,Z3593,(R Z7087 u104 104),Z247⟩,⟨Z1154,(R Z4753 u8 8),Z1154,Z1154⟩,⟨(R (R u103 Z2027 103) u104 104),Z5418,(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2750,(R Z6188 u88 88),Z2750,Z2750⟩⟩,⟨⟨(R u65 Z447 65),Z3827,(R Z7507 u88 88),(R u65 Z447 65)⟩,⟨Z1360,(R (R Z4854 u8 8) u96 96),Z1360,Z1360⟩,⟨Z2240,Z5588,Z2240,Z2240⟩,⟨Z2858,Z6414,Z2858,Z2858⟩⟩,⟨⟨(R (R u76 Z614 76) u80 80),(R (R Z4178 u60 60) u124 124),(R Z7672 u88 88),(R (R u76 Z614 76) u80 80)⟩,⟨Z1500,(R Z5147 u96 96),Z1500,Z1500⟩,⟨(R u109 Z2364 109),(R Z5748 u96 96),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3158,Z6598,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3428,Z6851,(R u1 Z89 1)⟩,⟨Z1029,(R (R (R Z4541 u60 60) u96 96) u124 124),Z1029,Z1029⟩,⟨Z1835,(R Z5313 u20 20),Z1835,Z1835⟩,⟨(R u49 Z2587 49),Z6034,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z286,Z3672,(R Z7240 u104 104),Z286⟩,⟨(R Z1197 u88 88),(R Z4778 u8 8),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z2116 109),(R Z5459 u96 96),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2778,Z6232,Z2778,Z2778⟩⟩,⟨⟨(R u76 Z496 76),Z3874,Z7537,(R u76 Z496 76)⟩,⟨Z1395,(R Z4890 u8 8),Z1395,Z1395⟩,⟨Z2279,Z5645,Z2279,Z2279⟩,⟨(R u113 Z2921 113),Z6446,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z4242 u60 60) u124 124),(R Z7707 u104 104),(R Z718 u80 80)⟩,⟨(R u93 Z1536 93),(R (R Z5190 u60 60) u124 124),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2421 109),Z5800,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3233,Z6636,Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3493,Z6876,(R u65 Z127 65)⟩,⟨(R u93 Z1083 93),Z4614,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 (R u103 Z1899 103) 109),(R Z5347 u20 20),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2628,Z6076,Z2628,Z2628⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),Z3724,(R Z7312 u104 104),(R (R Z323 u8 8) u39 39)⟩,⟨(R u93 Z1287 93),(R Z4800 u8 8),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u98 Z2176 98),(R (R Z5500 u60 60) u124 124),(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨Z2815,Z6278,Z2815,Z2815⟩⟩,⟨⟨(R Z533 u12 12),(R (R Z3986 u8 8) u20 20),Z7558,(R Z533 u12 12)⟩,⟨(R (R (R Z1437 u12 12) u20 20) u60 60),Z5071,(R (R (R Z1437 u12 12) u20 20) u60 60),(R (R (R Z1437 u12 12) u20 20) u60 60)⟩,⟨(R u109 Z2315 109),Z5693,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2990,(R Z6482 u88 88),Z2990,Z2990⟩⟩,⟨⟨(R u16 Z793 16),(R Z4327 u96 96),Z7785,(R u16 Z793 16)⟩,⟨(R u93 Z1593 93),Z5218,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R Z2485 u80 80) u104 104),(R (R Z5860 u60 60) u124 124),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3268,Z6674,Z3268,Z3268⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3319,Z6724,(R u65 Z20 65)⟩,⟨Z925,(R (R Z4410 u60 60) u124 124),Z7824,Z925⟩,⟨(R u98 (R Z1759 u97 97) 98),(R (R (R Z5265 u60 60) u96 96) u124 124),(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,⟨(R u113 Z2514 113),Z5968,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u76 Z184 76),Z3564,(R Z7013 u104 104),(R u76 Z184 76)⟩,⟨Z1139,(R (R Z4711 u60 60) u124 124),Z1139,Z1139⟩,⟨(R u98 Z1969 98),(R (R (R Z5400 u20 20) u60 60) u124 124),(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨(R Z2680 u124 124),Z6148,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z3794,(R Z7489 u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1345,(R Z4837 u8 8),Z1345,Z1345⟩,⟨Z2223,(R (R Z5548 u60 60) u124 124),Z2223,Z2223⟩,⟨Z2844,Z6384,Z2844,Z2844⟩⟩,⟨⟨(R u76 Z593 76),(R Z4046 u8 8),(R Z7642 u88 88),(R u76 Z593 76)⟩,⟨(R u93 Z1488 93),(R Z5116 u96 96),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2336 45),(R Z5736 u96 96),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R Z3046 u124 124),(R Z6572 u104 104),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3359,Z6813,(R u1 Z43 1)⟩,⟨Z979,(R (R Z4502 u60 60) u124 124),Z7851,Z979⟩,⟨Z1800,(R (R Z5300 u60 60) u124 124),Z1800,Z1800⟩,⟨(R u113 Z2553 113),Z6008,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z268 u8 8),Z3613,Z7092,(R Z268 u8 8)⟩,⟨Z1165,(R Z4758 u8 8),Z1165,Z1165⟩,⟨Z2042,Z5434,Z2042,Z2042⟩,⟨Z2757,(R Z6201 u104 104),Z2757,Z2757⟩⟩,⟨⟨Z465,Z3847,(R Z7511 u88 88),Z465⟩,⟨Z1368,(R (R Z4858 u8 8) u96 96),Z1368,Z1368⟩,⟨Z2244,(R Z5601 u96 96),Z2244,Z2244⟩,⟨Z2866,Z6422,Z2866,Z2866⟩⟩,⟨⟨Z618,Z4195,(R Z7678 u88 88),Z618⟩,⟨(R u29 Z1504 29),(R (R Z5162 u60 60) u124 124),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2383 45),(R Z5752 u96 96),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3183,(R Z6606 u104 104),Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3454,(R Z6857 u104 104),(R u1 Z99 1)⟩,⟨(R Z1036 u88 88),(R Z4547 u96 96),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u98 Z1846 98),(R Z5322 u20 20),(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u49 Z2591 49),Z6048,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z290,Z3689,(R Z7266 u104 104),Z290⟩,⟨Z1203,(R Z4783 u8 8),Z1203,Z1203⟩,⟨Z2136,Z5466,Z2136,Z2136⟩,⟨Z2783,Z6244,Z2783,Z2783⟩⟩,⟨⟨(R u76 Z500 76),Z3878,(R Z7542 u104 104),(R u76 Z500 76)⟩,⟨Z1402,(R (R (R Z4898 u8 8) u60 60) u124 124),Z1402,Z1402⟩,⟨(R Z2289 u124 124),(R (R Z5651 u60 60) u124 124),(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨(R u113 Z2934 113),(R Z6458 u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z722,Z4250,Z7726,Z722⟩,⟨(R u29 Z1555 29),(R Z5194 u20 20),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2435,(R (R Z5811 u60 60) u124 124),Z2435,Z2435⟩,⟨Z3242,Z6648,Z3242,Z3242⟩⟩⟩,⟨⟨⟨Z141,Z3501,Z6887,Z141⟩,⟨Z1096,Z4659,Z1096,Z1096⟩,⟨(R u109 (R u103 Z1912 103) 109),(R Z5353 u20 20),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R Z2651 u20 20),Z6084,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R u103 Z330 103),Z3732,Z7317,(R u103 Z330 103)⟩,⟨Z1304,(R Z4806 u8 8),Z1304,Z1304⟩,⟨(R u98 Z2180 98),(R (R Z5506 u60 60) u124 124),(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨(R u103 Z2819 103),Z6292,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨(R u76 Z539 76),(R Z3997 u8 8),(R (R Z7570 u88 88) u104 104),(R u76 Z539 76)⟩,⟨(R u76 Z1447 76),(R (R Z5077 u20 20) u96 96),(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R u109 Z2319 109),Z5697,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z2995 u124 124),(R Z6490 u88 88),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4342,(R Z7797 u104 104),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u16 Z1612 16),Z5231,(R u16 Z1612 16),(R u16 Z1612 16)⟩,⟨(R u49 Z2491 49),Z5865,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3278,Z6681,Z3278,Z3278⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3324,(R Z6756 u104 104),(R u65 Z25 65)⟩,⟨Z933,(R Z4427 u96 96),Z7832,Z933⟩,⟨(R u98 (R Z1763 u97 97) 98),Z5273,(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,⟨(R u113 (R Z2521 u97 97) 113),Z5980,(R u113 (R Z2521 u97 97) 113),(R u113 (R Z2521 u97 97) 113)⟩⟩,⟨⟨Z190,Z3575,Z7029,Z190⟩,⟨(R Z1143 u88 88),(R (R Z4722 u60 60) u124 124),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u103 Z2019 103),(R Z5408 u20 20),(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u113 Z2714 113),Z6166,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z3800,Z7494,(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1352,(R Z4844 u8 8),Z1352,Z1352⟩,⟨Z2230,(R (R Z5574 u60 60) u124 124),Z2230,Z2230⟩,⟨Z2849,Z6392,Z2849,Z2849⟩⟩,⟨⟨(R u76 Z600 76),Z4138,(R Z7659 u88 88),(R u76 Z600 76)⟩,⟨(R u93 Z1492 93),Z5131,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2356 109),(R (R (R Z5740 u60 60) u96 96) u124 124),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3050 u124 124),Z6580,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3382,(R Z6823 u88 88),(R u98 (R u65 Z65 65) 98)⟩,⟨Z985,(R Z4515 u96 96),Z985,Z985⟩,⟨(R Z1815 u97 97),(R (R Z5304 u60 60) u124 124),(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u113 Z2557 113),Z6016,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z275,Z3620,(R Z7203 u88 88),Z275⟩,⟨Z1172,(R (R (R Z4765 u8 8) u60 60) u124 124),Z1172,Z1172⟩,⟨(R (R Z2052 u8 8) u39 39),Z5441,(R (R Z2052 u8 8) u39 39),(R (R Z2052 u8 8) u39 39)⟩,⟨Z2768,Z6210,Z2768,Z2768⟩⟩,⟨⟨(R Z481 u12 12),Z3854,Z7516,(R Z481 u12 12)⟩,⟨Z1380,(R (R (R Z4865 u8 8) u60 60) u124 124),Z1380,Z1380⟩,⟨(R (R Z2267 u12 12) u60 60),Z5611,(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,⟨Z2877,Z6430,Z2877,Z2877⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4215,(R Z7684 u88 88),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1508 29),Z5178,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2395 45),(R (R Z5776 u60 60) u124 124),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3199,(R Z6614 u104 104),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3460,(R Z6862 u104 104),(R u1 Z103 1)⟩,⟨(R Z1040 u88 88),(R (R Z4578 u60 60) u124 124),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1853,(R Z5330 u20 20),Z1853,Z1853⟩,⟨(R u113 Z2605 113),(R Z6056 u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z295,Z3708,Z7281,Z295⟩,⟨(R (R Z1222 u8 8) u20 20),(R (R Z4787 u8 8) u20 20),(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨Z2159,Z5472,Z2159,Z2159⟩,⟨Z2787,Z6258,Z2787,Z2787⟩⟩,⟨⟨Z504,Z3882,Z7546,Z504⟩,⟨Z1407,(R Z4903 u8 8),Z1407,Z1407⟩,⟨(R u45 Z2301 45),(R Z5658 u96 96),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2953,(R Z6466 u88 88),Z2953,Z2953⟩⟩,⟨⟨(R Z771 u80 80),(R Z4274 u20 20),(R Z7771 u104 104),(R Z771 u80 80)⟩,⟨(R u29 Z1565 29),(R Z5199 u20 20),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u16 Z2454 16),(R (R Z5844 u60 60) u124 124),(R u16 Z2454 16),(R u16 Z2454 16)⟩,⟨Z3258,Z6658,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3527,Z6952,(R (R Z165 u12 12) u20 20)⟩,⟨Z1111,Z4671,Z1111,Z1111⟩,⟨Z1934,(R (R Z5363 u20 20) u96 96),Z1934,Z1934⟩,⟨Z2660,Z6094,Z2660,Z2660⟩⟩,⟨⟨Z334,Z3738,(R Z7342 u88 88),Z334⟩,⟨Z1311,(R Z4812 u8 8),Z1311,Z1311⟩,⟨Z2197,(R Z5521 u96 96),Z2197,Z2197⟩,⟨(R u103 Z2823 103),(R Z6356 u88 88),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R u76 Z544 76),(R Z4015 u8 8),Z7599,(R u76 Z544 76)⟩,⟨(R u29 Z1470 29),(R Z5086 u20 20),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2323 109),Z5701,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z2999,(R Z6504 u104 104),Z2999,Z2999⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4351,(R Z7803 u104 104),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u16 Z1625 16),Z5243,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u49 Z2495 49),(R (R Z5869 u60 60) u124 124),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3292,Z6685,Z3292,Z3292⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3312 u96 96) u124 124),Z6696,(R u1 Z5 1)⟩,⟨(R Z907 u20 20),Z4367,(R Z7809 u104 104),(R Z907 u20 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5255 u60 60) u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2505 49),Z5935,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z174,Z3540,(R Z7001 u104 104),Z174⟩,⟨Z1118,Z4694,Z1118,Z1118⟩,⟨Z1948,(R (R Z5371 u20 20) u96 96),Z1948,Z1948⟩,⟨Z2670,(R Z6122 u88 88),Z2670,Z2670⟩⟩,⟨⟨(R u103 Z342 103),Z3761,(R Z7375 u104 104),(R u103 Z342 103)⟩,⟨Z1323,(R Z4819 u8 8),Z1323,Z1323⟩,⟨Z2211,(R (R Z5529 u60 60) u124 124),Z2211,Z2211⟩,⟨Z2831,(R Z6370 u104 104),Z2831,Z2831⟩⟩,⟨⟨Z551,(R Z4030 u8 8),Z7631,Z551⟩,⟨(R u29 Z1475 29),Z5097,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2329,(R Z5719 u96 96),Z2329,Z2329⟩,⟨Z3037,Z6516,Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3337,(R Z6771 u104 104),(R (R u65 Z34 65) u97 97)⟩,⟨(R Z959 u20 20),(R (R Z4458 u60 60) u124 124),Z7842,(R Z959 u20 20)⟩,⟨(R Z1788 u39 39),Z5281,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u49 Z2527 49),Z5994,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3586,(R Z7083 u88 88),(R u65 Z227 65)⟩,⟨Z1148,Z4731,Z1148,Z1148⟩,⟨(R (R u103 Z2024 103) u104 104),(R Z5414 u20 20),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2738,Z6182,Z2738,Z2738⟩⟩,⟨⟨(R u65 Z440 65),Z3823,(R (R Z7504 u88 88) u104 104),(R u65 Z440 65)⟩,⟨Z1357,(R (R Z4850 u8 8) u96 96),Z1357,Z1357⟩,⟨Z2237,(R (R Z5581 u60 60) u124 124),Z2237,Z2237⟩,⟨Z2855,(R Z6402 u88 88),Z2855,Z2855⟩⟩,⟨⟨(R u76 Z611 76),Z4170,(R (R Z7665 u88 88) u104 104),(R u76 Z611 76)⟩,⟨(R u93 Z1497 93),(R Z5143 u96 96),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2361 109),(R Z5745 u96 96),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6592,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3420,(R Z6848 u104 104),(R u98 (R u65 Z70 65) 98)⟩,⟨Z1023,(R Z4534 u96 96),Z1023,Z1023⟩,⟨Z1826,(R (R Z5310 u60 60) u124 124),Z1826,Z1826⟩,⟨(R u49 Z2578 49),Z6026,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z283,Z3649,(R (R Z7230 u88 88) u104 104),Z283⟩,⟨Z1193,(R Z4772 u8 8),Z1193,Z1193⟩,⟨(R u45 Z2084 45),(R Z5455 u96 96),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2775,Z6220,Z2775,Z2775⟩⟩,⟨⟨Z491,Z3866,Z7533,Z491⟩,⟨Z1386,(R Z4875 u8 8),Z1386,Z1386⟩,⟨Z2273,(R (R Z5640 u60 60) u124 124),Z2273,Z2273⟩,⟨(R (R Z2892 u88 88) u104 104),Z6440,(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨Z696,Z4235,Z7699,Z696⟩,⟨(R u93 Z1533 93),Z5186,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2412 109),(R (R Z5786 u60 60) u124 124),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3209,Z6630,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3488,Z6872,(R u65 Z118 65)⟩,⟨(R u93 Z1076 93),Z4606,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1864,(R (R Z5341 u20 20) u96 96),Z1864,Z1864⟩,⟨(R u113 Z2616 113),(R Z6070 u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z300,Z3718,(R Z7308 u88 88),Z300⟩,⟨(R u29 Z1255 29),(R (R (R (R Z4796 u8 8) u20 20) u60 60) u124 124),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u98 Z2170 98),Z5494,(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨(R Z2810 u39 39),Z6270,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z528,(R Z3978 u8 8),Z7553,Z528⟩,⟨Z1412,Z5066,Z1412,Z1412⟩,⟨(R u45 Z2312 45),(R (R Z5669 u60 60) u124 124),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2979,(R Z6476 u88 88),Z2979,Z2979⟩⟩,⟨⟨(R u16 Z780 16),Z4319,Z7780,(R u16 Z780 16)⟩,⟨(R u93 Z1590 93),(R Z5211 u96 96),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2482 u104 104),(R (R Z5854 u60 60) u124 124),(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨Z3264,Z6668,Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z3316 u96 96) u124 124),Z6712,(R u1 Z12 1)⟩,⟨Z922,Z4402,(R Z7817 u104 104),Z922⟩,⟨(R u98 Z1754 98),(R Z5262 u96 96),(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R u113 Z2510 113),Z5960,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z179,Z3548,(R Z7009 u104 104),Z179⟩,⟨Z1128,Z4703,Z1128,Z1128⟩,⟨(R u98 Z1957 98),(R Z5385 u20 20),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z2677,(R Z6138 u104 104),Z2677,Z2677⟩⟩,⟨⟨(R u103 Z346 103),Z3765,Z7391,(R u103 Z346 103)⟩,⟨Z1335,(R (R Z4827 u8 8) u96 96),Z1335,Z1335⟩,⟨Z2219,(R Z5537 u96 96),Z2219,Z2219⟩,⟨Z2840,Z6378,Z2840,Z2840⟩⟩,⟨⟨Z557,(R (R (R Z4039 u8 8) u60 60) u124 124),(R Z7638 u88 88),Z557⟩,⟨(R u93 Z1485 93),Z5110,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2333 45),(R Z5733 u96 96),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3043,Z6528,Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3353,Z6801,(R u1 Z38 1)⟩,⟨Z969,Z4487,Z7847,Z969⟩,⟨(R u103 Z1797 103),Z5294,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2550 113),Z6002,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z255,Z3594,Z7088,Z255⟩,⟨Z1155,(R Z4754 u8 8),Z1155,Z1155⟩,⟨(R (R u103 Z2028 103) u104 104),Z5426,(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z2754,Z6192,Z2754,Z2754⟩⟩,⟨⟨(R u65 Z452 65),Z3829,(R Z7508 u88 88),(R u65 Z452 65)⟩,⟨Z1362,(R (R Z4855 u8 8) u96 96),Z1362,Z1362⟩,⟨Z2241,Z5592,Z2241,Z2241⟩,⟨Z2859,Z6416,Z2859,Z2859⟩⟩,⟨⟨(R u76 Z615 76),(R (R Z4179 u60 60) u124 124),(R Z7673 u88 88),(R u76 Z615 76)⟩,⟨(R u29 Z1501 29),(R (R Z5154 u60 60) u124 124),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2365 109),(R Z5749 u96 96),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3180,Z6600,Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3430,Z6853,(R u1 Z90 1)⟩,⟨Z1030,(R (R (R Z4542 u60 60) u96 96) u124 124),Z1030,Z1030⟩,⟨Z1836,(R Z5314 u20 20),Z1836,Z1836⟩,⟨(R u49 Z2588 49),Z6036,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z287,Z3674,(R Z7257 u104 104),Z287⟩,⟨(R Z1198 u88 88),(R Z4779 u8 8),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z2121 109),(R Z5460 u96 96),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2780,Z6238,Z2780,Z2780⟩⟩,⟨⟨(R u76 Z497 76),Z3875,(R Z7539 u104 104),(R u76 Z497 76)⟩,⟨Z1396,(R (R (R Z4891 u8 8) u60 60) u124 124),Z1396,Z1396⟩,⟨(R u76 Z2281 76),Z5646,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u113 Z2927 113),Z6448,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z719 u80 80),(R (R Z4243 u60 60) u124 124),(R Z7709 u104 104),(R Z719 u80 80)⟩,⟨(R Z1552 u96 96),(R (R Z5191 u60 60) u124 124),(R Z1552 u96 96),(R Z1552 u96 96)⟩,⟨(R u109 (R u103 Z2422 103) 109),Z5807,(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,⟨Z3234,Z6638,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3495,Z6877,(R u65 Z128 65)⟩,⟨(R u93 Z1088 93),Z4615,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u109 Z1905 109),(R (R (R Z5349 u20 20) u60 60) u124 124),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2640,Z6078,Z2640,Z2640⟩⟩,⟨⟨(R (R Z325 u8 8) u39 39),Z3725,Z7313,(R (R Z325 u8 8) u39 39)⟩,⟨(R u93 Z1292 93),(R (R Z4802 u8 8) u96 96),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u98 Z2177 98),Z5501,(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨(R u103 Z2816 103),Z6280,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨(R Z534 u12 12),(R Z3990 u8 8),Z7559,(R Z534 u12 12)⟩,⟨(R (R (R Z1438 u12 12) u20 20) u60 60),(R Z5073 u20 20),(R (R (R Z1438 u12 12) u20 20) u60 60),(R (R (R Z1438 u12 12) u20 20) u60 60)⟩,⟨(R u109 Z2316 109),Z5694,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2991,(R Z6484 u88 88),Z2991,Z2991⟩⟩,⟨⟨(R u16 (R (R Z798 u8 8) u12 12) 16),Z4330,Z7789,(R u16 (R (R Z798 u8 8) u12 12) 16)⟩,⟨(R u93 Z1594 93),(R (R Z5219 u60 60) u124 124),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R (R Z2486 u80 80) u104 104),(R (R Z5861 u60 60) u124 124),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3272,Z6676,Z3272,Z3272⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3320,Z6726,(R u65 Z21 65)⟩,⟨Z927,(R (R Z4411 u60 60) u124 124),Z7825,Z927⟩,⟨(R u98 (R Z1760 u97 97) 98),(R Z5267 u96 96),(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,⟨(R u113 Z2515 113),Z5974,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u76 Z185 76),Z3566,Z7016,(R u76 Z185 76)⟩,⟨Z1140,Z4714,Z1140,Z1140⟩,⟨(R Z1974 u104 104),(R Z5403 u20 20),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u49 Z2682 49),Z6150,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z3795,Z7490,(R (R Z401 u80 80) u104 104)⟩,⟨Z1347,(R (R Z4838 u8 8) u96 96),Z1347,Z1347⟩,⟨Z2224,Z5568,Z2224,Z2224⟩,⟨Z2845,Z6386,Z2845,Z2845⟩⟩,⟨⟨(R u76 Z594 76),(R Z4047 u8 8),(R (R Z7652 u88 88) u104 104),(R u76 Z594 76)⟩,⟨(R u93 Z1489 93),Z5117,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2337 45),(R Z5737 u96 96),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3047 u124 124),Z6574,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3373,(R Z6818 u88 88),(R u65 Z62 65)⟩,⟨Z980,(R (R Z4503 u60 60) u124 124),Z980,Z980⟩,⟨(R u103 Z1808 103),Z5301,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 (R u98 Z2554 98) 113),Z6010,(R u113 (R u98 Z2554 98) 113),(R u113 (R u98 Z2554 98) 113)⟩⟩,⟨⟨(R Z269 u8 8),Z3614,Z7093,(R Z269 u8 8)⟩,⟨Z1167,(R Z4761 u8 8),Z1167,Z1167⟩,⟨Z2044,Z5438,Z2044,Z2044⟩,⟨Z2762,(R Z6202 u104 104),Z2762,Z2762⟩⟩,⟨⟨Z466,Z3849,Z7513,Z466⟩,⟨Z1369,(R Z4862 u8 8),Z1369,Z1369⟩,⟨Z2247,(R Z5602 u96 96),Z2247,Z2247⟩,⟨Z2867,Z6424,Z2867,Z2867⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4203,(R Z7679 u88 88),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1505 29),Z5172,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2385 45),(R (R Z5758 u60 60) u124 124),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3195,(R Z6608 u104 104),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3455,(R Z6858 u104 104),(R u1 Z100 1)⟩,⟨(R Z1037 u88 88),(R Z4550 u96 96),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u98 Z1847 98),(R Z5323 u20 20),(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R u113 Z2602 113),Z6050,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z291,Z3691,(R Z7269 u104 104),Z291⟩,⟨Z1205,(R (R Z4784 u8 8) u20 20),Z1205,Z1205⟩,⟨Z2152,Z5469,Z2152,Z2152⟩,⟨Z2784,(R Z6246 u88 88),Z2784,Z2784⟩⟩,⟨⟨(R u76 Z501 76),Z3879,(R Z7543 u104 104),(R u76 Z501 76)⟩,⟨Z1403,(R Z4899 u8 8),Z1403,Z1403⟩,⟨(R u45 Z2297 45),(R Z5654 u96 96),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u113 Z2939 113),(R Z6460 u88 88),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z724,(R Z4254 u20 20),Z7731,Z724⟩,⟨(R u29 Z1556 29),(R Z5196 u20 20),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u16 Z2442 16),(R (R Z5814 u60 60) u124 124),(R u16 Z2442 16),(R u16 Z2442 16)⟩,⟨Z3244,Z6652,Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),Z3503,(R Z6947 u88 88),(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨Z1101,(R (R Z4662 u60 60) u124 124),Z1101,Z1101⟩,⟨(R u109 Z1917 109),(R Z5357 u20 20),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R (R Z2652 u20 20) u60 60),Z6086,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨Z331,Z3733,Z7318,Z331⟩,⟨Z1307,(R Z4809 u8 8),Z1307,Z1307⟩,⟨(R u98 Z2182 98),(R (R Z5507 u60 60) u124 124),(R u98 Z2182 98),(R u98 Z2182 98)⟩,⟨Z2820,Z6350,Z2820,Z2820⟩⟩,⟨⟨(R u76 Z541 76),(R Z3999 u8 8),(R Z7571 u88 88),(R u76 Z541 76)⟩,⟨(R u76 Z1453 76),(R Z5082 u20 20),(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨(R u109 Z2320 109),Z5698,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z2996 u124 124),(R Z6492 u88 88),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4343,(R Z7798 u104 104),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u16 Z1618 16),(R (R Z5232 u60 60) u124 124),(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨(R u49 Z2492 49),(R (R Z5866 u60 60) u124 124),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3279,Z6682,Z3279,Z3279⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3326,Z6758,(R u65 Z26 65)⟩,⟨Z934,Z4435,Z7833,Z934⟩,⟨Z1765,(R (R Z5274 u60 60) u124 124),Z1765,Z1765⟩,⟨Z2522,(R Z5982 u88 88),Z2522,Z2522⟩⟩,⟨⟨Z194,Z3579,Z7035,Z194⟩,⟨(R Z1144 u88 88),(R (R Z4723 u60 60) u124 124),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u103 Z2020 103),(R (R (R Z5409 u20 20) u60 60) u124 124),(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u113 Z2720 113),Z6168,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z3811,Z7495,(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1353,(R (R (R Z4846 u8 8) u60 60) u124 124),Z1353,Z1353⟩,⟨Z2232,Z5577,Z2232,Z2232⟩,⟨Z2850,Z6394,Z2850,Z2850⟩⟩,⟨⟨(R u76 Z601 76),(R Z4146 u96 96),(R (R Z7661 u88 88) u104 104),(R u76 Z601 76)⟩,⟨(R u93 Z1493 93),(R (R Z5135 u60 60) u124 124),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2357 109),(R Z5741 u96 96),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3051,Z6582,Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3385,(R Z6828 u88 88),(R u65 Z66 65)⟩,⟨Z986,(R Z4518 u96 96),Z986,Z986⟩,⟨Z1818,Z5305,Z1818,Z1818⟩,⟨(R u113 (R u98 Z2558 98) 113),Z6018,(R u113 (R u98 Z2558 98) 113),(R u113 (R u98 Z2558 98) 113)⟩⟩,⟨⟨Z276,Z3642,Z7206,Z276⟩,⟨Z1186,(R Z4767 u8 8),Z1186,Z1186⟩,⟨(R (R Z2053 u8 8) u39 39),Z5442,(R (R Z2053 u8 8) u39 39),(R (R Z2053 u8 8) u39 39)⟩,⟨Z2771,Z6212,Z2771,Z2771⟩⟩,⟨⟨(R Z483 u12 12),Z3855,Z7518,(R Z483 u12 12)⟩,⟨Z1382,(R Z4867 u8 8),Z1382,Z1382⟩,⟨(R (R Z2268 u12 12) u60 60),(R (R Z5614 u60 60) u124 124),(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,⟨(R Z2887 u104 104),Z6432,(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4219,(R Z7685 u88 88),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1509 29),(R (R Z5180 u60 60) u124 124),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2398 45),Z5779,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3205,(R Z6616 u104 104),Z3205,Z3205⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3462,Z6863,(R u1 Z104 1)⟩,⟨(R Z1041 u88 88),(R (R Z4579 u60 60) u124 124),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1854,(R Z5334 u20 20),Z1854,Z1854⟩,⟨(R u113 Z2612 113),Z6058,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z296,Z3710,Z7284,Z296⟩,⟨(R (R Z1224 u8 8) u20 20),(R (R (R Z4788 u8 8) u20 20) u96 96),(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨(R Z2160 u34 34),Z5474,(R Z2160 u34 34),(R Z2160 u34 34)⟩,⟨Z2796,Z6260,Z2796,Z2796⟩⟩,⟨⟨Z510,Z3883,Z7547,Z510⟩,⟨Z1408,(R Z5057 u20 20),Z1408,Z1408⟩,⟨(R u45 Z2302 45),(R (R (R Z5660 u60 60) u96 96) u124 124),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z2965,(R Z6468 u88 88),Z2965,Z2965⟩⟩,⟨⟨(R Z772 u80 80),(R Z4298 u20 20),(R Z7773 u104 104),(R Z772 u80 80)⟩,⟨(R u29 Z1566 29),(R Z5203 u20 20),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u16 Z2455 16),Z5846,(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3259,Z6660,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u8 8) u12 12) u20 20),Z3528,Z6953,(R (R (R Z166 u8 8) u12 12) u20 20)⟩,⟨Z1112,(R (R Z4682 u60 60) u124 124),Z1112,Z1112⟩,⟨Z1940,(R (R Z5366 u20 20) u96 96),Z1940,Z1940⟩,⟨Z2661,Z6096,Z2661,Z2661⟩⟩,⟨⟨(R u103 Z335 103),Z3739,(R Z7362 u104 104),(R u103 Z335 103)⟩,⟨Z1315,(R Z4813 u8 8),Z1315,Z1315⟩,⟨Z2198,Z5522,Z2198,Z2198⟩,⟨(R u103 Z2827 103),Z6358,(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨(R u76 Z545 76),(R Z4021 u8 8),(R Z7606 u104 104),(R u76 Z545 76)⟩,⟨(R u29 Z1471 29),(R Z5091 u96 96),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2324 109),(R (R Z5702 u60 60) u124 124),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3015,Z6508,Z3015,Z3015⟩⟩,⟨⟨Z883,Z4354,(R Z7804 u104 104),Z883⟩,⟨(R u16 Z1626 16),(R (R Z5244 u60 60) u124 124),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u49 Z2496 49),(R (R Z5870 u60 60) u124 124),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3293,Z6687,Z3293,Z3293⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z3313 u96 96) u124 124),Z6700,(R u1 Z7 1)⟩,⟨Z908,Z4374,(R Z7810 u104 104),Z908⟩,⟨(R u98 Z1749 98),Z5256,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u113 Z2506 113),Z5954,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u76 Z175 76),Z3545,Z7002,(R u76 Z175 76)⟩,⟨Z1119,(R (R Z4698 u60 60) u124 124),Z1119,Z1119⟩,⟨(R Z1949 u34 34),(R Z5377 u20 20),(R Z1949 u34 34),(R Z1949 u34 34)⟩,⟨Z2673,(R Z6124 u88 88),Z2673,Z2673⟩⟩,⟨⟨Z343,Z3762,Z7377,Z343⟩,⟨Z1327,(R Z4822 u8 8),Z1327,Z1327⟩,⟨Z2212,(R Z5532 u96 96),Z2212,Z2212⟩,⟨(R u103 Z2832 103),(R Z6372 u104 104),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z554,(R Z4033 u8 8),(R Z7634 u88 88),Z554⟩,⟨(R u29 Z1477 29),(R (R Z5099 u60 60) u124 124),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2330 45),(R Z5720 u96 96),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3038,Z6520,Z3038,Z3038⟩⟩⟩,⟨⟨⟨Z35,Z3339,Z6773,Z35⟩,⟨(R Z960 u20 20),(R (R Z4459 u60 60) u124 124),Z7844,(R Z960 u20 20)⟩,⟨Z1789,(R (R Z5282 u60 60) u124 124),Z1789,Z1789⟩,⟨(R u49 Z2529 49),Z5996,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3589,Z7084,(R u65 Z232 65)⟩,⟨Z1149,(R Z4751 u8 8),Z1149,Z1149⟩,⟨(R (R u103 Z2025 103) u104 104),(R (R (R Z5415 u20 20) u60 60) u124 124),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2748,Z6184,Z2748,Z2748⟩⟩,⟨⟨(R u65 Z441 65),Z3825,(R Z7505 u88 88),(R u65 Z441 65)⟩,⟨Z1358,(R (R Z4852 u8 8) u96 96),Z1358,Z1358⟩,⟨Z2238,(R (R Z5584 u60 60) u124 124),Z2238,Z2238⟩,⟨Z2856,(R Z6404 u88 88),Z2856,Z2856⟩⟩,⟨⟨(R (R u76 Z612 76) u80 80),Z4174,(R (R Z7666 u88 88) u104 104),(R (R u76 Z612 76) u80 80)⟩,⟨(R u93 Z1498 93),(R (R (R Z5145 u60 60) u96 96) u124 124),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2362 109),(R Z5746 u96 96),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6594,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3422,Z6849,(R u98 (R u65 Z71 65) 98)⟩,⟨Z1024,(R Z4535 u96 96),Z1024,Z1024⟩,⟨Z1827,(R (R Z5311 u60 60) u124 124),Z1827,Z1827⟩,⟨(R u49 Z2579 49),Z6028,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z284,Z3651,(R Z7231 u88 88),Z284⟩,⟨(R Z1195 u88 88),(R (R Z4773 u8 8) u96 96),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 Z2110 109),(R Z5457 u96 96),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2776,Z6224,Z2776,Z2776⟩⟩,⟨⟨Z492,Z3868,Z7534,Z492⟩,⟨Z1391,(R Z4885 u8 8),Z1391,Z1391⟩,⟨(R u76 Z2275 76),Z5643,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z2893,Z6442,Z2893,Z2893⟩⟩,⟨⟨Z714,Z4238,Z7703,Z714⟩,⟨(R u93 Z1534 93),(R (R Z5187 u60 60) u124 124),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z5787 u60 60) u124 124),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,⟨Z3211,Z6632,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3489,Z6874,(R u65 Z125 65)⟩,⟨(R u93 Z1077 93),(R (R Z4610 u60 60) u124 124),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1869 u104 104),(R Z5342 u20 20),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u113 Z2617 113),(R Z6072 u104 104),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z314,Z3719,Z7309,Z314⟩,⟨(R u93 Z1281 93),(R (R Z4798 u8 8) u20 20),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u98 Z2171 98),(R (R Z5496 u60 60) u124 124),(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨(R Z2811 u39 39),Z6272,(R Z2811 u39 39),(R Z2811 u39 39)⟩⟩,⟨⟨Z529,(R Z3982 u8 8),Z7554,Z529⟩,⟨Z1413,Z5069,Z1413,Z1413⟩,⟨(R u109 Z2313 109),(R (R Z5677 u60 60) u124 124),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2982,(R Z6478 u88 88),Z2982,Z2982⟩⟩,⟨⟨(R u16 Z781 16),Z4322,Z7782,(R u16 Z781 16)⟩,⟨(R u93 Z1591 93),Z5215,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R Z2483 u80 80) u104 104),Z5855,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3266,Z6670,Z3266,Z3266⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3317,Z6722,(R u1 Z18 1)⟩,⟨Z923,Z4403,Z7818,Z923⟩,⟨(R u98 Z1755 98),(R Z5263 u96 96),(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R u113 Z2511 113),Z5962,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u76 Z181 76),Z3550,(R Z7010 u104 104),(R u76 Z181 76)⟩,⟨Z1131,Z4707,Z1131,Z1131⟩,⟨(R u98 Z1967 98),(R Z5398 u20 20),(R u98 Z1967 98),(R u98 Z1967 98)⟩,⟨(R Z2678 u124 124),(R Z6140 u104 104),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z347,Z3767,Z7395,Z347⟩,⟨Z1343,(R Z4828 u8 8),Z1343,Z1343⟩,⟨Z2220,(R (R (R Z5539 u60 60) u96 96) u124 124),Z2220,Z2220⟩,⟨Z2841,Z6380,Z2841,Z2841⟩⟩,⟨⟨Z558,(R Z4043 u8 8),(R Z7639 u88 88),Z558⟩,⟨(R u93 Z1486 93),Z5111,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2334 45),(R Z5734 u96 96),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3044,Z6532,Z3044,Z3044⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3355,Z6809,(R u1 Z40 1)⟩,⟨Z970,Z4495,Z7848,Z970⟩,⟨(R u103 Z1798 103),(R (R Z5295 u60 60) u124 124),(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 (R u98 Z2551 98) 113),Z6004,(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩⟩,⟨⟨Z256,Z3595,Z7089,Z256⟩,⟨Z1158,(R Z4756 u8 8),Z1158,Z1158⟩,⟨(R u103 Z2029 103),Z5427,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2755,Z6198,Z2755,Z2755⟩⟩,⟨⟨Z455,Z3830,(R Z7509 u88 88),Z455⟩,⟨Z1363,(R (R (R (R Z4856 u8 8) u60 60) u96 96) u124 124),Z1363,Z1363⟩,⟨Z2242,Z5593,Z2242,Z2242⟩,⟨Z2860,(R Z6418 u104 104),Z2860,Z2860⟩⟩,⟨⟨(R (R u76 Z616 76) u80 80),Z4187,(R Z7674 u88 88),(R (R u76 Z616 76) u80 80)⟩,⟨(R u29 Z1502 29),Z5158,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2381,(R (R (R Z5750 u60 60) u96 96) u124 124),Z2381,Z2381⟩,⟨Z3181,(R Z6602 u104 104),Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3451,Z6854,(R u1 Z91 1)⟩,⟨Z1031,(R (R (R Z4543 u60 60) u96 96) u124 124),Z1031,Z1031⟩,⟨Z1837,(R Z5317 u20 20),Z1837,Z1837⟩,⟨(R u49 Z2589 49),Z6038,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z288,Z3675,Z7259,Z288⟩,⟨(R Z1199 u88 88),(R Z4780 u8 8),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u109 Z2122 109),(R (R (R Z5461 u60 60) u96 96) u124 124),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2781,Z6240,Z2781,Z2781⟩⟩,⟨⟨(R u76 Z498 76),Z3876,(R Z7540 u104 104),(R u76 Z498 76)⟩,⟨Z1400,(R Z4894 u8 8),Z1400,Z1400⟩,⟨(R u76 Z2283 76),(R (R Z5647 u60 60) u124 124),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨(R u113 Z2928 113),(R Z6450 u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z720 u80 80),Z4246,(R Z7711 u104 104),(R Z720 u80 80)⟩,⟨Z1553,Z5192,Z1553,Z1553⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z5808 u60 60) u124 124),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,⟨Z3235,Z6640,Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3498,Z6882,(R u65 Z129 65)⟩,⟨Z1091,Z4619,Z1091,Z1091⟩,⟨(R u109 Z1906 109),(R Z5351 u20 20),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z2649 u60 60),Z6080,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z328,Z3726,Z7314,Z328⟩,⟨(R u93 Z1293 93),(R Z4803 u8 8),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2178,Z5502,Z2178,Z2178⟩,⟨Z2817,Z6284,Z2817,Z2817⟩⟩,⟨⟨(R Z536 u12 12),(R Z3991 u8 8),Z7560,(R Z536 u12 12)⟩,⟨(R (R (R Z1439 u12 12) u20 20) u60 60),(R Z5074 u20 20),(R (R (R Z1439 u12 12) u20 20) u60 60),(R (R (R Z1439 u12 12) u20 20) u60 60)⟩,⟨(R u109 Z2317 109),(R (R Z5695 u60 60) u124 124),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z2993 u124 124),(R Z6486 u88 88),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u16 (R (R Z799 u8 8) u12 12) 16),Z4331,Z7794,(R u16 (R (R Z799 u8 8) u12 12) 16)⟩,⟨(R u93 Z1595 93),Z5223,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R (R Z2487 u80 80) u104 104),(R (R Z5863 u60 60) u124 124),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3273,Z6678,Z3273,Z3273⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3321,Z6743,(R u65 Z22 65)⟩,⟨Z931,Z4418,Z7826,Z931⟩,⟨(R u98 (R Z1761 u97 97) 98),Z5268,(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,⟨(R u113 Z2517 113),Z5976,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z186,Z3568,Z7017,Z186⟩,⟨Z1141,Z4715,Z1141,Z1141⟩,⟨(R u103 Z2015 103),(R Z5404 u20 20),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨(R u113 Z2708 113),Z6154,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3797,Z7492,(R (R Z402 u88 88) u104 104)⟩,⟨Z1348,(R Z4839 u8 8),Z1348,Z1348⟩,⟨Z2225,(R (R Z5569 u60 60) u124 124),Z2225,Z2225⟩,⟨Z2846,Z6388,Z2846,Z2846⟩⟩,⟨⟨(R u76 Z595 76),(R Z4126 u20 20),(R Z7654 u88 88),(R u76 Z595 76)⟩,⟨(R u93 Z1490 93),Z5120,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2338 45),(R Z5738 u96 96),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R Z3048 u124 124),Z6576,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3375,(R (R Z6821 u88 88) u104 104),(R u65 Z63 65)⟩,⟨Z983,Z4506,Z983,Z983⟩,⟨(R u103 Z1809 103),Z5302,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u113 Z2555 113),Z6012,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z270 u8 8),Z3615,Z7165,(R Z270 u8 8)⟩,⟨Z1169,(R Z4763 u8 8),Z1169,Z1169⟩,⟨Z2047,Z5439,Z2047,Z2047⟩,⟨Z2763,(R Z6204 u104 104),Z2763,Z2763⟩⟩,⟨⟨Z478,Z3850,(R Z7514 u104 104),Z478⟩,⟨Z1370,(R Z4863 u8 8),Z1370,Z1370⟩,⟨Z2253,(R Z5603 u96 96),Z2253,Z2253⟩,⟨Z2868,Z6426,Z2868,Z2868⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4210 u96 96),(R Z7680 u88 88),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1506 29),(R (R Z5175 u60 60) u124 124),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2386 45),(R (R Z5771 u60 60) u124 124),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3196,(R Z6610 u104 104),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3456,(R Z6860 u104 104),(R u1 Z101 1)⟩,⟨(R Z1038 u88 88),Z4563,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u98 Z1848 98),(R (R (R Z5324 u20 20) u60 60) u124 124),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u113 Z2603 113),Z6052,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z293,Z3694,(R Z7270 u104 104),Z293⟩,⟨Z1210,(R (R Z4785 u8 8) u20 20),Z1210,Z1210⟩,⟨(R Z2157 u34 34),(R (R Z5470 u60 60) u124 124),(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨Z2785,(R Z6248 u88 88),Z2785,Z2785⟩⟩,⟨⟨Z502,Z3880,(R Z7544 u104 104),Z502⟩,⟨Z1404,(R (R (R Z4901 u8 8) u60 60) u124 124),Z1404,Z1404⟩,⟨(R u45 Z2298 45),(R Z5656 u96 96),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z2942,(R (R Z6462 u88 88) u104 104),Z2942,Z2942⟩⟩,⟨⟨(R u16 Z729 16),(R Z4258 u20 20),(R Z7769 u104 104),(R u16 Z729 16)⟩,⟨(R u29 Z1557 29),(R (R Z5197 u20 20) u96 96),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨Z2452,(R (R Z5815 u60 60) u124 124),Z2452,Z2452⟩,⟨Z3246,Z6654,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z3505,Z6950,(R (R Z163 u8 8) u12 12)⟩,⟨Z1107,(R (R Z4663 u60 60) u124 124),Z1107,Z1107⟩,⟨Z1924,(R Z5358 u20 20),Z1924,Z1924⟩,⟨(R (R Z2653 u20 20) u60 60),Z6088,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨Z332,Z3735,Z7323,Z332⟩,⟨Z1309,(R (R (R Z4810 u8 8) u60 60) u124 124),Z1309,Z1309⟩,⟨Z2185,Z5516,Z2185,Z2185⟩,⟨(R u103 Z2821 103),Z6352,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨(R u76 Z542 76),(R (R Z4006 u8 8) u96 96),(R Z7575 u88 88),(R u76 Z542 76)⟩,⟨(R (R Z1461 u96 96) u124 124),(R Z5083 u20 20),(R (R Z1461 u96 96) u124 124),(R (R Z1461 u96 96) u124 124)⟩,⟨(R u109 Z2321 109),(R (R Z5699 u60 60) u124 124),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z2997,Z6500,Z2997,Z2997⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4347,(R Z7800 u104 104),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u16 Z1623 16),(R Z5236 u96 96),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u49 Z2493 49),(R (R Z5867 u60 60) u124 124),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3280,Z6683,Z3280,Z3280⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3327,Z6759,(R u65 Z28 65)⟩,⟨Z936,Z4447,Z7835,Z936⟩,⟨Z1773,Z5278,Z1773,Z1773⟩,⟨(R u49 Z2523 49),(R Z5984 u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3581,Z7039,(R u1 Z195 1)⟩,⟨(R Z1145 u88 88),(R (R Z4726 u60 60) u124 124),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u103 Z2021 103),(R Z5410 u20 20),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2731,Z6172,Z2731,Z2731⟩⟩,⟨⟨Z406,Z3813,Z7499,Z406⟩,⟨Z1354,(R Z4847 u8 8),Z1354,Z1354⟩,⟨Z2233,(R (R Z5578 u60 60) u124 124),Z2233,Z2233⟩,⟨Z2851,Z6396,Z2851,Z2851⟩⟩,⟨⟨(R u76 Z605 76),Z4151,(R (R Z7662 u88 88) u104 104),(R u76 Z605 76)⟩,⟨(R u93 Z1494 93),(R Z5139 u96 96),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2358 109),(R Z5742 u96 96),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6584,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3388,Z6830,(R u65 Z67 65)⟩,⟨Z988,(R Z4519 u96 96),Z988,Z988⟩,⟨Z1823,Z5306,Z1823,Z1823⟩,⟨Z2575,Z6020,Z2575,Z2575⟩⟩,⟨⟨Z277,Z3644,(R Z7207 u104 104),Z277⟩,⟨Z1187,(R (R Z4768 u8 8) u20 20),Z1187,Z1187⟩,⟨(R (R Z2054 u8 8) u39 39),(R Z5443 u96 96),(R (R Z2054 u8 8) u39 39),(R (R Z2054 u8 8) u39 39)⟩,⟨Z2772,Z6214,Z2772,Z2772⟩⟩,⟨⟨(R u76 Z486 76),Z3856,Z7520,(R u76 Z486 76)⟩,⟨Z1383,(R Z4872 u8 8),Z1383,Z1383⟩,⟨Z2269,Z5616,Z2269,Z2269⟩,⟨(R (R Z2889 u88 88) u104 104),Z6434,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4227,(R Z7686 u88 88),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1510 29),Z5183,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u109 Z2409 109),(R (R Z5780 u60 60) u124 124),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3206,(R Z6620 u104 104),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3467,Z6864,(R u65 Z115 65)⟩,⟨Z1042,Z4595,Z1042,Z1042⟩,⟨(R u98 Z1858 98),(R Z5335 u20 20),(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨(R u113 Z2613 113),Z6060,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z297,Z3712,Z7285,Z297⟩,⟨(R (R Z1226 u8 8) u20 20),(R (R Z4789 u8 8) u20 20),(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨(R Z2161 u34 34),Z5475,(R Z2161 u34 34),(R Z2161 u34 34)⟩,⟨Z2805,(R Z6262 u104 104),Z2805,Z2805⟩⟩,⟨⟨Z512,Z3884,Z7548,Z512⟩,⟨Z1409,Z5058,Z1409,Z1409⟩,⟨(R u45 Z2303 45),(R Z5661 u96 96),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R Z2968 u60 60),(R Z6470 u88 88),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R Z773 u80 80),(R (R (R Z4302 u20 20) u60 60) u124 124),(R Z7774 u104 104),(R Z773 u80 80)⟩,⟨(R u29 Z1567 29),(R (R (R Z5205 u20 20) u60 60) u124 124),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2456,(R (R Z5850 u60 60) u124 124),Z2456,Z2456⟩,⟨Z3260,Z6662,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R (R (R Z167 u8 8) u12 12) u20 20),Z3531,(R Z6973 u88 88),(R (R (R Z167 u8 8) u12 12) u20 20)⟩,⟨Z1114,(R (R Z4683 u60 60) u124 124),Z1114,Z1114⟩,⟨(R Z1945 u34 34),(R (R Z5367 u20 20) u96 96),(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨Z2664,Z6098,Z2664,Z2664⟩⟩,⟨⟨(R u103 Z336 103),Z3756,Z7364,(R u103 Z336 103)⟩,⟨Z1316,(R Z4814 u8 8),Z1316,Z1316⟩,⟨Z2199,Z5526,Z2199,Z2199⟩,⟨Z2828,Z6360,Z2828,Z2828⟩⟩,⟨⟨(R u76 Z546 76),(R Z4023 u8 8),(R Z7611 u104 104),(R u76 Z546 76)⟩,⟨(R u29 Z1472 29),Z5092,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2325 109),(R (R Z5705 u60 60) u124 124),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3018,Z6510,Z3018,Z3018⟩⟩,⟨⟨(R Z904 u20 20),(R (R Z4358 u60 60) u124 124),(R Z7805 u104 104),(R Z904 u20 20)⟩,⟨Z1628,(R Z5247 u96 96),Z1628,Z1628⟩,⟨(R u49 Z2497 49),Z5871,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3298,Z6688,Z3298,Z3298⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39333 ok39333)
