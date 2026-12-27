import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1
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
private def s11713 : Store4 := (node (node (node (node (node (lf 77978150488493595035746308) (lf 57729796874309) (lf 3424597) (lf 130853695766576)) (node (lf 26939175837705) (lf 53332287332377) (lf 9663873040) (lf 26939175837705)) (node (lf 319523) (lf 7852597349) (lf 10603724830) (lf 319523)) (node (lf 11363464594523139899412) (lf 1139548161054703836) (lf 16912449600) (lf 11363464594523139899412))) (node (node (lf 13221798021) (lf 14027366541) (lf 3187075) (lf 13221798021)) (node (lf 85771907383428) (lf 6510321749) (lf 86865713807384) (lf 85771907383428)) (node (lf 1044931881714614408) (lf 15503777959) (lf 116559775957036) (lf 1044931881714614408)) (node (lf 1548349) (lf 3514795) (lf 698139315632504846) (lf 1548349))) (node (node (lf 7453250302387237781643) (lf 123709085524113) (lf 1008913529518686238) (lf 7453250302387237781643)) (node (lf 963857191810515078) (lf 6510338135) (lf 1144037459110920216) (lf 963857191810515078)) (node (lf 130304007577741) (lf 1135037413930598572) (lf 138550143057966) (lf 130304007577741)) (node (lf 4362592287) (lf 3440927) (lf 792708307113869320) (lf 4362592287))) (node (node (lf 87420906365067) (lf 48934106488855) (lf 963880282359513160) (lf 87420906365067)) (node (lf 10478164998020038606868) (lf 123709958095056) (lf 1134992876326354972) (lf 10478164998020038606868)) (node (lf 8781505959783715651726) (lf 16980549845) (lf 14227767350) (lf 8781505959783715651726)) (node (lf 14295834821) (lf 3408183) (lf 96766553096206) (lf 14295834821)))) (node (node (node (lf 1138823) (lf 57729259970569) (lf 3490135) (lf 127556503011396)) (node (lf 10134659219) (lf 761931) (lf 95667175669776) (lf 10134659219)) (node (lf 1466531) (lf 16443547845) (lf 117658348077086) (lf 1466531)) (node (lf 11437260579116744491030) (lf 1148555360443678942) (lf 138551887888456) (lf 11437260579116744491030))) (node (node (lf 13355786375) (lf 1062970472298741900) (lf 963859940119330832) (lf 13355786375)) (node (lf 1237015) (lf 6241820701) (lf 95661806960664) (lf 1237015)) (node (lf 11745452171) (lf 1908937) (lf 139649520484396) (lf 11745452171)) (node (lf 8389140541) (lf 3457297) (lf 630578720528236552) (lf 8389140541))) (node (node (lf 9731940491) (lf 16309199059) (lf 1008913530458210348) (lf 9731940491)) (node (lf 48929945329673) (lf 778327) (lf 8264852999531353325596) (lf 48929945329673)) (node (lf 1433647) (lf 140203773452463) (lf 123151745286196) (lf 1433647)) (node (lf 4228243487) (lf 3162407) (lf 891787498916200456) (lf 4228243487))) (node (node (lf 96217938927759) (lf 103367511432038939215052822) (lf 1008923977362178134) (lf 96217938927759)) (node (lf 990895282651873428) (lf 15101313232) (lf 123155772080156) (lf 990895282651873428)) (node (lf 35737416622097) (lf 17114783975) (lf 1144037459110920246) (lf 35737416622097)) (node (lf 5839069255) (lf 3359035) (lf 7674521155976508391444) (lf 5839069255)))) (node (node (node (lf 1204363) (lf 57730333745161) (lf 3408225) (lf 936856480538820676)) (node (lf 14161207443) (lf 1827037) (lf 109960827043856) (lf 14161207443)) (node (lf 1368103) (lf 7047274567) (lf 139648580960286) (lf 1368103)) (node (lf 516147) (lf 9408965512754617893054) (lf 138552693194836) (lf 516147))) (node (node (lf 13355901063) (lf 12322920488879407022094) (lf 109962102112280) (lf 13355901063)) (node (lf 47832447049751) (lf 16980386013) (lf 116553870213144) (lf 47832447049751)) (node (lf 24741897609229) (lf 1941613) (lf 11677384750) (lf 24741897609229)) (node (lf 4094009373) (lf 3490073) (lf 7674521149379438624776) (lf 4094009373))) (node (node (lf 11611119757) (lf 134704470204565) (lf 1335348) (lf 11611119757)) (node (lf 1261056275853262856) (lf 15101321431) (lf 8264925057125391384604) (lf 1261056275853262856)) (node (lf 61026184060967) (lf 16443662547) (lf 14362001460) (lf 61026184060967)) (node (lf 17114325167) (lf 3359023) (lf 1098953083654438920) (lf 17114325167))) (node (node (lf 783705509597364358) (lf 999917328870719638) (lf 15033720928) (lf 783705509597364358)) (node (lf 10551816850382935736334) (lf 1925351) (lf 8264925058224903012382) (lf 10551816850382935736334)) (node (lf 11879686289) (lf 2007273) (lf 1135017065582231616) (lf 11879686289)) (node (lf 1035945575395639430) (lf 3440961) (lf 96767089967126) (lf 1035945575395639430)))) (node (node (node (lf 7158066364012550996100) (lf 1925323) (lf 3539297) (lf 7158066364012550996100)) (node (lf 46732801155093) (lf 1827019) (lf 138548129792016) (lf 46732801155093)) (node (lf 1035923583015338118) (lf 15638257863) (lf 11543167020) (lf 1035923583015338118)) (node (lf 1564861) (lf 8389402689) (lf 139652339056726) (lf 1564861))) (node (node (lf 40133852274697) (lf 6510223377) (lf 954852741669879836) (lf 40133852274697)) (node (lf 963857191810515078) (lf 14832803997) (lf 1008923970718318616) (lf 963857191810515078)) (node (lf 90673421238059478307651620) (lf 16980484325) (lf 116559910174766) (lf 90673421238059478307651620)) (node (lf 16980091037) (lf 3473693) (lf 9127526408) (lf 16980091037))) (node (node (lf 25840603766799) (lf 1098995421161226388) (lf 1597494) (lf 25840603766799)) (node (lf 1286299) (lf 14967038111) (lf 10469425180) (lf 1286299)) (node (lf 131403519221903) (lf 68727329169461) (lf 17046683700) (lf 131403519221903)) (node (lf 1614019) (lf 3391797) (lf 96766418878476) (lf 1614019))) (node (node (lf 1187857) (lf 48934106603593) (lf 16912769148) (lf 1187857)) (node (lf 999886538786652302) (lf 1925283) (lf 86865714003998) (lf 999886538786652302)) (node (lf 133052920774802) (lf 2072827) (lf 1135024762163740736) (lf 133052920774802)) (node (lf 57730333745223) (lf 3547567) (lf 96768163708966) (lf 57730333745223))))) (node (node (node (node (lf 1106053) (lf 44535120437257) (lf 3539285) (lf 134152230699056)) (node (lf 10035389090457605750796) (lf 48933972287513) (lf 85771570872336) (lf 10035389090457605750796)) (node (lf 1351843) (lf 7047258149) (lf 109961766567966) (lf 1351843)) (node (lf 11363716799950764785700) (lf 1139548161054572732) (lf 17046683712) (lf 11363716799950764785700))) (node (node (lf 2617434119) (lf 15906513037) (lf 3416479) (lf 2617434119)) (node (lf 116558702747794) (lf 8389402717) (lf 1008893184392282136) (lf 116558702747794)) (node (lf 1400875) (lf 197919140266084) (lf 117659287601196) (lf 1400875)) (node (lf 4362575925) (lf 3547567) (lf 10403102742) (lf 4362575925))) (node (node (lf 1155085) (lf 5839167571) (lf 10940039198) (lf 1155085)) (node (lf 13745439023113) (lf 794719) (lf 16912449560) (lf 13745439023113)) (node (lf 6936768500368374268044) (lf 1957999) (lf 139649654702126) (lf 6936768500368374268044)) (node (lf 8523358271) (lf 3473695) (lf 7674728314962298044424) (lf 8523358271))) (node (node (lf 96216999387275) (lf 65426780905495) (lf 13423370312) (lf 96216999387275)) (node (lf 10478164998020038606860) (lf 123709958095056) (lf 109961632350236) (lf 10478164998020038606860)) (node (lf 1450033) (lf 16443547861) (lf 14362001462) (lf 1450033)) (node (lf 15369576645) (lf 3424567) (lf 9530179598) (lf 15369576645)))) (node (node (node (lf 1204359) (lf 57730333810761) (lf 3539287) (lf 13288276038)) (node (lf 12013707411) (lf 1007709) (lf 9664102416) (lf 12013707411)) (node (lf 1351717) (lf 15369543845) (lf 123155906297886) (lf 1351717)) (node (lf 11437512784544503578646) (lf 1148555360443678910) (lf 139651399532616) (lf 11437512784544503578646))) (node (node (lf 10134610055) (lf 7449747527) (lf 10939924496) (lf 10134610055)) (node (lf 30238650343447) (lf 8389369885) (lf 4295393304) (lf 30238650343447)) (node (lf 15772016811) (lf 16040960235) (lf 11677368366) (lf 15772016811)) (node (lf 4094074925) (lf 3490065) (lf 639585919782993928) (lf 4094074925))) (node (node (lf 9731940485) (lf 14295916691) (lf 11544059948) (lf 9731940485)) (node (lf 1261021641035644936) (lf 6376054815) (lf 86871887822876) (lf 1261021641035644936)) (node (lf 26941189349415) (lf 139654017663206) (lf 524340) (lf 26941189349415)) (node (lf 8523341871) (lf 3309863) (lf 936823495189987336) (lf 8523341871))) (node (node (lf 96217938911367) (lf 103367511432038389123694614) (lf 14362632278) (lf 96217938911367)) (node (lf 990895282651873420) (lf 15101296848) (lf 138548935098396) (lf 990895282651873420)) (node (lf 35737416605713) (lf 17114783959) (lf 16912449590) (lf 35737416605713)) (node (lf 1035945575462789314) (lf 3391803) (lf 9932832788) (lf 1035945575462789314)))) (node (node (node (lf 1335435) (lf 110514274869385) (lf 3440993) (lf 8560226106682844512324)) (node (lf 1220629) (lf 1810643) (lf 116557896908816) (lf 1220629)) (node (lf 10847144907794593103878) (lf 7986798631) (lf 8264925065921484406828) (lf 10847144907794593103878)) (node (lf 516139) (lf 8523849825) (lf 139652204838996) (lf 516139))) (node (node (lf 13356032135) (lf 1712209) (lf 117658683621400) (lf 13356032135)) (node (lf 118208171532435) (lf 15101304989) (lf 123151745286168) (lf 118208171532435)) (node (lf 26941055082509) (lf 16980484331) (lf 954858784151830574) (lf 26941055082509)) (node (lf 8389107741) (lf 3375389) (lf 675614716802023432) (lf 8389107741))) (node (node (lf 6346382602072256233604) (lf 1098999269653364932) (lf 1597492) (lf 6346382602072256233604)) (node (lf 1261056275853246472) (lf 17114603743) (lf 95667980976156) (lf 1261056275853246472)) (node (lf 25841409253391) (lf 16443662515) (lf 15033172020) (lf 25841409253391)) (node (lf 17114325151) (lf 3408175) (lf 1107960283043397640) (lf 17114325151))) (node (node (lf 783713206245908618) (lf 1108007568553951382) (lf 15033983072) (lf 783713206245908618)) (node (lf 10551960965571011592206) (lf 1990887) (lf 95668115193886) (lf 10551960965571011592206)) (node (lf 97318457409680) (lf 16510779624) (lf 14227767360) (lf 97318457409680)) (node (lf 48933166964805) (lf 3473729) (lf 10067050518) (lf 48933166964805)))) (node (node (node (lf 13221568645) (lf 1663115) (lf 3178857) (lf 13221568645)) (node (lf 46732801187861) (lf 1826971) (lf 139647641436176) (lf 46732801187861)) (node (lf 1450149) (lf 16577847527) (lf 1008900880973955116) (lf 1450149)) (node (lf 1548467) (lf 3293443) (lf 138553498501216) (lf 1548467))) (node (node (lf 13490069641) (lf 15101206729) (lf 963859940924637212) (lf 13490069641)) (node (lf 117658348609682) (lf 2072797) (lf 14362001432) (lf 117658348609682)) (node (lf 90673421238059478307651596) (lf 139104127590573) (lf 117659421818926) (lf 90673421238059478307651596)) (node (lf 1564735) (lf 3522845) (lf 127552476479496) (lf 1564735))) (node (node (lf 2080514063) (lf 9003002017000365523092) (lf 123158389325888) (lf 2080514063)) (node (lf 1302683) (lf 17114587295) (lf 954848888547180572) (lf 1302683)) (node (lf 131403384938639) (lf 16980549875) (lf 123151745286198) (lf 131403384938639)) (node (lf 1630403) (lf 3424565) (lf 792710506137124876) (lf 1630403))) (node (node (lf 9346855575561) (lf 48934106603545) (lf 16913031292) (lf 9346855575561)) (node (lf 999903581552459926) (lf 1990851) (lf 1008893184392478750) (lf 999903581552459926)) (node (lf 29140480991253) (lf 2089211) (lf 15033172032) (lf 29140480991253)) (node (lf 48933166964745) (lf 3359055) (lf 108863462883376) (lf 48933166964745))))) (node (node (node (node (lf 1204357) (lf 57730333745221) (lf 3359063) (lf 108864805060676)) (node (lf 10035389090457605750792) (lf 53332287234073) (lf 86871082516496) (lf 10035389090457605750792)) (node (lf 1368227) (lf 16443613413) (lf 116558836432926) (lf 1368227)) (node (lf 11363716799950764785684) (lf 1139548160517701820) (lf 116561655005256) (lf 11363716799950764785684))) (node (node (lf 4765048839) (lf 990906280788394124) (lf 3383707) (lf 4765048839)) (node (lf 116558232961156) (lf 6510321693) (lf 10603446296) (lf 116558232961156)) (node (lf 3154485291) (lf 1621353597059760200) (lf 123156845821996) (lf 3154485291)) (node (lf 4362575917) (lf 3383707) (lf 10067337238) (lf 4362575917))) (node (node (lf 24740957921293) (lf 5839151123) (lf 13087522846) (lf 24740957921293)) (node (lf 48929945346069) (lf 8523620447) (lf 17046683672) (lf 48929945346069)) (node (lf 8707709976289488486564) (lf 8523735087) (lf 442420) (lf 8707709976289488486564)) (node (lf 4228309039) (lf 3490079) (lf 882780299661443080) (lf 4228309039))) (node (node (lf 87420906365063) (lf 103366625961301253300994070) (lf 14228414548) (lf 87420906365063)) (node (lf 846763051944411276) (lf 15101313244) (lf 116558702215196) (lf 846763051944411276)) (node (lf 35737416622125) (lf 2023543) (lf 15033172022) (lf 35737416622125)) (node (lf 15369674949) (lf 3473719) (lf 130851414065166) (lf 15369674949)))) (node (node (node (lf 1335431) (lf 48933703852041) (lf 3318163) (lf 127556637229126)) (node (lf 14161191059) (lf 1007711) (lf 9664118800) (lf 14161191059)) (node (lf 15369347237) (lf 9003074085041038983332) (lf 9298167906335885885470) (lf 15369347237)) (node (lf 11437512780695877238806) (lf 1148555360443547838) (lf 117661971955796) (lf 11437512780695877238806))) (node (node (lf 11208351879) (lf 12322848423588385046542) (lf 89620666875928) (lf 11208351879)) (node (lf 47830836387863) (lf 15101305045) (lf 426008) (lf 47830836387863)) (node (lf 26941055131685) (lf 16040943819) (lf 95661807026222) (lf 26941055131685)) (node (lf 4094074909) (lf 3408153) (lf 7674512142180183867400) (lf 4094074909))) (node (node (lf 95118293082253) (lf 8929188018558074372242) (lf 11678277678) (lf 95118293082253)) (node (lf 10330573011789929414664) (lf 778271) (lf 8264916049926136627228) (lf 10330573011789929414664)) (node (lf 26941189349391) (lf 131407344877742) (lf 13422362676) (lf 26941189349391)) (node (lf 8523341855) (lf 3391789) (lf 8560226073697495678984) (lf 8523341855))) (node (node (lf 6420178585566483398790) (lf 135804116066455) (lf 14362894422) (lf 6420178585566483398790)) (node (lf 8117414155484147122316) (lf 1892581) (lf 139648446742556) (lf 8117414155484147122316)) (node (lf 11879702701) (lf 2023669) (lf 17046683702) (lf 11879702701)) (node (lf 963880284776317062) (lf 3375425) (lf 936830092259754004) (lf 963880284776317062)))) (node (node (node (lf 1335443) (lf 936859236700815496) (lf 3490145) (lf 1044942872669519940)) (node (lf 29139004497941) (lf 1810635) (lf 117657408552976) (lf 29139004497941)) (node (lf 10847144912192639614982) (lf 6912794663) (lf 95669054717996) (lf 10847144912192639614982)) (node (lf 417835) (lf 8523849793) (lf 123159664394326) (lf 417835))) (node (node (lf 1122313) (lf 6510223433) (lf 1597464) (lf 1122313)) (node (lf 118208171532423) (lf 1810645) (lf 524312) (lf 118208171532423)) (node (lf 59926403915789) (lf 139104127639725) (lf 1008901980485582894) (lf 59926403915789)) (node (lf 12684992669) (lf 3391773) (lf 107761266884616) (lf 12684992669))) (node (node (lf 1171471) (lf 990909030104334484) (lf 123158389325878) (lf 1171471)) (node (lf 237595) (lf 15101321375) (lf 10469408796) (lf 237595)) (node (lf 61026049777679) (lf 9224480056519836713138) (lf 1144037459110920244) (lf 61026049777679)) (node (lf 1441187619047702576) (lf 3457327) (lf 5460875833932270125068) (lf 1441187619047702576))) (node (node (lf 783713206245908614) (lf 9076798001593970114710) (lf 1135030262339436640) (lf 783713206245908614)) (node (lf 10551960982613777399830) (lf 1892515) (lf 1008893184392462366) (lf 10551960982613777399830)) (node (lf 1466419) (lf 1024123) (lf 1135023662652096576) (lf 1466419)) (node (lf 57729259987013) (lf 3506497) (lf 8707601875600417259542) (lf 57729259987013)))) (node (node (node (lf 10000375941) (lf 15906463885) (lf 3482023) (lf 10000375941)) (node (lf 117108525670547) (lf 1728715) (lf 85766202163224) (lf 117108525670547)) (node (lf 1908901) (lf 16040911015) (lf 11543248940) (lf 1908901)) (node (lf 1548459) (lf 3449251) (lf 139653010145376) (lf 1548459))) (node (node (lf 900799099506311300) (lf 14027399313) (lf 10940022812) (lf 900799099506311300)) (node (lf 117657878806662) (lf 1810589) (lf 15033171992) (lf 117657878806662)) (node (lf 97318390292621) (lf 15906676909) (lf 123156980039726) (lf 97318390292621)) (node (lf 4362592311) (lf 3359007) (lf 738665111585325064) (lf 4362592311))) (node (node (lf 3154255887) (lf 1098999269653250196) (lf 1335360) (lf 3154255887)) (node (lf 1269899) (lf 1843297) (lf 1008892084880932892) (lf 1269899)) (node (lf 7010555477762724118670) (lf 16443662549) (lf 524342) (lf 7010555477762724118670)) (node (lf 1663171) (lf 3522869) (lf 82472901722126) (lf 1663171))) (node (node (lf 26939175854093) (lf 53332287348761) (lf 17046986878) (lf 26939175854093)) (node (lf 999903581552459918) (lf 1990819) (lf 10603642910) (lf 999903581552459918)) (node (lf 64324987412517) (lf 2056435) (lf 1135030259721961536) (lf 64324987412517)) (node (lf 57729259986953) (lf 3457359) (lf 11811881008) (lf 57729259986953))))) (node (node (node (node (lf 1335429) (lf 48933166948361) (lf 3424599) (lf 13154058308)) (node (lf 7674638247921714299016) (lf 761939) (lf 94567664025616) (lf 7674638247921714299016)) (node (lf 1400995) (lf 15906676933) (lf 8265105202209998159902) (lf 1400995)) (node (lf 65424633159703) (lf 2089087) (lf 117661166649416) (lf 65424633159703))) (node (node (lf 10134560903) (lf 1062963874826322060) (lf 89619861536784) (lf 10134560903)) (node (lf 116558702747780) (lf 8389369941) (lf 11543085080) (lf 116558702747780)) (node (lf 11745468587) (lf 1908965) (lf 138550008840236) (lf 11745468587)) (node (lf 4362575901) (lf 3408145) (lf 11812167728) (lf 4362575901))) (node (node (lf 86321394720907) (lf 14430150867) (lf 783720904101576748) (lf 86321394720907)) (node (lf 48929945346057) (lf 6510338079) (lf 711654507326717980) (lf 48929945346057)) (node (lf 8707709976289488486540) (lf 140203773485231) (lf 116553870213172) (lf 8707709976289488486540)) (node (lf 4228309023) (lf 3522847) (lf 8560172030501967134728) (lf 4228309023))) (node (node (lf 96216999387271) (lf 103367511432038939215151126) (lf 14228676692) (lf 96216999387271)) (node (lf 990878240020267148) (lf 123709958095056) (lf 117658213859356) (lf 990878240020267148)) (node (lf 26941189365777) (lf 17114783987) (lf 1135030259721961526) (lf 26941189365777)) (node (lf 8412670170696942895236) (lf 3506487) (lf 792711605648752654) (lf 8412670170696942895236)))) (node (node (node (lf 1597575) (lf 57729796874249) (lf 3375457) (lf 15570108504)) (node (lf 12013723795) (lf 680011) (lf 9664200720) (lf 12013723795)) (node (lf 1026915284114751620) (lf 7986815079) (lf 138549069316126) (lf 1026915284114751620)) (node (lf 11437512784544503480342) (lf 1148555359906676926) (lf 123159530176596) (lf 11437512784544503480342))) (node (node (lf 13355835527) (lf 12322920488879407054862) (lf 94568939094040) (lf 13355835527)) (node (lf 47832447000599) (lf 1843421) (lf 442392) (lf 47832447000599)) (node (lf 59926672416811) (lf 9224444023324234301610) (lf 1008901980485500974) (lf 59926672416811)) (node (lf 8389107765) (lf 3424537) (lf 666607517547266056) (lf 8389107765))) (node (node (lf 10537279629) (lf 102762974726248130400632852) (lf 123158389325876) (lf 10537279629)) (node (lf 1261056275853262868) (lf 8523603999) (lf 94568469331996) (lf 1261056275853262868)) (node (lf 26941189316623) (lf 16577896691) (lf 14227767348) (lf 26941189316623)) (node (lf 12819226783) (lf 3457325) (lf 1044909887320686600) (lf 12819226783))) (node (node (lf 711647915559436422) (lf 1108007568553951430) (lf 1144031964036055126) (lf 711647915559436422)) (node (lf 1302559) (lf 1876131) (lf 94568603549726) (lf 1302559)) (node (lf 11879702673) (lf 2023657) (lf 13422362688) (lf 11879702673)) (node (lf 1035937878814244998) (lf 3408193) (lf 90170020102166) (lf 1035937878814244998)))) (node (node (node (lf 1597587) (lf 1044949476249731208) (lf 3514795) (lf 1044949469739286608)) (node (lf 46731190542357) (lf 1827027) (lf 123154966773776) (lf 46731190542357)) (node (lf 11745419399) (lf 16040927463) (lf 11543150636) (lf 11745419399)) (node (lf 94905178124558540946620442) (lf 8523620417) (lf 138552827412566) (lf 94905178124558540946620442))) (node (node (lf 13745036271621) (lf 5436416017) (lf 783715955829489692) (lf 13745036271621)) (node (lf 86871553228934) (lf 16980353237) (lf 14227767320) (lf 86871553228934)) (node (lf 90671650296583557193433100) (lf 15906726061) (lf 11677466670) (lf 90671650296583557193433100)) (node (lf 16980091053) (lf 3440925) (lf 108860778528776) (lf 16980091053))) (node (node (lf 1140973579) (lf 1098999269653364884) (lf 1335350) (lf 1140973579)) (node (lf 253979) (lf 17114587351) (lf 85766202376220) (lf 253979)) (node (lf 91277957943850287122169870) (lf 2007157) (lf 16912449588) (lf 91277957943850287122169870)) (node (lf 581699) (lf 3506479) (lf 639588118806249484) (lf 581699))) (node (node (lf 783713206178758790) (lf 53332287348821) (lf 1135030264486920288) (lf 783713206178758790)) (node (lf 10551960982613777399822) (lf 1990891) (lf 10603626526) (lf 10551960982613777399822)) (node (lf 3691421747) (lf 1040507) (lf 14362001472) (lf 3691421747)) (node (lf 40136939708425) (lf 3522881) (lf 936831191771381782) (lf 40136939708425)))) (node (node (node (lf 13221666949) (lf 15906513093) (lf 3449251) (lf 13221666949)) (node (lf 117108525670533) (lf 9224371956932425629850) (lf 10469212184) (lf 117108525670533)) (node (lf 1908873) (lf 16577781959) (lf 109962706092076) (lf 1908873)) (node (lf 9224227824150015983770) (lf 3482023) (lf 139654889193596) (lf 9224227824150015983770))) (node (node (lf 9597722763) (lf 15101206673) (lf 13087506460) (lf 9597722763)) (node (lf 117658348609670) (lf 16980353181) (lf 1135030259721961496) (lf 117658348609670)) (node (lf 103915728511117) (lf 16980484269) (lf 9298167915131978907694) (lf 103915728511117)) (node (lf 4362592303) (lf 3408159) (lf 747672310840082440) (lf 4362592303))) (node (node (lf 3154370575) (lf 1761367) (lf 1597504) (lf 3154370575)) (node (lf 10478020865789331144716) (lf 12986944728738600517712) (lf 10469507100) (lf 10478020865789331144716)) (node (lf 8781505959783715651750) (lf 16980549861) (lf 138546787123254) (lf 8781505959783715651750)) (node (lf 1728707) (lf 3359031) (lf 91268994875406) (lf 1728707))) (node (node (lf 26939175854089) (lf 48934106505241) (lf 17047249022) (lf 26939175854089)) (node (lf 8191210140077751713934) (lf 8929278100447367282850) (lf 1008893184392560670) (lf 8191210140077751713934)) (node (lf 64324987297813) (lf 2056427) (lf 1144037459110920256) (lf 64324987297813)) (node (lf 48933703852101) (lf 3391829) (lf 127555160834096) (lf 48933703852101))))))
set_option maxRecDepth 524288 in
private def p11713 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x55a350c04301bd077602d862a814f077405344cd83aa19dc0d384cc8d3f187434d469d87da1874343469b83821a1a1d0c1d50742021234cc05101c91326264805909a11a5e0e98055081918ae31583c284d70b34058822d03d20a3c135422d846e07a41164695801217821dcc1c901ed0c4618883b88d27015410d44f1837e07042784691817a03ea347c61d075d1a360b4853c897312e405884a28d1711cc23882fe81bb0dac06e43c5875e07241e243a187420fd227dc1c1037a13ea289c16902d6144a297c1bf037a14ba1fdc1d107f51a2600485e100ba016c278461f8c3e07521a8c2db03a619c407d862106d600ac1a84223844603aa343c05b059a03da342c16b0a491a0e338844707fd1a061a482fe828f06d402881468cff016405580f08cfb0d0c1ff467b81620b2c07a46638556195a0f1c1e30619060e0d581828c4b0b04312465582d2198a079c2cb01e510960d684248227009408940fd81b603f2087c2bf0ca90086010810e8cf30b541724677834a05ac0ea46758552195a30cc0ab0c3119ce16580ad01e9189613b86248ce30b6c0e9838c8cdf0cfc1a7430986d20c2210dc1d3043519b60de81d4865f06f40c7c16503a906360c781910319022e045832e8cd7078410b430180ea0c02223c31b069910de21b8045088d19a61b5826e8ccf0d6c1c146658912123c331c165090d007e00f83ce88030cac200466186c2095a079c0ad01e50fc61f183f086ff0dfc196829e8cbf041c082815c8cbb0a94212401d86960074325465b816602d400c4659854a195e0d8804501c50ae615c83610cab06e41c14653848609ec1274195857e0652325c2bf0c9519460e8864f86d60b5c1c6438f83a20e3a326c04f0695192e0dc80e88c9306e41a58223069d0d161a2815681cf013c073464786b20612322c2af0c79190e159863c87c304b40c043c5878a055a1ebc19707c206221e2c3c507ad06560dc84068307065409681828c8306440c2463f847e0b9a204c409031518f616982e48c77062c201c3e307810b8e16982e287770eec2014629847e0ba218fc31f017d109604a80e088470d841c142ad855a107414b8252883f0b44172441d855a0b921f4c06902c1032e06583ad87560eb218ac03103d9044e18a81128233022c0bc402d805a04621a9c2d307190cbe1a9817883d7007c0f5431d84320cba114c29705c5089e1138295045104660ad831d02310c1e04483e9060d105e1ad82fe882b074c206c2db0c41094615e80e683d709440f543cb805207b210dc2db01fd010610d8040800300041e543f985aa1882173c2af05cd0fae14b82568123077404843a783620e9a180c1f90601038606a80e081e3035c07840f781ae03da071c0d501c5037e06a80de81eb035c07a40f381ae03ca089c101022503f60e780fc878f0fe41e343bb87f20eea1efc41708290ec620b83b08003103400043a9883a0ea21edc41f07b5065e2118196873710941ef419787d6065a000c39b0001043e081810e869f0de41a743af859a0eba1c4c37b07110e361bd838c871f0dec1c740e581b20392073c0d901cd03b606c80ec865f0dfc197438386f20e0a1c0c379070105e60848178849b077c12640f981b603e207fc0db01fd0ffe1bd863a87d3018400c4351817a004403840dd85ae0372189c42307fd0c2e1da81d481230d4414f809104990c06180830a84bb10941f4819684b30964149825c83cf07640f3430986ce0bfa0f7c32b0699061e1d583be822b04041898187022904fe0e982db01f504f609f813d033d00ce01981ee84e7091c13941eb83b20c2205fc1db03d502ee05f800b01750f3e04480a0864b0ab41714311883a0f3a185c3110649043e185810e807f00fc0294307811202e217bc30705ed029604480a4883700fc03642eb81b618a414f42e985d60a4417443e3883e0f8a075c0d901d51006082831d05fd01d603a841a86fb107c200435186fa0d4414f463b85b6074c1c74637856a078411243bd81ae071c05580f4875f035c0e4805f01ed03ee06d80fa87230e741e043858af616741ca859a869f0aec1c240a786f20e0c1c2834f060a0bfa051c0a3000a029a0f8c03103e10d561bd8367071a0a5c1aa426d883e0eba0f8c1db04da0c7c0f840dd83a20dec1c8404181ba01020f6c1db03d907be0ed81ee864318dc1de41ef864207ba08cc105023118e604480b68c6f10942074635813e027400c43fb824e058212ac2b504a90f7621283fa87470e8c1ee440786f20e12202c42508090ff61d58410873f0e7c1fe43cd88460f321d2c3a507f608c21cec39d080d1026204841707cd0d2e06c834a8c370af430d463387b6107c1db434b857e0d2a1c5c37b07150d2e0dc80ea85ef0cac1a0415f824e057a179c2f305ee0d2a318c1070212067a317c49102d6147a316c1bd079118ae1cf83a901050ed61f783ab88460ed21d0c3a1075503f603580fc8c53024407d43d988460f620eec1dd03be0a7a313c1770309189612182668c47035415580e08843055c0ca818a879305dc0c543098612079a03ac421079101ce02c85e0801301cc004807487ef0e8c1fb43d5883a0f521e8c42507a1188606d80fc8c3f0fb430ec42507790f1620b83c48c37036402881b501d50e9e06a804501c6020c1da8423074d03a606c80e88c33035c16381c101e9) (ReplayFast.packedGroup 6 0x23e0da80d9011e022409e80e483af15942bd859b0352075a0bcc08b00f205e20ebc57b0aa6062e0de83f082fb016c2854179866205ca0afc0db06f618c4354403f866600fa0adc177038e062a0abc1b50d31050e08784e88217010c1a540cb82ee075a045c59d00220e140ad857b021e0d5c0dc835f0aa615942c781a30216141c045850b02ee12f435780990195022e09381b906f203640e7819f0116192a085c55302ee068c08783570386055a028c1b500a21a640a18093021606020adc011070a043c1ab815b0af505060a0817282b71a340e185530aca068c0bb815783aa0fbc1ec851b0309052e0a5818882730264329411787820f8c08b4121824a06ac0cb411782ee1a82065c3bf07b20612012c3cd032e05f409c401181960094211812103a201e40ab816d02b600440af838d052211cc08b859b036e199a0afc47306ce045a008c1d107160d9c008415b8026003432f41178d0204342cd81b706760eb2008c07903a205b4093837b07f60e3c0af829b022e01bc0088179033e06dc2cd415782ae06a40e881e3071a0e2c2a984e908e211cc2858297052207043438565077e05dc1d584c10c46056c2c741e383a2193c1b284fb0aa6142c2ca85650d0e05dc058863a82af137419c815682b7024c1b1825682af0aac19a85488243032c012842300f2055c1bd81d101b60bec1ff83470ce20b6c0b681270c9e092420a860101f60c240ad810d064e04841b685db000a0cf40f142fb8c6206dc23a424988ee0bec0db819e82af009421180cb07fe19c42a984e908e211cc1a382db02da0744184810d064e105407d815b0152048401a86b90979032e2748553049200940ab81b707a206dc0d0868d09e2032c30f84be87a314d42be84ff0556016419a42498aa6055c21182db03320e3407d80a906ca06842bd868d04910d4603c8350849314bc1f8856482af13a42bd815704921a3428941578aa614f4211857b02d214bc0d3856503aa0fb41f783d107360eac35b81570b1d075e0d681d70d6d01b6009800d00d90926012866f0491029e0e9837b01b618c4053840680170044005807084930924274437f86d609ca124c59b0aa609242bd80cb8aca142c06584bc866b13fc2ad81c70d0a12cc07881870849092627483350aa5055e15a81c505b6074c06d837b07fe19c41a183650c5a02a410d805502ae048c0cf824906fe111a19ac423035a074c0b183350a7e15f42b381bf03aa0fb41e8839b08410cd60d680d503a6058c1ba853d0aca07140bb83350246065c1e9840c866b19c41b381d306f6036c16d819f094605e2053c335014d032e0e082ab035a0254055842501960ecc1d5861d07de03c403f81d4898306b435b86330c8d078e086812103c600f217dc2fb002e05e2251c08f01f50ca6194866a884700941c2841b836e19ba1dac3b50d6d105e346857a86bf0adc21141d781361aca012c0250a4900060eb800080d7187435f4025804a13a201fc1370611009620d8417004a141c0e7804500f20d7c2ec841505b6193c01f806b0b8203ea20bc417083715ec27d85650aa601140d8867707da0fbc30e83ab0d56037c04a84a2882f0094198816306bf01140d8835f0ad215542bf84c1037a025433b83b501bd0d7e2a9857b06be12f41f780950756037a1afc1c3099904de15d81368673016c27f40f380b603ca198c3ff02b21052188c3570661009629280250a7904de19c835f0701009609b831100f205cc01284c90d290d3e15d834f07060ccc19c8416804b0c4403c85a7024a01142ec841b0bc2016427a84ff09e200941f78676826f04dc292417b86c20e0209bc311026e05ec26884dd024a06fc33b83ed082a0f4402a867d02ad05ee0bd855286630cc41c0417b8a7a04dc188817b037e07142ad417b87fe0d0c092804502f6195c145802507a60d1634b815682f704940e983b307a2103209bc553062213a429e8045035604dc06f8095097904de09b812507660eac1e883ef0cee0d142bf4137837e072c2bf4025836203541d583cd032e037c0bd81368003009400081128d7f0fb433b46bd8a161aac2b240cf819e0eda124c24b049205e235dc3b3076e09741ed83e0839b073434346b9812a032a1f8c3f10c59191e04d864686c70d8c1ae868087e30fc40ea46b7835a0aa404d80e08cf7071c33d4403876e0f6c0c0418b81620b2c0c5840301e91ad61ed83c08d6718cc0c246b186c60bfa357c4bd0cfe1672342c4ff096602ac2ad4681868e1a02283c6850af50d0605780ab0a0d09560f08254860b0c141a0465f80de197a356c247056a078412946ab838e1a1a353c2bf01b21a9c0ca46a985760d3c353c333014d1a4e05486928d130f04067c26d019d144e03c86888623144c18885348a37024c325431182d2059c28d413b862204ea352c2d901fd0a3e16483dd080a08bc14782668837106c001803e868b072c02e8344875b049c0b6814481a70eb406946a38552025c07040a786f219c41ff82db0636029a0d9c1b30c45180607d802b0c4105562fc85e102aa1802065c1b30196188a2f3c39b07650936126837e8bb7009c05e45c1800a02f203dc5db0b8201ec2f346a18156062a33fc2cf0779021611b80848a1b024c35044bf897e14fc286867f0acd108616d83ff0ce203ec310834306ca02a402a8420881b0ffc206834300aa)) (q (ReplayFast.packedGroup 6 0x14e003861b00f2001c1a583e907a2014c0e8814100da088c0ba85e080a701bc19f4007887a01e40038013020e0de403881dd039e042406d819f036e014c0378145067e0cc417f85d883bb090403c814508ba110c21e81c103ba0bfe02283f080e301e40a282f905ea00340098071069a106c03c8007002605cc02982fe848301bc12043f18836112a1f4c19507e10cfe12c8010864f059c02e83a684b3096422e417582ea110a0a2c163028a088a17fc1050bb2055421b405980fa01643154283873211e2127c243049d06ee06a83ed07de09741d58131037509661cb847c84af011406f422388ba088c215407d858e01f20a2c33f036e0512120c2f905ea0bbc17e868a81430b54193406f8c8a01bc22e80a108f1088e0b5844a82eb10ac02c844c81430e5423e4081859602b41e2406f856201bc0dc819504460ba2037c451000e005405083e902ea01bc12b846480df06b404d824100de09642f5406f87e2026c0778379001a004c21386b707661874037808100b606dc17f85d484b31a8c13d83b30c3a0962040c1070212016c34385a101010966158841f0c7a10a40e6846e84830ac412c83f9050609ec20f82e9048211821fcc2590562107c1748433048209e42184259813617aa12bc2b106c2095c12c822882eb10b400a8007014211441588175087202642f5827b083e10ea069c28301a5096608b8361043e09621f8c0070026106c02943e9856219e422141758562001c00a8361057202840ba437f85ae0dfa1e8c0d906f206e4318402d838200b2039c16700e50bfe2168045085d05860b082ff02b90f3616a863e856f15741cc86450ac9094e0e783f884630b2411b81e9046104ae09582b6849309241e885650aba0e6412941dd8d0e08e40ee4249879a13f41e885650aba115c1cb83990ada09242b543cd87d2013c24683cd0c3614621f4c55d07a215941f481b9073215aa1f4c5310aba0f442b283e907d70e5c2b643e987a215942ae8457073215ac1a783d386d20d2418043d18aba190c2b6839505d219242b543cd8392157403583ae8277011409d865886fb194c1be867284a70d2c2b5401f84ae007c12943c583821a2407a43b58d1e14c2127c2a90136093a1bec37d078103ae310819901d500be01781ec8713090c160826482eb0fac20e403f858e05d416f400f801e00fa0acc00f02b10d3e007834e86c7003c3404351801e0d8a184c00f06110bfe007840085d7003c32d417b801e18d2015c00f0055048600782fe8033003c00c410185ae0dac1c440e982420fba046c08d05d606640744049801e01240bd400f820211cc00783508683025c14085ea8673073c1f441df85a60e220edc2c305bd03de30f807e816f18ac07b401780d21052007c341016e074c16d8017001e1a4205bc00f002e02dc0ed8445078a0b0c21a845908a611b413e8339012a077a13ac2a50769077e21f809903720d7c23341db83b6077c16b836b04e90f1622f839908f5034e351809701a50eb613e83ad00fd0eee0e9864e874f0a941d343b981320ce21dac2df07fa08021d6c32105bd0cee057833a83ef10540fb83fe849f1adc1dd824e86db05941aec12500be0f1215ec2bd009e03b2073c2bd01cd07de034834c8203040423181d984760ba2080c10103ee076c08f81d903e60d720ecc1db03b218240fc860485cb0b5415982e486bb081430641018202183c08f81f682030d740fa810086bb076c305435188be0e5c23f434185ae0d020fbc1d903ee0d440fd81f30b690d460ed85b703ee07640ed82070c0907de0ed81d90c0e182c0fb85b88683076c0ef866882030764303400182020002028c1c1034605dc0ea805107d90cee04b80cf0d450ce6055868907790cd6157841e864f0abc172431d815e18b2183c3970ab10a761da81d4852b024c12c41b3853a0a5412941878366061c07a403f822e00fc338430183a20e2a17dc319017d0ade199831c853706b4070424983721a9a100c1ad0cb900ae015830683e3171410085ce837706c407140818376067a03fc1c10ce501f602c83b880f701ec03e85ab0102175a03ec07d00fe16a20a2c1030289078e01c80d083af08243084145820e05120bec2a3054215d20bdc04b003105e62af867b0af105d619080f482db18741de415f8d6e061c33d40518392035c028415986ba1ac20a9c1d302bd045e15b817a8227035404d86bb0d6d023e04d84030d6d022e0bb81ad012a19fc35a818080a318741cd825d01e2054c0c4402d8d3a19da008c08b06f6023c20b81d10022036428381b5024e067c0ba802d02c6154c2bd86bd03460efc1ec805081f7071c08b408f8226022c0e8864f01f6023a05cc02b0171023e016808f0ac9044e07d802d0a25023e05d808f0be103ee07d808b03a2044c1c581590c9e00b42b2817d005a02ec04785dc8227022c07d81d10c9e05b4016801106f60d941b4811302f2159404781d682f303640dc8631069d044e220844908b61154234844f038202c40d583f081f701e40b9861b0021023e1a084b8805b0044016861b0a0d00b604581d305b603ec3278601017a0054047867106ce0ffc2398415005a05e40a4868103e20c9c2fc85fb0bfe0db408985fd0602180a0bcc351011504f60e980d906f606e431886a6811f022c0e982db00220dec0bc860101f6023c0e9864f0179) (q (ReplayFast.packedGroup 6 0x23e0d6808e827b050c25e40e5854e039207cc1c501f104de02d8230825304f427940b587fe1a0c1958116816704dc2694065847a18da020c5d30b66098c2e4400780d2073c35280b50166019400381290081053e11a856e8287050c25a414d8a020e64287413d8a02059427740f384720b1c16f869f081d038613e80f306420432007c2db01b6003a006c54b001a14aa007c2bb01c1003618381d3037e04ac09e82bb001a054c0d084d5095a0a94327800f0aa2153c0ca827d0675050e1cc84c2826f0594267413582ca149a005c00b043504c61cc854082570e642ab410d8472076a078c0d7015603e4078814f029a0f5a07bc1c101ed041e155814081d303a42bd406183c218dc10c8227060a0182074c553004a059c0b1817102de03a409f83ff0ce202a41a183650a5e149429e8565024a18b41f283d5068903a6012859b02e205bc28580d706ea03a2071c0e3020b041408681b4820b07fc105820d0b8d038e0f885ca804b106c012408783560f641f08196804b00942bd401f848e007a01dc03b047a021a045c28704c9009629280e3020a022c28585530aca12f432684e9039e01a42ce81c306ee05dc012816300be163c09b835f022e06740b082f30671022e29281050aca12f42ce82cf01ae070c1bb81a5077a0efc30e855307b20fb40bb818f032e04b40c1808b06ae050a012c1bd034a075401283ee820b0164071c5650a4a14f40ee81bf034a193427484bd030e0fbc012855281c319c41ff8367088e01bc126402581aa02540bb802480df04dc1af8361022e066c0cc83550666038c037838b062e0dca012c3d90756038406f8181030a0a2c09a8131004901660e8813700b2041c0cd81e5020a04ac03741e586b60d5202cc2f1069201620b6c28d02d907760b2852481d314f429285530aca06fc0bb80e9030d06ee0b28052836b184c30b82070b99026e24e84b1013612aa0d4c217063208520cfc4b5072a130a0a3c14705bd033e0678424832b1514298818b0a31063e0d181d4831705940a04187834a06fc0c74147851e103a067c095019d04e60e4837c81cb0d6409c404d828e1992015c1b5009a04fc20a80050056039200ec01d014a192a04fc4c5072e12d204ec3bb02cd019e29483970a39018e24783970935006604f809d00c6019c00c417b8a020e5c2884175858e0a041dc414b898a0a042c94061856a01820a3c14b00f301e40a34119835a04620b3c0fd070900a6109802882b306c40dd413b836204ea0aac2cb075905460df81c109e5025e04a81868093025c2a3404785b20de40ca82bf0696007410e8049008d052e29b81670a39051e32a816b0a2902160428146818717b42e580c30bed04660bb80950309043610882050b85042e2478399093103f607e83970732167a07ec58307261602075c53700fa1402018c24704de00c413940d985460a9427040d3854a0a8426d40bd854a0a842724085867a0cdc0374055808612542bb80550a1207040ac861d07da070420d86770a45015602a81210085020e0db835e80b3038c18040558b2a0174021849500b208e4273841b010a148c1d3805500b610542844059892a08e40218495017a04f428480830a76042c02c40bd8372043c09b810706b604141b483008113092c07540858a4605ac2bb40838a7605a42bb405d8aee0e5c2cc40438b2e12ec2bb814b092a0174069804302aa148c284815102d60704343805b0b0e0f0c1d4808480870554291815102d6158c2c381bd046e19dc1f783f307560ea433184e705aa03f4129813f017a015404480430105034e02e857702960554093849503520dec16981d106a60e3c0a8831b06ce0d1c2c3806f00720dbc19e80d909ce034c2c6810303ca043418640d981b206d40ab8119033d05663438508810b00e4042405d8aee052c29d8155092a05a40df81a902a2161c02e8039046e0e820aac3950b310546157823b05c5052e2ca80fb8b2e0e642bb40f9877e0f040cb83e3029503b607d83bc81d7027412a40dd836a0134076406585b2037407f406183c208f40d98224808f0b6403080f901d6011c06e406180ca018400c40c1882a019403080c101cd010e0218250828b0b2c058867b07220992014c01b005200f20a0c1a706161092099c0af002904861588678822b017402d84f282270b0c1f683f507ba0f7c117828905bd023621285e70791012606c808d053d001e0038048801f001c0074109800e0562083c007069d041600383628207001c1a840e3800e0c2206ec00705d50306003817a8057001c015406f800e048200cc0070031008e0118114800f001c03740538346014a037c06f05f20bd417782fd0d160a0c22e40a785320a5c31b850d04a900160028003017901de11c832680e309dc1c4406d8492136202fc1b1022500960d58024802b068c0c54013859208b2006c1b7014d001e22e82f905ea0bbc17e800700de1a2a003c259000e01b42218105001a004c0388457002a113403b83af00be18742ef85e507da05440aa817108960694197401583a203741e8801480e3001c03682f905ea0d340e883d10c9e005621e846b054a0f4421e81a708860de4083800d002a042408180c108ae19ec05883bf0b4617bc1d5819f01c606dc225813300a501b617c82f503ed014e0e0861f0cf5001e215806f000e0f4402981d3067d) (ReplayFast.packedGroup 6 0xaec04f81ab00e20a9404a8201076e0f6c00a816b0282064c0c8813b0622061200ac001013e01c400a80a30682003a00ac0010b060b1404f8071000e002c07e8361047200c413a8055050a1ab42b7400f800215cc1cb85928017000400380628003000402c8007001e002c000400f802a003c000800988360454003800902e601e42f0401580020054003800a802b001c2428007001e000420d8489075e18741f681bf034601340ea400f80020054003803500170ffc341832d0ce20da40f780b507760b6c06d837b0576003c1c08091001500d6075861d081e00d415c85730542043414084b4806b14dc26f80770836147200ac007091d0006003810b05ba04f401f867107fe02741b2836906ce0d0c02a803500020e640668037026600540b180f9024e0212000c03502920b7409e8007007e027402a83ff068619c41b2810b047209f416085810aba0a8c0578000806b001c16e803f013a01543388365027a042c01d803502d204cc066403580760b7409e8007007e027402a827d058219c41b2810b0b0215741518177015e071409483c90ae60f9c1ef83b105be03440f18233006a0ca42b7403f85ba04f4003810b029a0b1c023865100aa09f40568049073200fc0a9802d054a024c07c8157013501260a682dd027a001c02a80ad04fa042c11c814f01c2016c07280d90bc6022405c85f2808f00ec0a682dd000e04f4085807d077e0eac100809b0c3603e40b9800900e500562c0816b0472005201fc0f30b0100ee0988536806f13ac261806d0ad500c613e82c104e9005600a8693058200c400f4001821a0194207841300ae0e6c202826d031a099c13480d1048a00dc0004031802a0fb408982610749007e0d1866c800f001c01d8307008e001c01d809f0062106c03382bb072e00fc038820107660eac30e83ef030e150c00f817b0c3215b200fc201076e0f6c15282d9039e01a407f856d015204640678357003e052a023c0070076027c0188397007e011c0dc817b06be164c0ba856c8077001c01f80310ca204041dd8343016600c401f864f03320d7c080834307761944003841b05760e0c1ab803b054a02c402486b701960ed41d94049817a14e201dc031000e00fc1dd8101068619443268060800f152c024809f0586013c26f820107661874003817b077a1572003c031007e012404f804f09be0a9410083b301aa106c03382d900ba001c0e78069009603fc05480cf050a05bc01d856e80bb06ac2c1853706ee072c092825d02ee1572027c0490062027c01f8047037205ec1af857302ea1572024c03f006219441dd864f03320d7c15d838306ae1934069805d00920a6c1d983b70c3a0f6c03783af009d01be250811909f1017624e84c709ae05d426d403f807e154401f805d006203ec20d852300b214ec326806f09ce163435b83ab07de061a07dc03f0aed00c609582dd007e03ec04e814d058e059c3278199019a0dac16b81090732050c1de8175077e00c42c8410985ba00fc07d809d029a0b1c0b3864f033203341b582d702860ef40ba83bf0ae600c61d5837f0062080431c82bd0135013e254852d02ea14ca01fc04f007e01c409a809f00da0fac0844135860e152a038c4ed072e137a01fc071007e0164095c12b0a9501c601f805900e2050c03680cc825310243124071807e013c02c809a80db0a94038403f826a013c084839700da0a9401f8543013e0c1c20d81bf0316019a059c52b09ee106c09c40b182a212940948140807f01bc01f800d0ce20ffc1b480b301620d5c0f782bb070102ce15284b70ac201c613e807080db134c27684d5093e06fc0d1841b0166063c07b83ed09960e6c338806d06ca0c72084c04f096a152c26f827d054a042209cc36d0a2d02f61b68520816309dc127406189a6132c20d80b306ba133a01fc061083600fa030c4f30a6214ac0af8538807f054405e8139075e0efc1e083ab073a051c2a285170a9e02c40b2835d04ee018401f41478d6e15840dd85208273069c0a8850502520a7427b4135809e026c152814304fa04d42ab80710ad504d613e82a50732152c084c0710ab903e628e83990a4d033616e8167056e15aa04dc4df073213aa024c09b0092025404c84da811719ec05880d70346014c0bb80f880e302bc06740658582051a030c22b00e1013e326808b05820b740b3814304fa0424060814d009e02b42a085810aae054c0d1809301ee055c09a404f82860b740b3810901820534056827d009e022c15183990a6e0724339803f078208cc136806102ae024c0a780cd00ca078401a81a880c3050c16e8167021203040a680ad054609f404583990a6e072401f8233009e01840a74109828609f416e816701160b0412f8109029a02b409c85910aae02640a9c3c50b0104e615183990a6e152c2b9809906b204e2084c13f01ce029600280a4811719340b88161058204241cc814d07a6050c13e80ad00fe155c1e0804f073a020404c859100ca054c2c4815503d2022a084c17102c214041e9814304fa02b4027854b029e01942b98175056e1602032c06503c2086408481b2829f14040a78179054600fc0e382b682f30b0412f857103d205f4143826508160f1c0bc417d807e071c2af40e58a9609f4160817d0ae60b7c2088581062603920b8c64d01f9058616e80170c9a059a0a9c2350b11)))) (q (q (ReplayFast.packedGroup 5 0x17405d819707c60a5c1488053003a048c0c4800b0222040c0ae801901ba096c01d82f7004204b409785f4801f00240158031001e0182015c0130346015c0de805902ee00d40b480f1002a0dd401b400f80c6015c00481bd002601640078169002a009401b809d0ce201740158365015e011c155808c801f018c004800f001a0054012809c801f003c02b81bd0026016401b802b020e011a031c057001206f400980590076059401a803100c2003400a8025006e02740838047027e039c06080a480c3003400a802502cd012e168804a80930a4c1144037804a00da00ac01500c2126415880490cf21212030c015091e0e54322849a80930124240405f82ee023c154805f02b2007a024c013002a018424c837500c612542478395093612340ad808b06ca01242444063891e123400981c100c212640d7837502ee0e5424d8651091203c401a4061802a0ac420f848d0156004c0bb8061091e07040d180d701de125405d807f01ee018c2d283bf036e021c2434063891e004c00e835f0925018604980950c96120a00ec27b003901461b0811705d2087c15640358156007c028816d07d9007604c8080802700d400980a109ed004e01a8013066a1542009c0610916152c34d80630ab2152c009851708360192009c54b03820184245801d09aa0efc1d5805b059601140b58675016e153c119803500c2122c2a5801d09aa0efc1d582af00c60b8402d83c3073e15640d380a70a9a004c14486570a2e020c032c3950aad018e030848b006a0b4c03282e707820e741e1839f006a08ec2a6805b00c60d0c0ef836504d61512032c06109161a6c2a5406387860e7c09b40618c5200d2000c00101d10096000802480bb00042ca4059800212f202bc0010ac9013e0d88256803b00042a982b3083e013c2ac84ad0aa202b42a583950aae06e41af854f04f600742f9404f8002190c2a9404d8b1215bc1ca858a80970ac4170404983a20d4a023c00109d100fe0718105007e06d41018614807f083c0eb403b8002149201bc0010b3500d600085528063000428540158002125a008c0010a79003e0008497001b0004008400b8002163a004c0010af5001e240816b094d000600081350012001c00084f700b20032004c0010255001e000813501de00040958059000e002401a40078002001c24540018002002c033841b01f9002e00080fd013e06ac00580150372043c1af8357001e0a8404c8281006205ac01b8419021900de1fb83a30c82063a018c001013e03f400a81b906be003c14082a10016043400a800101fa06e41af800f021e027c04c8357035610441ec86270ab90056005800101fa) (ReplayFast.packedGroup 4 0x106c253800705ca004c24f801f00be0fbc25b83ab06c2045c192804f043e0a52005c00b002f129400b8047033e011c25a81c10002012c20d823f094e005403581cc802f00040ec8001008e005c25b8051033d005e25d8017094a090c01f8145095d011e26286450001010602385b4806b01140204031806a183430780310c11014e00b860a806b00d401b80470c0900d630580350c0d013616882710526107a007c207001d0126104800e808f0814007404584fe003a01fc279001d00ee0fe800e807307ec007403783f2003a01ac1f5001d00c60f9800e805b0844007402b84760002012c039001d008611b800e800f001c25a401d8186007406280c90b6100762f685e9018e16b200cc03f042e003a00bc1e9001d004619a8000801f15bc00086450b16003c1c3804c801f003c0d384e30002004417285028023003c0d384e301de0042007c00f0022138c00082b1001a070c20d851f092218bc2818045059e1a6c02d83bf016e0eac11980df0cea012404986610b090046006861b0922147c0168502801f0484000400d8c520002005c3cd00010026174800180c2003c008800d002a005c0068015006e0dd40098001004a003c00880090346015c0de805902ee00c406b80ab00c2074416680ed01ea025c1b28651077e0f040238301071a)) (q (ReplayFast.packedGroup 3 0x5400f8025008a008c08d807a80170f2c0054007800e003400880050026006418f831506e607ac010801c802700441e540058022003408e811f06e20dbc02a82fb001a004c00a8007004a011401a85d10b7a02ec002817f006e0f3c2d74017801a01540168006801f005c00740238066010c18a80450b7a16fc2e785b30ba60c0c187832300ea008a016c04500a5003e2dd860f00721832005c00b001e00b40248606801f183c0078608802f005c016803b0c150086010801480030134000403785ca000200fc19f008d005e2dc80370b6d002e2dd80410b71001e0238001002e0b5425a8377038612bc0058015033e) (q (ReplayFast.packedGroup 1 0x340018007003600f40138001002d001e00180050061000e0028011001600340088055000e00bc0028029043e088405f81ed063e0bb400181e7022e) (ReplayFast.packedGroup 0 0x1200ac0018005001e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11713 : (runProg 5 (evenMask 217) (s11713,get4 s11713 0) p11713).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h16 h39 h56 h64 h80 h84 h92 h102 h103 h108 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u28 := (R u92 Z1413 92)
  have u91 := (R u124 (R u92 (R u84 Z1448 84) 92) 124)
  have u90 := (R u124 (R u92 (R u84 Z1454 84) 92) 124)
  have u96 := (R u124 (R u92 (R u84 Z1457 84) 92) 124)
  have u76 := (R u124 (R u92 (R u84 Z1459 84) 92) 124)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s11713 := ⟨⟨⟨⟨⟨(R u1 Z18 1),Z1830,Z3710,(R (R Z7430 u16 16) u80 80)⟩,⟨Z365,Z2255,(R (R (R Z4747 u56 56) u76 76) u120 120),Z365⟩,⟨(R u49 (R u1 Z846 1) 49),(R u49 Z2524 49),(R (R (R Z5264 u56 56) u96 96) u120 120),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1328 u28 28),(R Z3205 u128 128),(R (R (R Z5748 u56 56) u96 96) u120 120),(R Z1328 u28 28)⟩⟩,⟨⟨(R u65 Z71 65),(R u102 Z1963 102),Z3866,(R u65 Z71 65)⟩,⟨(R (R Z506 u76 76) u90 90),(R u45 Z2330 45),(R (R Z4926 u76 76) u96 96),(R (R Z506 u76 76) u90 90)⟩,⟨(R u84 Z1038 84),(R u113 Z2617 113),(R (R Z5490 u56 56) u120 120),(R u84 Z1038 84)⟩,⟨Z1500,Z3337,Z6102,Z1500⟩⟩,⟨⟨Z244,Z2074,Z4236,Z244⟩,⟨(R Z564 u91 91),(R u45 Z2383 45),(R Z5050 u76 76),(R Z564 u91 91)⟩,⟨Z1137,(R Z2782 u120 120),(R (R Z5582 u56 56) u120 120),Z1137⟩,⟨(R u29 Z1556 29),Z3463,(R Z6822 u108 108),(R u29 Z1556 29)⟩⟩,⟨⟨Z328,Z2198,Z4566,Z328⟩,⟨(R Z694 u16 16),(R (R Z2482 u108 108) u128 128),(R Z5146 u96 96),(R Z694 u16 16)⟩,⟨Z1198,(R u124 Z2984 124),(R (R (R Z5689 u56 56) u91 91) u120 120),Z1198⟩,⟨(R u102 Z1749 102),Z3574,(R (R Z7070 u16 16) u80 80),(R u102 Z1749 102)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z1834,Z3722,(R (R Z7447 u16 16) u80 80)⟩,⟨(R u65 Z434 65),(R u45 Z2299 45),(R (R Z4822 u56 56) u120 120),(R u65 Z434 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R u113 Z2556 113),(R (R Z5299 u56 56) u120 120),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1381 u28 28),(R Z3258 u128 128),(R (R Z5784 u56 56) u120 120),(R Z1381 u28 28)⟩⟩,⟨⟨(R u65 Z118 65),(R u102 Z1976 102),Z4026,(R u65 Z118 65)⟩,⟨Z512,(R u45 Z2336 45),(R (R Z4968 u76 76) u96 96),Z512⟩,⟨(R u93 Z1082 93),(R u124 (R u84 Z2674 84) 124),(R (R Z5505 u56 56) u120 120),(R u93 Z1082 93)⟩,⟨(R u29 Z1504 29),Z3395,(R Z6724 u108 108),(R u29 Z1504 29)⟩⟩,⟨⟨(R u102 Z277 102),(R u109 Z2115 109),Z4352,(R u102 Z277 102)⟩,⟨Z580,(R u45 (R u39 Z2393 39) 45),Z5068,Z580⟩,⟨Z1148,Z2831,(R (R Z5603 u90 90) u96 96),Z1148⟩,⟨(R u29 Z1567 29),Z3498,(R Z6849 u108 108),(R u29 Z1567 29)⟩⟩,⟨⟨Z334,Z2214,Z4676,Z334⟩,⟨(R Z720 u80 80),(R (R (R Z2486 u80 80) u108 108) u128 128),(R (R Z5183 u56 56) u120 120),(R Z720 u80 80)⟩,⟨Z1209,(R u124 Z3030 124),(R Z5701 u91 91),Z1209⟩,⟨(R u39 Z1770 39),Z3589,Z7180,(R u39 Z1770 39)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1838,Z3759,(R Z7741 u108 108)⟩,⟨(R u65 Z447 65),(R u109 Z2313 109),(R (R Z4864 u56 56) u120 120),(R u65 Z447 65)⟩,⟨Z936,(R u49 Z2578 49),(R (R Z5309 u56 56) u120 120),Z936⟩,⟨(R u29 Z1473 29),Z3263,(R (R Z5848 u56 56) u120 120),(R u29 Z1473 29)⟩⟩,⟨⟨(R u65 Z129 65),(R u39 Z2002 39),(R Z4082 u76 76),(R u65 Z129 65)⟩,⟨Z531,(R u109 Z2358 109),(R (R Z5005 u76 76) u96 96),Z531⟩,⟨Z1101,Z2734,(R (R (R Z5528 u56 56) u91 91) u120 120),Z1101⟩,⟨(R u29 Z1508 29),Z3437,Z6771,(R u29 Z1508 29)⟩⟩,⟨⟨(R u102 Z293 102),Z2182,(R (R (R Z4454 u56 56) u90 90) u120 120),(R u102 Z293 102)⟩,⟨(R (R Z590 u16 16) u28 28),(R u109 Z2409 109),Z5110,(R (R Z590 u16 16) u28 28)⟩,⟨Z1155,(R u113 Z2927 113),(R (R (R Z5639 u56 56) u90 90) u120 120),Z1155⟩,⟨(R u93 Z1594 93),Z3536,(R Z6866 u108 108),(R u93 Z1594 93)⟩⟩,⟨⟨(R Z349 u103 103),(R Z2237 u108 108),(R (R Z4694 u56 56) u120 120),(R Z349 u103 103)⟩,⟨(R Z745 u16 16),(R u113 Z2511 113),Z5230,(R Z745 u16 16)⟩,⟨(R u84 Z1239 84),(R u124 (R u92 Z3093 92) 124),(R Z5715 u96 96),(R u84 Z1239 84)⟩,⟨(R Z1817 u103 103),Z3616,(R (R Z7295 u16 16) u80 80),(R Z1817 u103 103)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u109 (R u102 Z1905 102) 109),Z3764,(R u65 Z34 65)⟩,⟨Z475,(R u109 Z2319 109),(R (R Z4899 u56 56) u120 120),Z475⟩,⟨(R Z988 u91 91),(R u113 Z2604 113),(R (R (R Z5450 u56 56) u91 91) u120 120),(R Z988 u91 91)⟩,⟨(R u93 Z1484 93),(R u64 Z3280 64),(R (R Z5859 u56 56) u120 120),(R u93 Z1484 93)⟩⟩,⟨⟨Z159,(R u39 Z2039 39),Z4162,Z159⟩,⟨(R Z560 u76 76),(R u109 Z2362 109),(R Z5042 u76 76),(R Z560 u76 76)⟩,⟨Z1117,(R u102 Z2777 102),(R (R Z5568 u56 56) u120 120),Z1117⟩,⟨(R u93 Z1536 93),Z3455,(R (R (R Z6786 u16 16) u80 80) u108 108),(R u93 Z1536 93)⟩⟩,⟨⟨Z308,(R Z2186 u108 108),(R (R (R Z4500 u56 56) u91 91) u120 120),Z308⟩,⟨(R u109 (R u93 Z654 93) 109),(R u109 Z2421 109),(R (R (R Z5134 u56 56) u91 91) u120 120),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1184,Z2965,(R (R (R Z5649 u56 56) u90 90) u120 120),Z1184⟩,⟨(R u113 (R u65 Z1695 65) 113),Z3564,(R (R Z6934 u16 16) u80 80),(R u113 (R u65 Z1695 65) 113)⟩⟩,⟨⟨Z353,Z2244,(R (R Z4714 u56 56) u120 120),Z353⟩,⟨(R Z772 u80 80),(R u113 Z2517 113),(R (R Z5247 u91 91) u96 96),(R Z772 u80 80)⟩,⟨(R (R Z1304 u90 90) u91 91),(R u109 (R u93 Z3141 93) 109),(R Z5741 u96 96),(R (R Z1304 u90 90) u91 91)⟩,⟨Z1826,Z3620,(R (R Z7411 u16 16) u80 80),Z1826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1831,Z3715,(R (R Z7431 u16 16) u80 80)⟩,⟨(R Z377 u16 16),Z2257,(R (R Z4764 u56 56) u120 120),(R Z377 u16 16)⟩,⟨(R u113 (R u65 Z866 65) 113),(R u49 Z2526 49),(R (R Z5273 u56 56) u120 120),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1329 u28 28),(R Z3207 u128 128),(R (R (R Z5749 u56 56) u96 96) u120 120),(R Z1329 u28 28)⟩⟩,⟨⟨(R u1 Z102 1),(R u102 Z1966 102),Z3875,(R u1 Z102 1)⟩,⟨(R (R Z508 u76 76) u90 90),(R u45 Z2332 45),(R Z4932 u76 76),(R (R Z508 u76 76) u90 90)⟩,⟨Z1042,(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R Z5495 u56 56) u120 120),Z1042⟩,⟨(R u29 Z1501 29),Z3339,(R (R Z6234 u16 16) u80 80),(R u29 Z1501 29)⟩⟩,⟨⟨Z247,(R u45 Z2084 45),(R (R Z4238 u56 56) u120 120),Z247⟩,⟨Z567,(R u45 (R u39 Z2384 39) 45),(R (R (R Z5052 u56 56) u76 76) u120 120),Z567⟩,⟨Z1142,Z2787,(R (R Z5583 u56 56) u120 120),Z1142⟩,⟨(R u29 Z1557 29),Z3464,Z6840,(R u29 Z1557 29)⟩⟩,⟨⟨Z329,Z2209,(R (R Z4576 u56 56) u120 120),Z329⟩,⟨(R Z695 u16 16),(R (R Z2483 u80 80) u108 108),(R (R Z5153 u56 56) u120 120),(R Z695 u16 16)⟩,⟨Z1201,(R u124 Z2986 124),(R (R (R Z5694 u56 56) u91 91) u120 120),Z1201⟩,⟨(R u102 Z1750 102),Z3575,(R (R (R Z7075 u16 16) u80 80) u108 108),(R u102 Z1750 102)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1835,Z3724,(R (R (R Z7454 u16 16) u80 80) u108 108)⟩,⟨(R u65 Z440 65),(R u45 Z2300 45),(R (R (R Z4834 u56 56) u90 90) u120 120),(R u65 Z440 65)⟩,⟨Z883,(R u113 Z2558 113),(R (R Z5303 u56 56) u120 120),Z883⟩,⟨(R Z1383 u28 28),(R Z3259 u128 128),(R (R Z5785 u56 56) u120 120),(R Z1383 u28 28)⟩⟩,⟨⟨(R u65 Z125 65),(R u39 Z1983 39),(R (R Z4034 u56 56) u120 120),(R u65 Z125 65)⟩,⟨Z518,(R u45 Z2339 45),(R (R (R Z4980 u76 76) u90 90) u96 96),Z518⟩,⟨(R u93 Z1083 93),(R u113 Z2708 113),(R (R (R Z5517 u56 56) u90 90) u120 120),(R u93 Z1083 93)⟩,⟨(R u29 Z1505 29),Z3397,(R Z6741 u108 108),(R u29 Z1505 29)⟩⟩,⟨⟨(R u102 Z286 102),(R u109 Z2116 109),(R (R Z4354 u56 56) u120 120),(R u102 Z286 102)⟩,⟨(R (R Z586 u16 16) u28 28),(R u45 Z2395 45),(R (R Z5069 u56 56) u120 120),(R (R Z586 u16 16) u28 28)⟩,⟨Z1149,(R (R Z2834 u103 103) u120 120),(R (R (R (R Z5604 u56 56) u90 90) u96 96) u120 120),Z1149⟩,⟨(R u29 Z1568 29),Z3505,(R Z6856 u108 108),(R u29 Z1568 29)⟩⟩,⟨⟨Z343,Z2215,(R (R Z4678 u56 56) u120 120),Z343⟩,⟨(R Z721 u80 80),(R (R (R Z2487 u80 80) u108 108) u128 128),(R (R Z5188 u56 56) u120 120),(R Z721 u80 80)⟩,⟨Z1215,(R u124 Z3031 124),(R (R (R Z5703 u56 56) u91 91) u120 120),Z1215⟩,⟨(R Z1812 u103 103),Z3591,(R (R (R Z7195 u16 16) u80 80) u108 108),(R Z1812 u103 103)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1848,Z3760,Z7742⟩,⟨Z459,(R u109 Z2314 109),(R (R Z4885 u56 56) u120 120),Z459⟩,⟨(R Z959 u20 20),(R u49 Z2590 49),Z5426,(R Z959 u20 20)⟩,⟨(R u29 Z1474 29),(R u64 Z3267 64),(R (R Z5849 u56 56) u120 120),(R u29 Z1474 29)⟩⟩,⟨⟨(R u65 Z130 65),Z2030,(R Z4098 u76 76),(R u65 Z130 65)⟩,⟨Z551,(R u109 Z2359 109),(R (R Z5007 u76 76) u96 96),Z551⟩,⟨Z1107,(R u102 Z2768 102),(R Z5535 u96 96),Z1107⟩,⟨(R u29 Z1510 29),Z3451,(R Z6772 u108 108),(R u29 Z1510 29)⟩⟩,⟨⟨Z294,(R Z2183 u108 108),(R (R (R Z4456 u56 56) u90 90) u120 120),Z294⟩,⟨(R (R Z591 u16 16) u28 28),(R u109 Z2411 109),(R (R Z5111 u56 56) u120 120),(R (R Z591 u16 16) u28 28)⟩,⟨Z1160,(R u113 Z2928 113),(R (R (R Z5643 u56 56) u90 90) u120 120),Z1160⟩,⟨(R u93 Z1595 93),Z3538,(R Z6867 u108 108),(R u93 Z1595 93)⟩⟩,⟨⟨(R Z350 u103 103),(R Z2238 u108 108),(R (R Z4696 u56 56) u120 120),(R Z350 u103 103)⟩,⟨(R Z746 u16 16),(R u113 Z2512 113),(R (R Z5231 u56 56) u120 120),(R Z746 u16 16)⟩,⟨(R (R Z1251 u96 96) u120 120),(R (R u124 (R Z3099 u108 108) 124) u128 128),(R (R (R Z5734 u56 56) u96 96) u120 120),(R (R Z1251 u96 96) u120 120)⟩,⟨Z1820,Z3617,(R (R (R Z7300 u16 16) u80 80) u108 108),Z1820⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u109 (R u102 Z1906 102) 109),Z3793,(R u65 Z65 65)⟩,⟨Z478,(R u109 Z2321 109),(R (R Z4900 u56 56) u120 120),Z478⟩,⟨(R u92 (R u84 Z1026 84) 92),(R u113 Z2612 113),(R Z5459 u96 96),(R u92 (R u84 Z1026 84) 92)⟩,⟨(R u93 Z1485 93),Z3325,(R (R Z5864 u56 56) u120 120),(R u93 Z1485 93)⟩⟩,⟨⟨(R u84 Z186 84),(R u102 Z2067 102),Z4166,(R u84 Z186 84)⟩,⟨(R (R Z561 u76 76) u91 91),(R u109 (R u102 Z2363 102) 109),(R (R (R Z5043 u56 56) u76 76) u120 120),(R (R Z561 u76 76) u91 91)⟩,⟨Z1119,Z2778,(R (R Z5573 u56 56) u120 120),Z1119⟩,⟨Z1553,Z3458,(R (R Z6787 u16 16) u80 80),Z1553⟩⟩,⟨⟨(R u39 Z309 39),Z2187,(R Z4536 u96 96),(R u39 Z309 39)⟩,⟨(R u109 (R u93 Z660 93) 109),(R u109 Z2424 109),(R Z5141 u96 96),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1193,(R u124 Z2973 124),(R (R Z5658 u91 91) u96 96),Z1193⟩,⟨(R u113 (R u65 Z1701 65) 113),Z3566,(R Z6975 u108 108),(R u113 (R u65 Z1701 65) 113)⟩⟩,⟨⟨Z354,Z2246,(R (R Z4716 u56 56) u120 120),Z354⟩,⟨(R Z773 u80 80),(R u113 Z2518 113),(R Z5253 u91 91),(R Z773 u80 80)⟩,⟨Z1315,(R u109 (R u93 Z3147 93) 109),(R (R (R Z5743 u56 56) u96 96) u120 120),Z1315⟩,⟨Z1827,Z3680,(R (R Z7425 u16 16) u80 80),Z1827⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1832,Z3716,(R (R Z7444 u16 16) u80 80)⟩,⟨(R Z378 u16 16),Z2260,(R (R Z4780 u56 56) u120 120),(R Z378 u16 16)⟩,⟨(R u113 (R u65 Z872 65) 113),(R u113 Z2553 113),(R (R Z5294 u56 56) u120 120),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1330 u28 28),(R Z3208 u128 128),(R (R Z5770 u56 56) u120 120),(R Z1330 u28 28)⟩⟩,⟨⟨(R u1 Z104 1),(R u102 Z1972 102),Z3881,(R u1 Z104 1)⟩,⟨(R (R Z509 u76 76) u90 90),(R u45 Z2333 45),(R (R (R Z4933 u56 56) u76 76) u120 120),(R (R Z509 u76 76) u90 90)⟩,⟨(R u29 Z1044 29),(R (R Z2652 u20 20) u60 60),(R (R Z5499 u56 56) u120 120),(R u29 Z1044 29)⟩,⟨(R u29 Z1502 29),Z3341,(R (R Z6235 u16 16) u80 80),(R u29 Z1502 29)⟩⟩,⟨⟨Z261,(R u45 Z2096 45),(R (R Z4240 u56 56) u120 120),Z261⟩,⟨Z569,(R u45 Z2385 45),(R (R (R Z5053 u56 56) u76 76) u120 120),Z569⟩,⟨Z1143,(R u39 Z2807 39),(R (R (R (R Z5594 u56 56) u90 90) u91 91) u120 120),Z1143⟩,⟨(R u29 Z1564 29),Z3465,(R Z6841 u108 108),(R u29 Z1564 29)⟩⟩,⟨⟨Z331,Z2211,(R (R Z4658 u56 56) u120 120),Z331⟩,⟨(R Z718 u80 80),(R (R (R Z2484 u80 80) u108 108) u128 128),(R (R Z5174 u56 56) u120 120),(R Z718 u80 80)⟩,⟨Z1203,Z2999,(R (R (R Z5698 u56 56) u91 91) u120 120),Z1203⟩,⟨(R u102 Z1755 102),Z3577,(R (R Z7078 u16 16) u80 80),(R u102 Z1755 102)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1836,Z3756,(R (R Z7455 u16 16) u80 80)⟩,⟨(R u65 Z441 65),(R u45 Z2304 45),(R (R (R Z4845 u56 56) u91 91) u120 120),(R u65 Z441 65)⟩,⟨(R u84 Z922 84),Z2574,Z5305,(R u84 Z922 84)⟩,⟨(R Z1384 u28 28),(R Z3260 u128 128),(R (R Z5839 u56 56) u120 120),(R Z1384 u28 28)⟩⟩,⟨⟨(R u65 Z126 65),(R u39 Z1999 39),(R Z4050 u76 76),(R u65 Z126 65)⟩,⟨Z519,(R u109 Z2356 109),(R (R (R (R Z4987 u56 56) u76 76) u90 90) u120 120),Z519⟩,⟨Z1096,(R u113 Z2719 113),(R (R Z5521 u91 91) u96 96),Z1096⟩,⟨(R u29 Z1506 29),Z3433,Z6756,(R u29 Z1506 29)⟩⟩,⟨⟨Z287,Z2133,(R (R Z4406 u56 56) u120 120),Z287⟩,⟨(R Z587 u16 16),(R u45 (R u39 Z2397 39) 45),Z5097,(R Z587 u16 16)⟩,⟨Z1151,(R (R Z2836 u103 103) u120 120),(R (R (R Z5613 u56 56) u90 90) u120 120),Z1151⟩,⟨(R u29 Z1569 29),Z3528,Z6857,(R u29 Z1569 29)⟩⟩,⟨⟨Z347,Z2235,(R (R Z4680 u56 56) u120 120),Z347⟩,⟨Z722,(R u113 Z2506 113),(R (R Z5189 u56 56) u120 120),Z722⟩,⟨(R u84 Z1228 84),(R u124 (R u92 Z3082 92) 124),(R (R (R Z5704 u56 56) u91 91) u120 120),(R u84 Z1228 84)⟩,⟨(R Z1813 u103 103),Z3614,(R Z7265 u108 108),(R Z1813 u103 103)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1866 u108 108),Z3762,(R Z7748 u108 108)⟩,⟨Z471,(R u109 Z2315 109),(R (R Z4890 u56 56) u120 120),Z471⟩,⟨(R Z960 u20 20),(R u49 Z2591 49),(R (R Z5427 u56 56) u120 120),(R Z960 u20 20)⟩,⟨(R u29 Z1477 29),(R u64 Z3268 64),(R (R Z5853 u56 56) u120 120),(R u29 Z1477 29)⟩⟩,⟨⟨Z141,(R u39 Z2035 39),(R (R (R Z4108 u56 56) u76 76) u120 120),Z141⟩,⟨Z556,(R u109 (R u102 Z2360 102) 109),(R (R (R (R Z5008 u56 56) u76 76) u96 96) u120 120),Z556⟩,⟨Z1114,Z2769,(R Z5537 u96 96),Z1114⟩,⟨(R u93 Z1534 93),Z3452,(R (R Z6783 u16 16) u80 80),(R u93 Z1534 93)⟩⟩,⟨⟨Z300,(R Z2184 u108 108),(R Z4496 u91 91),Z300⟩,⟨(R u45 (R u29 Z628 29) 45),(R u109 Z2412 109),(R (R (R Z5123 u56 56) u90 90) u120 120),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1167,Z2942,(R Z5646 u90 90),Z1167⟩,⟨(R (R Z1627 u16 16) u28 28),Z3540,Z6884,(R (R Z1627 u16 16) u28 28)⟩⟩,⟨⟨(R Z351 u103 103),Z2241,Z4702,(R Z351 u103 103)⟩,⟨(R Z747 u16 16),(R u113 Z2514 113),(R Z5242 u90 90),(R Z747 u16 16)⟩,⟨Z1254,(R u45 (R u29 Z3115 29) 45),(R Z5736 u96 96),Z1254⟩,⟨Z1821,Z3618,Z7315,Z1821⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u102 Z1960 102),Z3830,(R u65 Z66 65)⟩,⟨Z492,(R u109 Z2322 109),(R (R Z4910 u76 76) u96 96),Z492⟩,⟨(R u92 (R u84 Z1030 84) 92),(R u113 Z2614 113),(R (R (R Z5460 u56 56) u96 96) u120 120),(R u92 (R u84 Z1030 84) 92)⟩,⟨(R u93 Z1486 93),Z3333,(R (R Z5865 u56 56) u120 120),(R u93 Z1486 93)⟩⟩,⟨⟨(R Z189 u76 76),(R u102 Z2069 102),(R (R Z4174 u56 56) u120 120),(R Z189 u76 76)⟩,⟨(R (R Z562 u76 76) u91 91),(R u109 (R u102 Z2364 102) 109),(R (R (R Z5047 u56 56) u76 76) u120 120),(R (R Z562 u76 76) u91 91)⟩,⟨Z1124,(R u102 Z2779 102),(R (R Z5577 u56 56) u120 120),Z1124⟩,⟨(R u29 Z1554 29),Z3460,(R Z6799 u108 108),(R u29 Z1554 29)⟩⟩,⟨⟨(R u39 Z310 39),(R Z2188 u108 108),(R (R (R Z4538 u56 56) u96 96) u120 120),(R u39 Z310 39)⟩,⟨(R u109 (R u93 Z664 93) 109),Z2435,(R Z5143 u96 96),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1195,(R u124 Z2975 124),(R (R (R (R Z5659 u56 56) u91 91) u96 96) u120 120),Z1195⟩,⟨(R u113 (R u65 Z1704 65) 113),Z3570,(R (R Z7053 u16 16) u80 80),(R u113 (R u65 Z1704 65) 113)⟩⟩,⟨⟨Z356,Z2249,(R (R Z4718 u56 56) u120 120),Z356⟩,⟨(R Z774 u80 80),(R u113 Z2519 113),(R (R (R Z5254 u56 56) u91 91) u120 120),(R Z774 u80 80)⟩,⟨Z1316,(R u109 (R u93 Z3150 93) 109),(R Z5745 u96 96),Z1316⟩,⟨Z1828,Z3684,(R (R (R Z7427 u16 16) u80 80) u108 108),Z1828⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1833,Z3719,(R (R (R Z7446 u16 16) u80 80) u108 108)⟩,⟨Z402,(R u45 Z2298 45),(R (R Z4809 u56 56) u120 120),Z402⟩,⟨(R u113 (R u65 Z875 65) 113),(R u113 Z2554 113),Z5298,(R u113 (R u65 Z875 65) 113)⟩,⟨Z1380,Z3211,(R (R Z5775 u56 56) u120 120),Z1380⟩⟩,⟨⟨(R u65 Z116 65),(R u102 Z1973 102),(R Z3974 u76 76),(R u65 Z116 65)⟩,⟨(R (R Z511 u76 76) u90 90),(R u45 Z2335 45),(R (R (R Z4962 u56 56) u76 76) u120 120),(R (R Z511 u76 76) u90 90)⟩,⟨(R u93 Z1070 93),(R u124 (R u84 Z2669 84) 124),(R (R Z5504 u56 56) u120 120),(R u93 Z1070 93)⟩,⟨(R u29 Z1503 29),Z3393,(R (R Z6303 u16 16) u80 80),(R u29 Z1503 29)⟩⟩,⟨⟨Z275,(R u109 Z2110 109),Z4314,Z275⟩,⟨Z574,(R u45 Z2386 45),(R Z5062 u96 96),Z574⟩,⟨Z1145,Z2828,(R (R Z5601 u90 90) u96 96),Z1145⟩,⟨(R u29 Z1565 29),Z3467,Z6842,(R u29 Z1565 29)⟩⟩,⟨⟨Z332,Z2212,(R (R Z4660 u56 56) u120 120),Z332⟩,⟨(R Z719 u80 80),(R (R Z2485 u80 80) u128 128),(R (R Z5179 u56 56) u120 120),(R Z719 u80 80)⟩,⟨Z1204,(R u124 Z3026 124),(R Z5700 u91 91),Z1204⟩,⟨Z1762,Z3578,(R Z7111 u108 108),Z1762⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1837,Z3758,(R (R (R Z7468 u16 16) u80 80) u108 108)⟩,⟨(R u65 Z446 65),(R u45 Z2306 45),(R (R (R Z4855 u56 56) u96 96) u120 120),(R u65 Z446 65)⟩,⟨(R Z934 u90 90),(R u49 Z2577 49),(R (R Z5308 u56 56) u120 120),(R Z934 u90 90)⟩,⟨(R Z1385 u28 28),(R Z3261 u128 128),(R (R Z5843 u56 56) u120 120),(R Z1385 u28 28)⟩⟩,⟨⟨(R u65 Z127 65),(R u39 Z2001 39),(R Z4062 u76 76),(R u65 Z127 65)⟩,⟨Z522,(R u109 (R u102 Z2357 102) 109),(R (R (R (R Z4998 u56 56) u76 76) u91 91) u120 120),Z522⟩,⟨Z1099,Z2731,(R Z5527 u91 91),Z1099⟩,⟨(R u29 Z1507 29),Z3434,(R Z6757 u108 108),(R u29 Z1507 29)⟩⟩,⟨⟨(R u102 Z288 102),Z2159,(R Z4452 u90 90),(R u102 Z288 102)⟩,⟨(R (R Z588 u16 16) u28 28),(R u45 Z2398 45),(R (R Z5098 u56 56) u120 120),(R (R Z588 u16 16) u28 28)⟩,⟨Z1154,(R u113 Z2921 113),(R (R (R Z5634 u56 56) u90 90) u120 120),Z1154⟩,⟨(R u93 Z1593 93),Z3531,(R Z6863 u108 108),(R u93 Z1593 93)⟩⟩,⟨⟨(R Z348 u103 103),(R Z2236 u108 108),Z4690,(R Z348 u103 103)⟩,⟨Z724,(R u113 Z2510 113),(R (R Z5218 u56 56) u120 120),Z724⟩,⟨(R u84 Z1233 84),(R u124 (R u92 Z3087 92) 124),(R (R (R Z5713 u56 56) u96 96) u120 120),(R u84 Z1233 84)⟩,⟨(R Z1814 u103 103),Z3615,(R (R Z7293 u16 16) u80 80),(R Z1814 u103 103)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1870 u108 108),Z3763,(R Z7797 u108 108)⟩,⟨Z472,(R u109 Z2318 109),(R (R Z4894 u56 56) u120 120),Z472⟩,⟨(R u84 Z968 84),(R u113 Z2602 113),(R (R (R Z5439 u56 56) u90 90) u120 120),(R u84 Z968 84)⟩,⟨(R u29 Z1483 29),(R u64 Z3274 64),(R (R Z5858 u56 56) u120 120),(R u29 Z1483 29)⟩⟩,⟨⟨Z152,(R u39 Z2037 39),Z4134,Z152⟩,⟨(R (R Z559 u76 76) u91 91),(R u109 Z2361 109),(R (R (R Z5038 u56 56) u76 76) u120 120),(R (R Z559 u76 76) u91 91)⟩,⟨Z1116,(R u102 Z2770 102),(R (R (R Z5538 u56 56) u96 96) u120 120),Z1116⟩,⟨(R u93 Z1535 93),Z3454,(R (R Z6784 u16 16) u80 80),(R u93 Z1535 93)⟩⟩,⟨⟨(R u39 Z304 39),(R Z2185 u108 108),(R (R (R Z4498 u56 56) u91 91) u120 120),(R u39 Z304 39)⟩,⟨(R u45 (R u29 Z634 29) 45),(R u109 Z2420 109),(R (R Z5127 u91 91) u96 96),(R u45 (R u29 Z634 29) 45)⟩,⟨Z1172,Z2946,(R (R (R Z5648 u56 56) u90 90) u120 120),Z1172⟩,⟨(R u49 (R u1 Z1675 1) 49),Z3542,(R Z6894 u108 108),(R u49 (R u1 Z1675 1) 49)⟩⟩,⟨⟨(R Z352 u103 103),Z2243,Z4704,(R Z352 u103 103)⟩,⟨(R Z748 u16 16),(R u113 Z2515 113),(R (R (R Z5243 u56 56) u90 90) u120 120),(R Z748 u16 16)⟩,⟨(R u29 Z1255 29),(R u45 (R u29 Z3121 29) 45),(R (R (R Z5739 u56 56) u96 96) u120 120),(R u29 Z1255 29)⟩,⟨Z1822,Z3619,(R Z7370 u108 108),Z1822⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u102 Z1962 102),Z3861,(R u65 Z70 65)⟩,⟨Z503,(R u109 Z2328 109),(R (R (R Z4917 u56 56) u76 76) u120 120),Z503⟩,⟨(R u92 (R u84 Z1035 84) 92),(R u113 Z2615 113),(R (R Z5469 u56 56) u120 120),(R u92 (R u84 Z1035 84) 92)⟩,⟨(R u93 Z1499 93),Z3335,(R (R Z5871 u56 56) u120 120),(R u93 Z1499 93)⟩⟩,⟨⟨(R u65 Z221 65),(R u102 Z2071 102),(R (R Z4176 u56 56) u120 120),(R u65 Z221 65)⟩,⟨(R (R Z563 u76 76) u91 91),(R u109 Z2365 109),(R Z5049 u76 76),(R (R Z563 u76 76) u91 91)⟩,⟨Z1135,(R u102 Z2780 102),Z5579,Z1135⟩,⟨(R u29 Z1555 29),Z3462,(R Z6811 u108 108),(R u29 Z1555 29)⟩⟩,⟨⟨(R u39 Z320 39),Z2189,(R (R (R Z4540 u56 56) u96 96) u120 120),(R u39 Z320 39)⟩,⟨(R Z692 u16 16),(R Z2457 u16 16),(R (R (R Z5144 u56 56) u96 96) u120 120),(R Z692 u16 16)⟩,⟨Z1196,(R u124 Z2983 124),(R (R Z5661 u91 91) u96 96),Z1196⟩,⟨(R u113 (R u65 Z1705 65) 113),Z3572,(R (R Z7069 u16 16) u80 80),(R u113 (R u65 Z1705 65) 113)⟩⟩,⟨⟨Z359,Z2251,(R (R Z4720 u56 56) u120 120),Z359⟩,⟨Z776,(R u113 Z2521 113),(R Z5263 u96 96),Z776⟩,⟨Z1327,(R u109 (R u93 Z3151 93) 109),(R Z5746 u96 96),Z1327⟩,⟨Z1829,Z3708,(R (R Z7428 u16 16) u80 80),Z1829⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11713 ok11713)
