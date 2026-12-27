import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1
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
private def s13679 : Store4 := (node (node (node (node (node (lf 17314234378) (lf 94905178124558540946620442) (lf 68726792233005) (lf 138550008840236)) (node (lf 117108525670547) (lf 13758931077) (lf 16577650871) (lf 1130517865612050452)) (node (lf 100617059360903) (lf 1098999269653364884) (lf 3375425) (lf 936849887965347896)) (node (lf 35737416622125) (lf 15101321431) (lf 95669054717996) (lf 7674593222366639472676))) (node (node (lf 11208351879) (lf 4362575925) (lf 8523735087) (lf 9372080992216517935150)) (node (lf 100615985488007) (lf 15570878660) (lf 2072827) (lf 792723704772952100)) (node (lf 860209) (lf 53332287348821) (lf 3490135) (lf 1044942876092203076)) (node (lf 1482805) (lf 1990885) (lf 112162400469046) (lf 828753596807315494))) (node (node (lf 112711552835723) (lf 16980091037) (lf 2007157) (lf 9372081013107238862932)) (node (lf 253979) (lf 114912724033677) (lf 17114603713) (lf 1130511269750145062)) (node (lf 130303739125925) (lf 1826971) (lf 3178869) (lf 1130538760359821392)) (node (lf 9002839869819446395028) (lf 15906676901) (lf 1835104) (lf 1062963868517204048))) (node (node (lf 86871016292486) (lf 12819226783) (lf 16443416757) (lf 747682759824424974)) (node (lf 15101075613) (lf 1712209) (lf 3490073) (lf 891809493645049904)) (node (lf 97318524510375) (lf 15101305045) (lf 3383707) (lf 1099009161364930670)) (node (lf 9076653869361651826838) (lf 16577781927) (lf 9298113863140357341214) (lf 9076653869361651826838)))) (node (node (node (lf 1138823) (lf 2056381) (lf 139104127590605) (lf 7527091332868290822190)) (node (lf 117110136348821) (lf 1026937276964839556) (lf 9372058511608756486326) (lf 1071941933398343700)) (node (lf 126455515504774) (lf 1761367) (lf 3178821) (lf 1044936279022436408)) (node (lf 11879694508) (lf 1843297) (lf 112161729380396) (lf 7674674287159932289060))) (node (node (lf 13356032135) (lf 4094074909) (lf 1144045712696983726) (lf 112163071557696)) (node (lf 819742003734659206) (lf 15772262603) (lf 2072701) (lf 1130512369127571492)) (node (lf 11611234443) (lf 761939) (lf 3440993) (lf 1130517868967493702)) (node (lf 101716973740181) (lf 133056612319460) (lf 112163071557696) (lf 7674674293757002055728))) (node (node (lf 112711552966797) (lf 8523358271) (lf 13724936101522781798484) (lf 747682759690207244)) (node (lf 1269899) (lf 8707854109071898132676) (lf 139654889996480) (lf 91269867700262)) (node (lf 130304812884133) (lf 2056395) (lf 3277175) (lf 138004547862616)) (node (lf 93696104730989123407855638) (lf 1892455) (lf 9297870667660967264284) (lf 93696104730989123407855638))) (node (node (lf 783713206178758790) (lf 1441187619047702584) (lf 9298262528114529304756) (lf 1044920335231418382)) (node (lf 15033958556) (lf 5839167571) (lf 3490077) (lf 1044931880975925296)) (node (lf 96218744414351) (lf 16980353229) (lf 3539327) (lf 882782498684698636)) (node (lf 466999) (lf 197919140266084) (lf 6715398563727063498796) (lf 466999)))) (node (node (node (lf 10000375941) (lf 2056383) (lf 1135037413930598604) (lf 105564793733166)) (node (lf 954862087049461892) (lf 14430036103) (lf 2023609) (lf 891797948437413910)) (node (lf 401447) (lf 118211661586583) (lf 3293509) (lf 1071957876786708536)) (node (lf 1466419) (lf 1585320401457348688) (lf 100067235512366) (lf 8560226089090658467876))) (node (node (lf 7453250302387237781643) (lf 8389107741) (lf 1990771) (lf 9298113881832055013440)) (node (lf 5972877333) (lf 59928820162629) (lf 9335178535360133824700) (lf 1071946881670430756)) (node (lf 1053937981860438154) (lf 1827037) (lf 3162467) (lf 1130534361642156102)) (node (lf 103916265447589) (lf 7315693637) (lf 139650862661696) (lf 8781587024572645507120))) (node (node (lf 918828892453707914) (lf 4228243487) (lf 16443662517) (lf 1130504670935449612)) (node (lf 8117414155484147122316) (lf 8707854107422429315212) (lf 3416479) (lf 1130533259983028262)) (node (lf 8707655931444491223180) (lf 6510321741) (lf 3375485) (lf 1062977065811017832)) (node (lf 135802102669479) (lf 16040927463) (lf 112160655638556) (lf 135802102669479))) (node (node (lf 7748434236364146507923) (lf 12953526449) (lf 17114783987) (lf 738675560972320788)) (node (lf 125906229502117) (lf 1744981) (lf 3473695) (lf 1071953478740197424)) (node (lf 7010555477762724118670) (lf 794719) (lf 138548935098396) (lf 9076861011850404134926)) (node (lf 106115288719541) (lf 7449976939) (lf 7527082324569524437036) (lf 106115288719541)))) (node (node (node (lf 13221666949) (lf 1400987) (lf 9298226494919463764140) (lf 9371864819434403758126)) (node (lf 5838921751) (lf 15638077639) (lf 1908921) (lf 1130533258909286422)) (node (lf 401445) (lf 1108007568553951382) (lf 3457359) (lf 891820488761327684)) (node (lf 16308936883) (lf 843877) (lf 105565196386356) (lf 6789194543922755797030))) (node (node (lf 1207006484530044938) (lf 12685058205) (lf 16577880275) (lf 139651667968076)) (node (lf 729109) (lf 100344827939109294114947084) (lf 9408965512754617893054) (lf 1130500274633703462)) (node (lf 59926672416781) (lf 1810587) (lf 3309929) (lf 138002668650576)) (node (lf 134702322458773) (lf 15638241477) (lf 1736788) (lf 9076861034940148318264))) (node (node (lf 3154370575) (lf 12953575599) (lf 16980549845) (lf 1044920335097200652)) (node (lf 12819095703) (lf 7449747471) (lf 3547567) (lf 1130537658029604902)) (node (lf 26941189316623) (lf 6241820701) (lf 3473789) (lf 1130534364192292972)) (node (lf 7010591510958326464662) (lf 16577847527) (lf 95668115193886) (lf 7010591510958326464662))) (node (node (lf 5704491029) (lf 178126521466949) (lf 17114783959) (lf 828747553519894548)) (node (lf 125355869642884) (lf 102762974726248130400632852) (lf 3391797) (lf 882806692436803640)) (node (lf 8781505959783715618958) (lf 6376054815) (lf 112160789856286) (lf 7674584207470803320854)) (node (lf 105565532897460) (lf 16040943787) (lf 7896125292435443646508) (lf 105565532897460))))) (node (node (node (node (lf 1106053) (lf 1548467) (lf 13429720636300764741676) (lf 7527082325669036064814)) (node (lf 117110136283283) (lf 15369543813) (lf 140204310421719) (lf 137998642118676)) (node (lf 127005875364007) (lf 1098995421161226388) (lf 3408193) (lf 1130517868027969592)) (node (lf 4362477615) (lf 17114587351) (lf 98967589650476) (lf 747687704002871332))) (node (node (lf 13355835527) (lf 4362575917) (lf 140203773485231) (lf 112162400469046)) (node (lf 118208171532423) (lf 15570960582) (lf 2089211) (lf 828752501791981604)) (node (lf 860217) (lf 6510288983) (lf 3318163) (lf 1130533261996294212)) (node (lf 93089501971846011145191444) (lf 1925351) (lf 1490998) (lf 8560118003799113007142))) (node (node (lf 95118293049477) (lf 4362592311) (lf 68727329415221) (lf 139654889193596)) (node (lf 1286299) (lf 130306155323533) (lf 2072801) (lf 891803996086911014)) (node (lf 103915728511141) (lf 1728715) (lf 3309941) (lf 127553751547992)) (node (lf 9002857885867424645268) (lf 16443547845) (lf 2064508) (lf 1108015258624950360))) (node (node (lf 95667109314694) (lf 17114325167) (lf 139104664461525) (lf 792718756098211854)) (node (lf 12886196380) (lf 6510223437) (lf 3375389) (lf 1130512369932877872)) (node (lf 105015240155303) (lf 14832804045) (lf 3408255) (lf 1130537662861443182)) (node (lf 1515577) (lf 15503777959) (lf 138549069316126) (lf 1515577)))) (node (node (node (lf 1204359) (lf 1564851) (lf 139104127590573) (lf 100067235512366)) (node (lf 117110136283269) (lf 1630279) (lf 2023669) (lf 738675561106538518)) (node (lf 126456052375686) (lf 65426915254295) (lf 3195205) (lf 1130531062167699512)) (node (lf 105564995961004) (lf 12986944728738600517712) (lf 1409068) (lf 828752497295687716))) (node (node (lf 1006739467) (lf 8389107765) (lf 131407344877742) (lf 9298077853035035983936)) (node (lf 963857191810515078) (lf 13758980235) (lf 14020088513050675216444) (lf 90170356072484)) (node (lf 15772000427) (lf 761931) (lf 3490145) (lf 1130531063107223622)) (node (lf 99517816152213) (lf 7315726437) (lf 116561118134336) (lf 828759094365454384))) (node (node (lf 774704907278172292) (lf 4228309039) (lf 13724904574675183108148) (lf 1130494775330652172)) (node (lf 10478164998020038606868) (lf 8117504253868195217548) (lf 3162371) (lf 1044926383417786406)) (node (lf 130303739076749) (lf 1663131) (lf 3449251) (lf 130852286480472)) (node (lf 101717107957927) (lf 7449944167) (lf 7527046286976412385308) (lf 101717107957927))) (node (node (lf 10134659219) (lf 1441187619047702576) (lf 2023543) (lf 1062934733740933134)) (node (lf 1351717) (lf 14430150867) (lf 3359007) (lf 1130531061630828592)) (node (lf 131403384971431) (lf 14832738461) (lf 94568469331996) (lf 936825694213242892)) (node (lf 4362543157) (lf 1908967) (lf 7527055302971760164908) (lf 4362543157)))) (node (node (node (lf 11074117765) (lf 1466539) (lf 1135037413930598572) (lf 7822338317239982850094)) (node (lf 1237015) (lf 127008023044231) (lf 16577798329) (lf 1130517865746268182)) (node (lf 466983) (lf 135804116066455) (lf 3211591) (lf 1130534360702631992)) (node (lf 3691421747) (lf 1585320401457315920) (lf 112161863598126) (lf 8781587017975575740452))) (node (node (lf 1155085) (lf 12953559221) (lf 7986913395) (lf 139650862661696)) (node (lf 466967) (lf 44535388872717) (lf 14093884496544902398014) (lf 1098968479434702884)) (node (lf 1417261) (lf 1810643) (lf 3260771) (lf 1130537660177088582)) (node (lf 101716973625493) (lf 7852564549) (lf 116561923440716) (lf 1044931877553242160))) (node (node (lf 7527046286980775231620) (lf 8523341871) (lf 139104664576213) (lf 891797947766325260)) (node (lf 10551960982613777399830) (lf 8707854109071898083468) (lf 3449251) (lf 1071947981182058534)) (node (lf 8707709976289488486540) (lf 8389402717) (lf 3391869) (lf 1130533264412213352)) (node (lf 100617327796375) (lf 16577798375) (lf 116558702215196) (lf 100617327796375))) (node (node (lf 1220629) (lf 1581241) (lf 16577880279) (lf 747682760227078164)) (node (lf 125906229436549) (lf 64327403610181) (lf 3490079) (lf 1130534360165761072)) (node (lf 8781505959783715651750) (lf 8523620447) (lf 139648446742556) (lf 7674521155976508391444)) (node (lf 12416639157) (lf 16040960235) (lf 98967589650476) (lf 12416639157)))) (node (node (node (lf 13221798021) (lf 2056363) (lf 1135037413527748780) (lf 116559910174766)) (node (lf 100615985488019) (lf 15638077637) (lf 135256306679992) (lf 1071941933532561430)) (node (lf 466981) (lf 1108003719927611542) (lf 3424597) (lf 1130512371275055172)) (node (lf 12282388627) (lf 1594336947366314084) (lf 112162266251316) (lf 7674638259462424887334))) (node (node (lf 1207006484530167821) (lf 16980091061) (lf 16577880243) (lf 9372081008709192351820)) (node (lf 729145) (lf 130306155323595) (lf 2089213) (lf 828753601303609382)) (node (lf 59926403915789) (lf 1827027) (lf 3244397) (lf 1130531063778312272)) (node (lf 6936804533563976614036) (lf 15638241445) (lf 138552693194836) (lf 936856480538820676))) (node (node (lf 96217938911371) (lf 12819292335) (lf 16980549813) (lf 1062934733606715404)) (node (lf 8191210140077751713934) (lf 7449665551) (lf 3195149) (lf 828759098861748272)) (node (lf 61026184060967) (lf 8389369933) (lf 3506557) (lf 1130537662727225452)) (node (lf 9076653869361651925158) (lf 16040911047) (lf 112160789856286) (lf 9076653869361651925158))) (node (node (lf 5704687637) (lf 178127595208773) (lf 17114783927) (lf 1130504671472320532)) (node (lf 125356406513796) (lf 134704470204565) (lf 3424565) (lf 1130511270958104632)) (node (lf 8781505959233624260750) (lf 1040479) (lf 116558836432926) (lf 7674674279463350894614)) (node (lf 516157) (lf 9224444023324234301610) (lf 112161729380396) (lf 516157))))) (node (node (node (node (lf 1138821) (lf 1548459) (lf 139104127639725) (lf 98967723868206)) (node (lf 99516339626117) (lf 125908377247941) (lf 140204310323415) (lf 1044920335634071572)) (node (lf 100067236438150) (lf 9003002017000365523092) (lf 3506497) (lf 101165472350264)) (node (lf 4362477613) (lf 14967038111) (lf 100067101294636) (lf 7674638258362913259556))) (node (node (lf 11208417415) (lf 4362575901) (lf 140203773452463) (lf 116560447045686)) (node (lf 118209782210711) (lf 15570960580) (lf 2056435) (lf 882795697320525860)) (node (lf 3154485291) (lf 6510288981) (lf 3375457) (lf 1071964473856475204)) (node (lf 93091568025198314593337364) (lf 1990887) (lf 138550679928886) (lf 1044926379995103270))) (node (node (lf 112710479093893) (lf 4362592303) (lf 68727329300533) (lf 698136016963354636)) (node (lf 1302683) (lf 130306960629957) (lf 2072769) (lf 1130512369261789222)) (node (lf 97318390243469) (lf 2056403) (lf 3162487) (lf 138004279394392)) (node (lf 1499191) (lf 16443547813) (lf 2080894) (lf 9076861061328427384936))) (node (node (lf 95668115988618) (lf 17114325151) (lf 139104664461493) (lf 828747553117241358)) (node (lf 15033680028) (lf 15101206733) (lf 3391773) (lf 1130517867491098672)) (node (lf 97318524477583) (lf 16980353237) (lf 3441023) (lf 1108016360619688046)) (node (lf 3825655861) (lf 9076870068535266164902) (lf 139648580960286) (lf 3825655861)))) (node (node (node (lf 1204363) (lf 1564843) (lf 130307497500845) (lf 9297978763947629002798)) (node (lf 810733704834072708) (lf 179227241136199) (lf 16577896681) (lf 792718756635082774)) (node (lf 1035927981531652230) (lf 65426780905495) (lf 3227973) (lf 1062950677531951160)) (node (lf 12886352046) (lf 12986944728738600517712) (lf 138550008840236) (lf 7674737337554715590692))) (node (node (lf 9597722763) (lf 4094009373) (lf 139654017663150) (lf 9371864829330008408128)) (node (lf 963870385950048390) (lf 15772246155) (lf 14020088513050138345532) (lf 1044925283906158628)) (node (lf 11745452171) (lf 778323) (lf 3514795) (lf 1062958374113345606)) (node (lf 134702322573477) (lf 7047258181) (lf 1572928) (lf 8560118009296671146032))) (node (node (lf 918820095354028164) (lf 4228309023) (lf 16980549875) (lf 792718755963994124)) (node (lf 10478164998020038606860) (lf 8707800064226900869260) (lf 3187075) (lf 1130531060959739942)) (node (lf 6936768500368374268044) (lf 9224371956932425629850) (lf 3187075) (lf 138004682096728)) (node (lf 105015777091751) (lf 7986815079) (lf 95667980976156) (lf 105015777091751))) (node (node (lf 12013707411) (lf 1441187619047669808) (lf 69826975031351) (lf 1071941932995690510)) (node (lf 3557138469) (lf 16309215443) (lf 3408159) (lf 1062946279485440048)) (node (lf 131403384971407) (lf 16980353181) (lf 105563585773596) (lf 1062926485121859596)) (node (lf 4362543157) (lf 1908965) (lf 9297942734051098345516) (lf 4362543157)))) (node (node (node (lf 13221601413) (lf 1466523) (lf 1067481769849749676) (lf 112161863598126)) (node (lf 3691241495) (lf 126458200121478) (lf 2007273) (lf 1044920335768289302)) (node (lf 7046897703) (lf 1108007568553951430) (lf 3457357) (lf 1098979474550980664)) (node (lf 12282405043) (lf 1585320401323098192) (lf 1425454) (lf 1044925280483475492))) (node (node (lf 24740957888523) (lf 12953559213) (lf 7852679219) (lf 116561923440716)) (node (lf 729111) (lf 59928820162573) (lf 14093884496544365527102) (lf 1107975678689460260)) (node (lf 59926403964941) (lf 1810635) (lf 3178857) (lf 1130538759688732742)) (node (lf 134702591025317) (lf 15906709733) (lf 1671244) (lf 9076861030542101807152))) (node (node (lf 918828892453707908) (lf 8523341855) (lf 139104664576181) (lf 1130512367516958732)) (node (lf 10551960982613777399822) (lf 7449747527) (lf 3482023) (lf 1130534359494672422)) (node (lf 8707709974640019669132) (lf 6510321693) (lf 3416479) (lf 1071984265065775208)) (node (lf 105015642742935) (lf 15638257863) (lf 9298113862040845713436) (lf 105015642742935))) (node (node (lf 1946329107) (lf 1581233) (lf 16577880247) (lf 1130494775867523092)) (node (lf 98967590576260) (lf 64327403610133) (lf 3391789) (lf 1098975076504469552)) (node (lf 8781442908838841073806) (lf 6510338079) (lf 94568603549726) (lf 7674674278363839266836)) (node (lf 12953526455) (lf 15906726091) (lf 100067101294636) (lf 12953526455)))) (node (node (node (lf 882795696851353733) (lf 2056347) (lf 1957999) (lf 138550143057966)) (node (lf 118208171532435) (lf 13960265924) (lf 1024123) (lf 1107970730551590934)) (node (lf 860197) (lf 1108007568553853078) (lf 3359063) (lf 1130517868833275972)) (node (lf 16308953267) (lf 1892581) (lf 1474612) (lf 8560081975002093977638))) (node (node (lf 95118293049483) (lf 12684992669) (lf 16309182643) (lf 138552693194836)) (node (lf 1261056277933637652) (lf 130305886871749) (lf 2089185) (lf 1130504672680280102)) (node (lf 90673421238059478307651620) (lf 1827019) (lf 3285391) (lf 1062963871671484496)) (node (lf 9002857885867424759972) (lf 16443613413) (lf 139652204838996) (lf 1062957271447437380))) (node (node (lf 96217938911367) (lf 12819292319) (lf 16443547861) (lf 698139315632504846)) (node (lf 12953313437) (lf 12322920488879407054918) (lf 3244301) (lf 1130504673351368752)) (node (lf 61026184060943) (lf 6241755165) (lf 3539325) (lf 1108015261108060268)) (node (lf 9076653869361651925142) (lf 16040911015) (lf 9298077834343338311710) (lf 9076653869361651925142))) (node (node (lf 46732801187861) (lf 178127595274309) (lf 16577781975) (lf 891797948303196180)) (node (lf 1368103) (lf 1098999269653364932) (lf 3424567) (lf 891813891691561016)) (node (lf 1450033) (lf 778271) (lf 1294366) (lf 9076861016248450646038)) (node (lf 516147) (lf 1941613) (lf 9298077842039919706156) (lf 516147))))) (node (node (node (node (lf 1204357) (lf 1548443) (lf 130307900154029) (lf 9297969756748374245422)) (node (lf 117108525670533) (lf 117111747289221) (lf 140204310192311) (lf 1062934734143586324)) (node (lf 126456052433063) (lf 1098999269653250196) (lf 3522881) (lf 138001058037816)) (node (lf 106114751783085) (lf 17114587295) (lf 105564659515436) (lf 8560081973902582349860))) (node (node (lf 13355901063) (lf 8389140541) (lf 139654017663206) (lf 138550679928886)) (node (lf 118209782145159) (lf 630859) (lf 2056427) (lf 891802896575283236)) (node (lf 11745468587) (lf 778333) (lf 3408225) (lf 1130534361507938372)) (node (lf 101716973740197) (lf 1990891) (lf 139650191573046) (lf 9076861025044543668262))) (node (node (lf 112711552835717) (lf 4362592287) (lf 68727329169461) (lf 738675560435449868)) (node (lf 1269907) (lf 130305886822541) (lf 1843393) (lf 1130517866820010022)) (node (lf 130304007577765) (lf 1728667) (lf 3252619) (lf 129752774836312)) (node (lf 65424767508503) (lf 15369543845) (lf 139654889193596) (lf 9076870070726705397868))) (node (node (lf 95668115988614) (lf 1581121) (lf 139104664330421) (lf 882790748645785614)) (node (lf 15033958558) (lf 15034097868) (lf 3440925) (lf 96767425839152)) (node (lf 131403519221927) (lf 14832803997) (lf 3506559) (lf 1130538762373087342)) (node (lf 4362543159) (lf 1908841) (lf 6641611587432091074604) (lf 4362543159)))) (node (node (node (lf 80273610948740) (lf 1564827) (lf 139104127393965) (lf 7527136368864564609070)) (node (lf 954848892909928580) (lf 15503909063) (lf 2023657) (lf 828747553654112278)) (node (lf 319525) (lf 103367511432038939215151126) (lf 3260741) (lf 1130533261190987832)) (node (lf 12886352044) (lf 1585320401457348696) (lf 139649520484396) (lf 936838888352776228))) (node (node (lf 11476787339) (lf 8389107757) (lf 139654017630382) (lf 116561118134336)) (node (lf 188437) (lf 1679437) (lf 16980549869) (lf 1062939682415673380)) (node (lf 15772016811) (lf 778315) (lf 3539297) (lf 1130533262130511942)) (node (lf 134702322573461) (lf 7852630117) (lf 138551351017536) (lf 8707800048277673082928))) (node (node (lf 918828891447050372) (lf 8523341879) (lf 16443662549) (lf 828747552983023628)) (node (lf 10537312397) (lf 8707854109071898132620) (lf 3318163) (lf 1062940781927301158)) (node (lf 8707709976289488486564) (lf 6510321749) (lf 3219847) (lf 135250333057112)) (node (lf 101717107859607) (lf 7986864231) (lf 9371729701549977747484) (lf 101717107859607))) (node (node (lf 12013723795) (lf 1441187618913452080) (lf 13798700558169410289718) (lf 1130534357884059662)) (node (lf 99517413499013) (lf 14430134419) (lf 3440927) (lf 1130533260654116912)) (node (lf 131403384938639) (lf 6510338135) (lf 1277980) (lf 7674584203072756809742)) (node (lf 532537) (lf 1925227) (lf 9371729710346070769708) (lf 532537)))) (node (node (node (lf 11074183301) (lf 2056371) (lf 1135037413930401964) (lf 9298077843139431333934)) (node (lf 5838725143) (lf 15637995717) (lf 16443580601) (lf 1062934734277804054)) (node (lf 860199) (lf 999917328870719638) (lf 3359055) (lf 1107986673805738040)) (node (lf 12148170899) (lf 1843409) (lf 138550143057966) (lf 9076861023945032040484))) (node (node (lf 42334217805837) (lf 12685058221) (lf 16443662515) (lf 9298113888429124780108)) (node (lf 466965) (lf 59928551661581) (lf 17114783983) (lf 792724804284579878)) (node (lf 26941055082509) (lf 2056413) (lf 3211625) (lf 114359611883600)) (node (lf 103915996881045) (lf 16443580645) (lf 138552156323916) (lf 1044936275599753272))) (node (node (lf 1171471) (lf 12953575607) (lf 16980549861) (lf 85221547114508)) (node (lf 10671546511) (lf 5436399631) (lf 3514795) (lf 1098969578946330662)) (node (lf 8707709976289488437388) (lf 8389369941) (lf 3441021) (lf 1071986464089030764)) (node (lf 135801968320663) (lf 15638257831) (lf 139648446742556) (lf 135801968320663))) (node (node (lf 3557007381) (lf 1613893) (lf 17114783975) (lf 792718756500865044)) (node (lf 125356406571173) (lf 64327135043605) (lf 3359023) (lf 1107982275759226928)) (node (lf 8781505959783715651726) (lf 8523604055) (lf 98966650126366) (lf 9076861015148939018260)) (node (lf 12953526453) (lf 16040943819) (lf 7822338316140471222316) (lf 12953526453)))) (node (node (node (lf 10134610055) (lf 9224227824150015983770) (lf 8523735143) (lf 139649654702126)) (node (lf 118209782145171) (lf 127557309087940) (lf 1040507) (lf 747687708499165220)) (node (lf 466993) (lf 9076798001593970114710) (lf 3424599) (lf 107762542116932)) (node (lf 1089971177462849682) (lf 1925349) (lf 139650057355316) (lf 7674674288259443916838))) (node (node (lf 112710479093899) (lf 16980091053) (lf 9224480056519836713138) (lf 139652204838996)) (node (lf 237595) (lf 130306155323589) (lf 2089153) (lf 882796796832153638)) (node (lf 97318390292645) (lf 2056415) (lf 3482023) (lf 1130537660848177232)) (node (lf 9002857885867424759956) (lf 15906676933) (lf 1753174) (lf 9076861042636729712710))) (node (node (lf 783713206178758790) (lf 17114325175) (lf 16443547829) (lf 738675560569667598)) (node (lf 15100797085) (lf 12322920488879407054862) (lf 3424537) (lf 882802294390292528)) (node (lf 91277957943850287122169894) (lf 8389369885) (lf 3359103) (lf 1130538762238869612)) (node (lf 9076626847213796245654) (lf 16577781959) (lf 116558836432926) (lf 9076626847213796245654))) (node (node (lf 99516339626131) (lf 14295867589) (lf 16577781943) (lf 1130512368053829652)) (node (lf 3691372583) (lf 990909030104334484) (lf 3391803) (lf 1130512370469748792)) (node (lf 3288719405) (lf 8523603999) (lf 138549069316126) (lf 6494001601647080685604)) (node (lf 417835) (lf 68726792478765) (lf 9371864818334892130348) (lf 417835))))))
set_option maxRecDepth 524288 in
private def p13679 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x5c3bb41b9886e067a058c0b102421ed20a1c017078a06e407d413f878e006c144413187f204c2058c0b102ce0f7441980b102ce0f740848003020e1d7c3ae813f0f8a048c08e87b90f2e07340e58844827f02c43af875d09321ee408d879701f203ec0a1813f032a087c12f80668efb06d407d427184e203a23bbc3bb0ee306cc07d43fb85520fea07ac19503b902c63e380f501621f140b087a7021e1e5c00b879282c3210428887b901761f0a058c003022e048c090811d0f4e1ee43da8797002e1ddc3b887bf01621df40e7810502ca05823b8c1230f72045c3d38839015e1df207ac7c701ea1f143b88797021e046c42147718ebe1d741dd80fb0ee21df442587a7022621243dc484b804a1f52424c1b30f271ddc05c87c28ee302cc05787b903661dda07ac75f0eba045c0918121023a1e9c3dc87b50f2e03d401480210f7e058616d877081eb03d43c9839d01f603e40d3813f02c2087c0e6810481eb050c0d880f4908f0f8c084484581f603e40d8813f043d210e3d387b90a2221063be80b50f8520fe1e280fa9077065412d81dc90630cc418c4801873a03e23ffc2370fa51fde1dd80f88fab0f5c1dd810b021203ec3c280f88f9f0f1c07d42d3878e03e2058c0b10f850b36166833505a514560b785148f2309740ee450f88660c6c23784cb0a1d1e3e09783a885f70bec144478d8712039a2a3c3b1005604e401c854704f51e2615888188d53097c10f4555871203920c7c275031d153e1d583e88a9b0f6c14a454b8a6e0fa213ec3b304f915260cb80708a7f0bfc1a182ca8a7b0e1c06d4533855600c2296c6a70d520d32295c1670a2b0f740844163803e058a117c49d045d03561b187d4819702fc06540c181820352066c0bf0199034e06080d28967127c25944ab893a12aa256c49d095912d624f84b489ff14b429544e18a5a138227dc53f0a29136e2a584fa8403155410044cb8a7a1522231c54f09b500062a68000873714cc1cd420189fe0802000c4cb00010df61be84628a7300943ff4071818e01c221fc4a5087d034606180d087f7129c1fd40db818a036a258c4a1096110b6118842c83af00940eb4511804a14e21b4c0210f210436014810c847f0da411f431d863a14420abc459099105460a8820502ad1e1612d87ce8f0300140314779870620020ebc1d70fed1dbe3c781170f02048c3c4876f10721de23b7c78f0f1a045c3c081230f1220ec3c28779039e00943b781048ef320c43bc483d87c2041a3c9c10b0212072c0b0476f82ca059c3b782db0f2520ee090878e9073073c3f4482f87c220ba25bc3f3096e109a1fac3f506991fae01487ea900b0dcc402483787660bdc2254415876a1052183c3a70855077e24081de86070c0c1998306906b12041014833873e10aa416c343067a0c52201c3f108051e460b287fc8f1f1e3c3c8444985e60c6c22484cf899e14422a2c54d0a891e3e3c780bb105920c605a878e882b0fcc20a482f83a2042a416c4990f1120ae27284ec905304bc10f453987ae1ffa291c1670ff90c76291853907d10c6e1d982f304f9080e18d833b06390786175831881c709c407141df83be082c0f041c3800e000c05441c18386080c0e047e980521fa220dc01301e9105e20d839f082d202612d81d880d701ac055404f805a013a2b2c259101113f60318129005a05520e4c1c90aca152c27e4827805a0132412c0c901860132411c02d00c12086094800e903f065410f481d87ba0ea22a9c12702e1146e2a5851a88730ea42528439069913462a984d10a4e0e3a40dc33906960b2a40cc3ad04f5205e2158815824e087a02ac06b011d0146028800500a92036406838e90270d8c13f82ca90230304126809501a5118e060825100b20352229c46308a60ea2117c22f080212b2407c391101b09ac405c52b0a5a1412404c127030e05da403c4a106ca116425844d3861e134c27747ef804e1fba402c391096a200e274852489bf152c26f47ef86261fba400c26309711ffe0e7810a8ffb0f5c084419d833a087a3fdc46109351fe60ca81da8cdf006404844b9894612e2336c01b001d150e175834c899f133c2a145618cde19b41a6416381ae1fe2018c0c9006105860b18161043d13ae2b084ea89e310740bb44d589aa13c23fcc061001a02a23fbc3e102151fd603580a88ac3158429247f3810e020400747f186c60bfa3f7c3df05291fb629083908fd70f8c14a410d87c604322a3c50d09bb151c26e45178ac2145a29dc5470a75142e2a7850a8fd30f8c085451d8ac2147228cc4e50a4d135626a851889eb155427a45218f96149a28fc52d0a41134e269851e8fcf08d43e947e5818a032403047e387e6104a3f0c4fb0a96155a3efc12702e51f761d283a7084d1f6e1ce839f084d1f66137855a8faf00cc1fe87d28fab022c14383068fa7049c0a9423f894208fc20784b0885b127421647d1885e09a2272c55509c913e62aa84f885d30ba418747cf832a14c60938237043d141e05f835f019510be3e58502885b0d7c2554067885a0e8c217406580ca002403344d989b2141a266c4cd0a620e6a27bc56109ed1f3617583008f9715542a947c98a02157e2b084ea89e7159c29684f289d315842af44d7846e053a1cac26b0abe1584280426f89ae13a2136c26f03f609b21c9c2a905910c9e1ca83270725) (q (ReplayFast.packedGroup 6 0x324063866d0df2031413d827907320bc4146808f061219e405580af0d1d05be0158665060e0b5438841378e4a01d4388827d10961d82000c0a9026e0fbc17b82f3053e044408f80010d861a9c0adc6fd0a22072c34880af0cf90006054811f022204dc06380c905aa0b5c000866d0d3e1ac40ad816f0cbd0006054813702660bdc1f782f3053e00741a5833905961054392800100eb1ac438881cb0d11000606180010ba100d6288869a800300d403c807504f20004284429f818e032408c86ad0cda0a7a179c0a905ee0bcc06480c70892003c08c86ad002e1a1421880c9018e003c08c86ad002e1a1441c80b70e1110c6057869485e711241f78341068e0a5c1798839105e0c6427542f385e6195c32742f387de0bcc38080bb0e6d0bce1f7834b06720a5c1658669015210c415982f28c6b02ec38842f381520ce41a3849505fa047c31a82f30e2919a637c80bb0e3d198635180bb0d55125e1da8215068e0fcc1d48497092610fa224c4490152044408f88510d76072c33980b90d91112617b844887df0bdc05483ef0cc2031c064800f002e19c2330c2f707de1a1405c87428cb3047c3844449889202a21f7c0a90fca0fbc33083d707aa1962330c0a90fca08641f7820f02ee0a6408486598222193636986c305b61982324c5950b5a17de0c0858a8be3030c06280e48bd7046408f86a28b97081c10a8437109a005c0df44b7840e08541eb8437109a042c22d801708e307cc0df43ef803a0fcc1f78471076a104c1e884bb084d11c600e83ef05ee02a41f981110232047c36586ad0e120f741e085eb07510fbe17b80a907de1d0c088811f0d961c241ee8539016a1a52224c1110d9510c608f85f687df123c1a383d1040e08640a6801d07820fcc10a8495087e0ea21d9c3150156077217bc1210151073e16b81ce84ef0f6425b41cf8fca199a047c0c70186005c047413987e62072054c6e7015202ec36d40a982721ba406380c50c9202a40e781170d6d04ee091811d0db61dc43504139818e0324007801d02720ed410a834702760a6437087e504ee0fcc21383a908e2125421f42778cc60b6c378413b8432083c1e883d707aa1bc40b986e110aa0b6c331413982761b7c373801d076a206c09c827707e60ea420884310952113437a83b3089109de37386df076a08541a386f1092a123c37a843f0dee0ecc18d843307520f3c28483ef099904e609d83d5053900764268139003a1b7c09dc01904ed007609c864d0dda213400e813b0d42005c13bc67701721b9a00ec339069609dc16881390c9a1bb415b884d040e08640a9801d002e19dc17b80b70db50bde17b8677036a172c2f842f78cee09dc19c83470dea0c1417b401d84ee04e442686a1003a1964350811b0db51966062810f0d6e1fd4324c68d016a1b9a0acc7e50cd504e609c82070432054c0ac854782421d420acc1190d5e0eec088811f01ee1b3c38683d703e6042a01cc0b90e8d00ae0158038827304e40ac81210cb20f4432c82070432054c0888119023e1924323864f02160eec0f980f68273213409c854702421f9433445478242151c390801b0ce304643564139823204e22fbc4990e09172e06180770b9504e6338885102722134103821902a60d2c0638339068e03243368017077610dc16887550ffa212c18281110d7e19cc36b82b705ef0bdc2fb47fd82221aea3aac207042a078c3aa4671823e19c23aac495037d1ace24a86b28ce305641e882070432054c06380c9060e042c338866d086e07cc33286f90a8f0adc2a346718d46144434580b50d5517ae10a8347105e212c21f41598432083c0ac87e502ed070e0e781c28ac3031c06280b7015e1a8c34581cf015105660ac811902b508361ba820c82bb0064338415b90a2048408483d70d5905660ac811102421b4c3fe875482b30ce41a580c9018e19b416882070432054c0ac81110c9204241eb81210cb1056606480c50272056c15b85eb02ba01a40ac415d8bd60d04107810907c212e421085fe82b7044435f810907ae0484390415982b605740ac86d282b70d2c1a08339068e19840ad856090ab032406280688c8b0b5c3224853848e09a2428c11902221a7a32bc0bb0cad213e24a84b0909b031c064800e8c8b1f94322484b836a03da424c037019921161df83bd05f91f461a987d10959210e1c28481014a0c621fbc4a707ee0d323bbc3550eb9119604e80a3001d115622a8465075113ae152829d07aa0a52022c04501a10836060817989d60e3a0bac179041a05d2117c3510eee08ba2abc2ef00e10be617c8556908309541bf84b490670f0407c479780e61e5a3fac1cf004a1fd2404c43b07f113c602b84f08a370d6c11742f98a360be23f0c10110111f1e12484b289f708ac22384aa861f13ec18747c585160c523e1c195037d1efe19e82ce885f10bc25645598456156425547b989d212d23dac10f0f391e9e17583168f2f11040df42df854e0b7a3c9c021001d1dde2ad84ff0715135626a82de8ebf108425a475d80ee032a2acc7e10349147e23684b289f7147c2b342b98ab213ec15c4515812611ac0ee4437877603da1fcc06d033d09f617b827c860f008428a40b181621e9c3c9810f060e005c3cb43078f2602c43d3810f0226045c3cb87b90eee1f120e6c3a5060d058600980f8816302c40b087c48397) (ReplayFast.packedGroup 6 0x40e1d482bd0206076a162c15102aa049c0c642bd88ea11fc1d4429d832a1e42146c49f10090a2e11387d082cb11840b240b586de02d2116c3cb0a9d083e114875c831308b40c4415d86fe057209dc24f027502ae11880aa839f0d5c27d41cb877603ea036c1af00d901a61e18068838f006c16941c384aa157c274837f02ba034c2358093063106261ae884882f7021c0684165832a0224238415d84aa12ca0adc23106be13943e580cb0f2e10b20acc35700f208c4065413b86ee147a09bc373071d04661b78355071d041e26980d281ef0de404b80d281c70c8c19340cd871e200c25940b586420ba2016c17302ee00b43c940ab86be0332054c2650a79023e15e82c5069901b603681b880eb0eb418e831a80d3006417d405f87e6014e1ed842680770e24264402b8042208a014c411008e104a00ec7ed0959000600e80290056014c1e080350002000c01c80fb03660574012803b024210c4342403b8056057402980350002009401d405380a61ba408e86a080a70484338403b80561a34374811d0d420f0401a8001000604ec0578676807300e409181210db500e632c86e880571264015828b023e02cc346402b805600d40008025004e007c01c808f039e1934088866305b61b8201cc03902b61ada01cc11102261b6a01ac01300bd00ae01586a1093217aa015c11b0232126436d4029803a00e401481cb007600d420e8029028e00ac0018219041e1f94029403b8052124c0ac848d0056005c0714035805200d40e583d107e60ed410382150056051c00b80f70826125c22a81be806b00a41da86d302f61d940878113028e03f4388807501ee1c9442581a10ec204dc2198164805300a401d874b00d21ac408d80b5006a1c4201dc3d70a56059c012803b020d01a61da83d70056051c00180f70a46042c0f986350e9500a61da83d7018e0d041078215068e0314014802b028e004c07e800301ee042c0c481f31036172c14c848d076500a601481d709260a2c08d86608053071c034834b06820ce41a380a90cbe00a416d852c80531ad41e786ab07ae00a414b82950d4a0c2428786b281530d040e383d7068e031408d80ab00520a5c14a80a906120c640e187170e0a1be41e7850f092a1c52055c0c706820d1c0628315051a0094055428d8236126414541c787ae07140858025038e0a343a780b50d390a361eb81c50216009424981e905170a2c34741c7838a0f5c085800300560f5c0e2810b004a071c345811b09321a3a0e3c1c709320a2e05a8704839712640ac40fd803600aa071c207042a05640df8147086d00e600e80390396038c07e41cb8056005c0e5874301761c220e5c1230cf202e43824189828e12dc20b417b8da6043c3584165899e20da0acc1590236044c34f41598d76043c35140fd8e12047435140e38246046c356405f8782052c07c403981860314071402b828e20ca00ec747060e00ac00e82a100721abc087811b0d9e1444386402b805600e63a38039002e017a01cc1590ea21d1c01c81cb01f9056606380c902b21cb40078747004e0c1a0acc3e7003a023614582a0803b1d1c00e805f81721a1a00ec01d0d5e006c3a380c7018602ec04681b30e19007600e873d0536017a07ec0bb0e19014e0bd8188803b007435780530e1a043c08e86cf0ea20f5c29c830c8153031c0648029001d014e00e82f680571abc087811d02361b3c3a8802b0e19007605486cf003a196c1708053028a044437640a9803a196c17080fd004a1a5c02981450dda151c05481cb015e1a1a029c0130696030c19c80c900a60b4c16440fd803a196c064801305c20ce41a580c70cda0b24412401d80660a7433580fd003a1b3a07ec0fd02ca0a743358113051a1c340e5868702b2007c057869682b30a740ac41658d5e0b5c02fc11d0ea1007606480c5004200740b2805e80d3059403442d7853a19ac01982d70d9e0da4010800085af043c357429d80660a74178800100520b5a186c747060f02d434b42f782361aba015c51107ae0d041a3802900550bc614e82f105b21d5a179c83900520f8c01542f182ce05bc16bc2d70e590a7614e86ce853f1df407d81b306010a76089828d021e1c3435781cb007300e434340c186fe0302146c6cf022e1d42034c0c9018a0084034427986be08c425641cf8de20444369416f8052211a0aec15d0d6e0484365415d8222045c374415b823e1aea054c0b30e19023e1e8849680770fcc1ee820f042a0ed424b881d08ea0772015c82f06320a52000c3ef000202a417980c701920464015876e80030004179803b011e0acc3228652811f073c38c403b800202a41f782af05ee0bcc14f801d06960864063820706820ce41a380c90cda053420a803b023214b201dc2d502321ac2000c0a907de0bcc06380c900020464323802b8cda0a72000c0a90232000405483ef05ee0bcc14f834b0432031c103834106720d1c064802b029a14b442885eb0a2220bc345831f0d6a0c342fc8561001e057440d402b81520fbc17b82f3053e00ac088811f02b61b0a015c3ef0192031c336800101520bdc179829f02de144c2858463005600ec088811f05aa0a3413c82f100f2023c183428d8e4a0a34333430780ea19cc183865c82df0fbc00080a905ee0bcc14f811f02dd0a3618386be82df126408886bb051a143426e816e851b))) (q (ReplayFast.packedGroup 6 0x50c34a82ff0d8e045438146b782461c0a35ac11702421ae220cc3d10751051e25384a10782051c20c46b38776129c25084108d630f140a182ff836a0bfc23446af82421bba1cbc4a1094609cc1cb84c88d5b048c389408d85920232214c6cd02261c2a0b3c16708511aae00b87708597048c38742c98776129c25283eb075100d61a48337059600d416446a981f60f040a9444787aa0f1c167c6950d521b3207ec349066e03f422382ce87ab0eec1ea46a982221baa34ac4a7094a1a521eac4a7094a0f52341c0bb016e1a0a353c2b704f5104e25384a108251a9625384a300a5104e0a384128d47129c25283c707510b96172813e8d43170c20085b487f306ac1fc469f8366106a25bc4a3096d108e0da84228d2308dc29884630855111e0a281c686870dcc34887c6849b0d0c19a82fc812b02541268178860708dc109830287eb211420884a707e903de107882b01ed08ee22d823a85f3073c22382f885af118416b449784a6125a0b2c23902c908661148776840f086400083fd040e054a00ec35300391a3e1b9868f071d056627281588b4f20442d3469d8fb2146a34dc24701ed01ae012806a8d2f149c1c8404b8012000c025469587c60ea20d8c2c70361075e0eb83148d0f1a1c3d981230f5508ee11d84b08d23113c2b3468f8f7214922e5c36d0961069e2e581a70dd61a3608b86b88cef092414645158cee14520cbc213032a0d1a041c007032e020c27e4677823e0484385453d8a7a19da345c3250b5501c611c843106ee01c2344c351069e16ca343c11f02421eda342c1130f350ede1db83bb037918c61a9834f0c61151e11b8546819b0dcc066467d84720ddc21881be8bab0d4c1a885b686370d4c1aa834f0ba906c61df831a82f30dd40bc80d2834f06c40d3467989460654354411d8cf2047408b87828cf31e5408787a48cef19dc3cc81230f3919de08b81130f59147e1c480e8803f007c010851e8bbb0d4c1a885dc8c570d4c1a8862a8c6f08e4061845d86ee087a227c4ff072105fe1a98351069e18da038c0d1001e0ccc038415f889e1172092c17f024a057a332c0050cc919ce1e283a8887710ec0cf434b847a0d2a338c0a5106905ee1b3823d008605ea0f0c38503c119b613380e68cd711cc176831488730f7c21c41a583ca0692334c2a906c609fc1684063801a002c031466788f20782330c6610a0510f621e82ef033d0d660c38259046a0d621adc25506b511fe2af84e908fd158e223835700f61562283c507085a01cc2b1407d80fa1f640e741c981320722047c08f05f9134e12f84d287ab0f541d446658006018a25cc25d0971158e22087cc805f05b401741c9849e11b40e4813a89db04040b84359824e19842b184ed08fd032e1af820e80fb08a41ac807d0195198e12182688cc308c41af84e50f96198223fc25508fd198605587d70959197e20e83468cbb006c3e7445d88ba0ea2211c013107d06ee0098011037504f6111813c860f108c183465b80aa13f232cc1bf002e06f20b0c0cf02c10dfe1bf825501a5030612a80c08caf0a1c04587f0860b0d8c168834306090d6e13487c906b500fe096803f0a65194e175827f0fe105ce05087e081e7021407981c0805705dc015817289fb06ec31a80f888bf13f41ad44138782104a228c19508be1144081464f894e20a2326c2eb06c609fc17e45438142026c0074321894a0c821eec01100260702085c17702e20f74085413186c6150a017c02f026101161b582390089191e111826a89df13bc26f80bc8c8b12fc07344f184ba13c22fcc46106ce17e20b0c63502c206ea249c37f04aa157c27484928c6b06ec1e281be8bf302243e645eb837a0f041da45d1870a036a0eec47b03b912e61c280a501b509be137856685ff0d1419b82fe86f30f4425c410786f2041a2e5c5cb0f6a1e1a2e5c117023a1dfa2b0c359044a01e40654547842606b40a7442987ba10a229ec11f024204443d1452d8462141a295c2ed08e611441f7452389220c3228fc19503b11446019851088eb08c41af84748a2b1b7409186ea89730f4c25c45138356087a288c26f015513f62798840896f098c25b44fb84c214c2278c481014a07721adc37f102104361ad82b50959041641e810d020a009410144cf832a11543c284a5099d138612181e704d1137611384aa89a7121c25c44cf832a1e1412d84a7020512de212842306b9127e131842502e60f84186449786f61d7a249c15d0a2a034a246c33306860b4223fc84109e2030223ac4ad0fb202aa238c3310f7d118e253812b043d115611b80f108be06f21a5c0490695031e06381970a6111261af82310892032a20ac05d08290116042804488931f64216443180fe02140074427846e084c0d5814c840b084c10281bc882b016c00743fb85460afc15043ef833210fa1b4c3ed06d10ed60de81bf002e03e21d9c0bd09c214121ccc4790ef10dde0cb800e86d3117c24d435d8a6206641d442e986c609fc17482fc86970dac068434782e60ce40bb43418f1e087a19cc02102150c860cc821e863f13f401182a28637005414442c385860b9a16dc36305b5069e0d3821e861b0e1c13284b8860f10941d44303834e055217dc12b07f50bde26c826885e308f4024815285d30d0c16442db81d208dc044804901a10b5e04482d384fe0c0a0edc1ef04d9) (q (ReplayFast.packedGroup 6 0x8cc29887850322004401484d70a8e03c4009802d096e00840248041047e11740938259008e10540b8802501b60e142e285a3009a16fa023c57d0ade17141ac85c28043085c12c81270052135c0788011018e004c01684b7083a02343c2804700420b8c2ed863908be188a010c127042e1e1400882590a6200a426b80130a8e02341c4800100420b9c01e867d015e00940b1810c815f02bc3bd80b70ee502be05780b30ee9011e12c80dd004100a604683890022096410b8531024e08cc1908001018e052c0e083bd027200a40168047077a096425784110746065a014c14b03820ef425780c707e600a420884150092039209cc177027205c2046c4c70b8101360f481c88043209c026810a802308cc093814d0022085c3ff802101de0f0412c87d5043a0fcc1e8835c8043085c12c8233024e05343c28011021614c40d68021011a0ce2010c21704b208cc093814d0a6206b43ff821d04ee126a008c233024e053412c82170a6206b43ff83c105961594010821c8003049c10b823304b200042138207043d000610b8259024e08cc067800109ae06ac10f80c5037500060008259024e004410b80c7005a12fc3ed42cf85c61702000c259042e0ff40008531035e049c00880c7005a0b2e1f9835d07b20f4424d4217842e08cc00d81bd092a1452164c41502ed0136004800300990b06191838e857f0bbc04e8318801b0034005867c856f121424183a882330c8c08c426b844e10bc13542b586e60d3c26881ce856705f40ed42b18492056214fc12702e21f4c14f814c82930a5c24d40d389de034a0a0c1410292087a081c3a303e606541d2839d02050abe1f983db075106c61a7838e802b00540d88289078612c2108c35306e60842151c35705f107460f3835a8377131c07240c983da074200fc25b024e06543c280c70192081c0dd800f003e13b214fc3c1027109f613e829f0ed60ac43b4429f856a0adc3dd427d8f821db415987bc84f7125c279837c84e307bc134422d86aa04dc405822c82b308840ac425f88421a3a116c22500e9086e12b821a83e307c43fc421d84b2061c3ef421b83e203d2108c4d109590826127828c83bb078c07a41d9830e04320b3c35502cd074634d87c910a507161c48644836b0e2433641798646025c0bc41b3901609a20d3c2e30721059e1c681618a3208620acc1ed04d1051e2ac855d03fa0bda0a2c24101a104ce11981328287065412f81dc826706540f881be8247089c2704121832a07c412b81d8822f09240664115830e1f9a086c2590aa503f61c1834c81771a740c440b9846606540f8815a816305642934075849209a2029c23100a313943e5810d015500d62208073089100ce01984748037014400d80350e0602ec39c40358036014439c80350cba0f1c0e38337068a06d4355873f06021a0409f82f501fa0d2c37281e3041212840fb81f30c7a174c3178625030608c433186610c3501460288075006a197402981b5028602e433d4075806a197402981b50e0e050c3414053806a071c02983c70d560cdc1a2830105ca04fc1a582c1057e086c104827102a5014e01a829b00ea014a046c3e1093501d601a829b0d46048c03a849a80a300d414d812300a101d61f081170d79014e385805181761d1200dc2e1006a1a8c028801b088e0a8c1e883d700a601d408882d50dc501d616a86c480a71bcc08886d4803700d417080fd027e006c02886a3078e0fac15186950851014617080350cba0f1c2538349043a0cfc19b83e705461a5421c805101fa04fc00d87fa80a30f9c028401b806a0f1c00d8337068a0a7a028c21b043a084428a8121034d00d601a83d500a20b84152403580a20b8401a808d00a61cac03a872f028e071203ac08d0e36014c3958051094e128c3c4850b0242045c29b86e30d8a059c116873080a7023438d8051094e12941dd80530e5e0ec4158827b0a1a14ec03a8133080610643984075811a1c6c02880530e5e0ac41d8827b0a120eec25384a5086e0ea41eb80750d8a1ccc08981b50dfd014e02882e1006a1aca028c051011a014c164872a80eb0f241e883d30e621cd41f884330999014e02883d500a61d141ea80bb0e15014e1cb811480a3023402880530e361a94393405387ce0a84028805305961a943b18075022e1b5203ac7e903a21d9c1e680750e99014e02886a50d5901461f3812101621454029812101620514285812300a60eac10482170df61a9c40c80510ca105161e583ab0a9502c60b083cb036614dc15780b10596142c02983ab022e1b0436c86a704fa192c33a81450d3d0b2e25284a10d610abe058868c8367153c02941618796014c1d5808d0e361b8c0b0831d0d4e19540a2842308361ccc0d9827d0cfd058609186fe80a30abc0a2805102c2106a058c33f068a0bca029c08d00a61cbc058872b0826071609086e28163104c37183c1094e129408886c507ae0ea2029c3d500a61d4c1e08413059d014e25384a300a60bfc20987230eb20f2c20984a7094a0b2c08b86d107c61fa429c8673038a074434c875b01621d24185850e85ff1ad434a83c10d5d0456046872907aa1cec35b808d0e520f5439d81150e7e1c741d682ff0d8e1fa441c81c503a21a4c3a08433079a0fa429a854508de0c2c39c42ff811a1ca41ea81170e750456046872907aa1cec25284a1078a) (ReplayFast.packedGroup 6 0x1aa40a640ef868a10f410f40c78412168a05bc35306a2185a058c27f0876118a048c09f1042070203bc19300ee0692044c0b10099008e053809f0045021612182450b21018e0338176806b193401a8652808316f42b9859f00fa171a018c59d0b7215bc03e85c2802b005428f402d864a177a011c2150082003a010c2e30b6900662518127018d005e3cf81110f5100561c4801500420e240738017002a0e2400c40178712039c00a8479061a0294177809d04ca12ec0498383094608f40618389005a01cc011801706220f6c044808500620dac17b81c900c60a24215852b024e05c40be81e903de0ecc136408987b619bc14b8691035e06a424d40318d16005425d831f08f20c341c18265005a008c1ed83110712005c05282ef047a030c042836b05ee0b340e4828908560ff4093817102fa02dc12185a2805b005425d8479061a0294177809d04ca0e0c251823d01860e241a5813f05ce0ccc19a8163062a00c41ed812b005a14ac34880ef042605541f982af040e0a0c152402d87b611e4251823d01860244044829700c60e9c208827d0b6e00b42d9412b864a16e2048c3a1073e067c40b4089847a030c044812b09350086010847907060bac18a80270186128c1b3834d02f608f425d828f027e02043f9882103ca0aac156815f07ea0bf40488148827f08f418180d0825711a40dc88150399022606181f907b614ac15782a6810b11e418682a507da018c1d3852b082207541624023814a0bbc0cb823d01860c54416833301a2035c01880850045005e05282ef08f2065c18682650706128c11e80c305ce0dac1a582f5008a008c18883db05ee0d3421582bb002d008e33582f9033e0bfa00cc479032e0c341328383047a0c2c18c820301520bb41ed829103ca034401182e700c600640d9813e80c70a941f68207055e0c1c095818c804708f418580d106320bb4101802306020bca00ac5c500c600ec2d6801501120b3c1a885b4802b018c01d85ad002a0b5434482cf86e60e242da83370a0a13fc167839085ab0db411d852b05aa0fac1a4c28f05410cde12481590b390cb615b8594863b04dc18e852e83e307cc0f841cf8af6073c2bb431f864a16ea18ec4d904e30924113827086170ccc418430385de039a0f4c5ab0b5e03642cc407b8b7a167c03d85c70b7a07a42cf4301881a101c1d44215842a003a17fc463040d0a4e1a9834f0b75018e1c4829300c50a2606b80e680470d2c03f8045047a030c011828910420c82149c03b047f116c11f4289808a0d2c024823d0186008c41082fb02aa10342038292827f0a2409f83b9077e0c7a0dfc48b092206fa17dc01b0a2500c60518465104200c2177c03d05dd0be633782a0840f0fac1f683a88367098410340d980f607a2048c1b302a9018e06c803a8007000c031809085ef0fdc0bb42f58146035c2328215904214ca06cc34b0092039c10a80d905e90bce1c282f285eb08fc207838509160bce0cb83190cde123206cc34b01ce085411f840f06d608f406180a5013a0364036866f08c6213c226845705420a4e14783a8842b08fc250834b06d60e1406182eb02f60d3415582a908ca1fcc229829304290bbe021846481231e0404842e585da10fa0f2c03d05c900b62d0859b03ca00b2001c00b00060242174c06f02e10b96021800e85b302a401f854285ab102c20283a885a31f740cf426386a60e44290851a833b12940ce401784c6128c093834b009208f406182d102aa0e84190801701f50b46061823d00920d2c10f83f902a90b2e23784cb073506360c68152854f0c0c34841298252150a006c045047206540f987c302e600342188415007d056e0ca815a822b012408a419188d6086c035819082af0dcc17182a706fa016421084d4815b055c11f406f80de02b215fc2490446125c0c08394815b009405642b785c6108433b421d88820872151c18702250a361ef828c83630adc0d8429b88c2193214ac46102650a3614a87ef004602a213fc47d08e60ea2112c22504ef0924138426b85d60e1c18c402983da00a20f0c38508ca036a0a3c22706a6051c05741b188ca0782044c36d05d6119c0448300811f0bbc04e807f0a9101a625082eb08b2023c403401584820db400a8047003201a414483bf0361030642082d9018107c60ca84f0806709fc0f8844105d209341fe8033102508761fe82e8842f089c4294215870a1e9a105c233103d081e20a80da803b08c400e41f186c6112421680730ab6144429f41e9864a073c151855b065a13fc02641d788420a32089c2730001043e089810f0f15046e3c1811b0f41075600b81ca83a711e418641d1844e07420e4c7e903ad07060ea81d3043d0426007812d1042200408441bb8336155a0d9c3c70d5506c612085ca835b001c00180ac816702cc10c414583e605120a0c01b0281032611080c88357031427d4197870a0afa006c0070019064612b81f0828707cc0a14177880e0bea0a5c2310a0d051612d8450821b082c0cb40f783e6133a078c1b3071d031e131821e816f0d4c13540b389ca149c08c4029805207f42b140af86a61372046c3730969013619281b0808f0db40a2403986be03da016c1930ac500a60e7855d09b20562010c3830ccd004e350858a80230b9c14d82d0800300441198215000206fc24a80388023085c12c80c7024e)))) (q (q (ReplayFast.packedGroup 6 0x8840c280ed027a07fc0d1400b8b5a1714018800a806f11b41874031800616fc1a88015019d002e262800b003a0c8c1b98351071e149c3e58031006e15ac28d8570806f139402981890b1900c600e835106e60c8c1c7852509d204ec0058351071e149c27280b1014a03442b580b90b19002e262801d0062170c005856e806300741b9832306a20e2c29284e90276168c00e823506e60c8c1a8838b0a4e15bc0b381f50b86056c2ce401d800616fa00ac25502f1002e00a8118800f09440bc40058902096c061823903e600c40ca852b010a01b432783a9013e051431a80f3001e06f40968060800716d40108007000602dc25d84bf001600141b880ee800b0e6420e84bb000a015c1b8809100cd001600284b906e2019c29784d900a1002e1b8800a800f00842e2800706a20dcc1c8852f09b2007401b822300ea079c2d140518b46048c3004037800a162a00ec007016e0d4401b8223003900de1a88373072214bc26c82b1000a07c42f9401d86e60e4429784d904ed001e01080b7000e03742d64007800e0e2426280e8802701440b48120800f001c1c484c901ba02da003c005002600740778373006e001c2e340ef84c6170a00ec56b0b1a163c1b9801c81a315ac1078582816f15f4010838901ce00141ba83510722149c3e584c5016d02ee05d857e810b07cc41d401f83e6007a011c24b01fe0492001c0850b26008c0778002804702140018021004612fc31c408580420212067c0dd0af9001e1a88006810b021400180cf097e1712067c00506a20dcc1c880c78a4e1f2c05bc5c30a36162a052c3270a4e139405240b18b0a08bc2d240a5831208bc2b840918a4a145c0324085898a000a01bc573006e163a03bc351056d019e1a881a680cb0b8c0584063845201da030c1b705f5014612b820a809f00142df4001830e0002018c25b020500be13082c8803f08dc00f402b86a6089c0784003800616d200bc32504bd000e1718002802b08c402885268017001401885a88007000c3c6400784c6146c200832f0571000e001800b002e001c00a86190c2e02dc1248373072214bc26c81590246180c0f88608802b0dc400a802b07220d4c2fe82bf0c7500ae292852f09d2136424b802b0bfd001e00b8003001600bc30b80b706e20e4429784d902461824003861301b207c4301402f802e000c005801506e2013c1a98227005d013e1b88245070a17f411181810056203c280847903a60cac0bf8517083a0bac3e282dc805f091440781810bf5005e001800b002a005c017835106e2069c29784d9009e089c13181230bde17a4124834302b209a412e80a508d607742f3404f8c42018c124815903e2181a00bc0150016000c027835106e2069c292852f0a2e136400b806304c60182031c5ed0c1a088c270404f802a002c001804f044e088c2c64061824617a2027c24506a20dc40d3880f0a4a14bc0c0851709b2005c13481e70be9011e0c181da8007000c0058015008e185431c82bf0b11011e2ca80150006002c017c35106e20adc0d3852f09b2163c015c2450302191a001c0030a3d002e015862b0016011c017860e808f00541b8802b006316bc131858680170dc4015862b0722149428b800b002e18a2017c0230c59005e1c284d30972107400b402b8a3e0054001838900ce0b9c308818b005619243d8400384820e1406280050016134c00384b90cca00bc02786790006011a015c4210c65008e12981d6802f015c058400b804200142d680850c92002c25d83710b6a0d44196880f0446163a005c38905ce062c01084170c92004c3d74005802a005c0c381130009001e052848704d5001601182eb002a005c12c8187024e08d41c4800703ea210c03685f1033a001400540078046005425f80170712001c018836304b2061c093823504e617c4072817b06960124178802b029a1f741fc81408063001c0118015097e005c1b880ef00420e44292855f098a0e2413980e506ce05ec015841d00c2031c2d34007802a001c00b4023802a005c0c38113002a005c12c8187024e12fc262829300f60dcc018802302560e3a018c015098a037401840238a4a149c23f87cb039e15fa00bc02305d6005411a83890be2005c0b78105090220d44218315004a039419f8062802f0054139827500460e2429e84950c9a0b9c010801680c705ec04840238712008c072806302de19c408240638712008c0728385002a09cc13a84c5002a12fc03383890a7a018c00b82e7053205dc335820680c7005425f853d00ce00840bb82070a5600c2011c01504e609d425f823501ba019403180cf06960124068853d02de041441a809f0046011417c40d1891e081c068852b03a9018e03180ce81df13142ea40cf8afa16542e281570b6902c61b882de801709640c382350aca076414f81010015017e25180fc801712e407281e5019e027c0dd4007846a049c1518259018a03bc1c28187097e002c0b18319062e11f41a387db00be02c40a7800701f5005e00b811f0d09043e087811a8017061c25c800a81a312541f58151029a0c0410982e48017096411a856503b2002c3ee87db0c9e2072005c259024e042c2b2800b05a1029e0a983c1029901b608080a703bd01862f285dd018d00ae12c8187024e030c11a802b029a054c06881cb028201b4404849a800b049c0308823000a) (q (ReplayFast.packedGroup 6 0x9840068415005e05c400787db103a012c334400d850e022c1ee830480130684003800103ee08cc0418009097e11841da800d005a126a004c1f704661184130803b082a0784004800e80230d94062806680030004005400d876e0ed2000c1a1000e0e240008013002209d400680e8802712fc0a180e901ae011416c401180220374006c00d08b61322008c1f303e2065406280f704c203a4119864f028a04cc0de865900aa006c0428013004e123c01240018342001c13080c50712000413a80e9047200dc0228011024e08fc024834b06420184264807f058a0e1c00c81b3060201bc00e842508ee0de41f24011831e00060d080070712000425184bf01d200dc011804703560042011c0450472128c130805b00ba10c402c8377037e05b418640118342001c1c48001097e03a401b80a9003a011c01f85bf008a02a40d0800704c208e406284a3043e004424c852302d6008c012c1c70541008e191811c80230c8c11c84fd0862009429e87f7021d000602f83090342001c1c4800100b6017406b801101ba0dac02284c900e208ec16182c709d5004602f838901d213141b780228003017c18481a1000e09841c4800101ba0dac02284c9047608fc20480110932098401383fa8023116c11c80f900a6081402b400180be0c8c1c480e90002123c0fb868680030684003805f07120c8c07484c503ee08cc151830904c2000406d83690d0e0cf4198833b092a0fac1f783b5021a1e3c3f1810b00960044238400f8216003c109865880bf16fc1c481a1000e00dc07484c503ee08cc027805f08fa123c03583390a7901ae13085d101460274189800f05020a8202fc52b070a09840628369032e017c06b84150632080c1858281068a0a3c3f48341021a0ea43f18393053214f202fc19706d214ac13085d10146042c007812f0f1e0a041038348801f003c0854059808a18da013c7eb004e05d2023c213032a01d2000c0010466098406e81ad0cb6084c174401f85d603141b1805f0552007a013c1710fba1f6c1ed878e803b009c00e403b85d6195a01bc261011e011420a803f03c100b61d0839d0911001e01683230076020400b84c5008e001c1a9834f006e095c02c84bf052a026a01bc00706a6131425f8627006e190a023c03b002e020401684bf098a178c02385e480b301cc128836f0612001c04b832901a6041c0f1846b01ea01ac3fc402d8b7e00b401d8081002e13141c480e5097e17e404f8059064a024202cc25100b20832016c03b0102005c26284bf01120e2407285f90bca00b40434089811217e404c409f86a60d3c04dc27b0c8102661a983550b91024613d863e81130d4c1a785e08103181400b803b098a12fc2ec808901020c8c00585bf064a0a6c30d40818c3a0d4c1ba838f0102149c29281f70466095c0ca803d0926173a044c08901220c8c19285bf0bf2186a048c353012a0dd41a9838f0a4a157c30f8255019a0dfc23580930436182a044c4c50b2d02061a980950c1500ee3c680178b2a005c2ce401d851a15341864017802e12fc00e40238b8615bc04485b8803b00742d64017804600742d684c500760204129856d012217e431880170b5502462df80470b5d021e129825e808f0d4c02340818b6200ee06e856e8047002c2e284970ace13fc1b8835500ee01342df829b0b71007e14382850361007600e85c30b3a1654005823f0976162c15f85c4803b00742ca822706a609142ce81f10b7e0dbc03b83230a4e20343e585f7003e02ba00ec5a3003a16fc01d81d3083a1654091850109ee007402780230b1500ee13384a9007500760f3836f0486089c1a9801c80d313940654067870a01a2032c21300af066409c4053895e17aa018c07300610066061823d003101461c484bf01d100de1918373049e11b401b83290199007e220801e8017002c2da40378276026401b404780ee1494274849680870184007c12d001d00f60f9815a803f08dc062825d03e606543e18659037a118c22a8061057a019a005c0030016007c2df84bb06a2031c03b401f86a2000c00f850509fe01dc2df401f8006002c0288053003e099411e80c306a216fc1b78323071e149428b8047024e006401e81db02fa127c03a80570cbe019201ec23d01860064093838704ca11ec0ce819b061a00f418382b3014d00f6021803d0a8606ca023c35106de0c8c1c780470a5d01de1b782c0808f1364023407584ca0ba4054406d80e6021c04080bd012606ca00fc01f0f19014e00f851e80a316b400fc4bf0015007619180f080171714029800b06a2007c00e8323022e11b402885a306a20c8c09b852f09b2092403681950472030c1a88323022e11ac00a857503e6097414e87f90136028403b85810c9e05140de87c30cb20424030405186a20c8c09b852f09b20924028806d830a191a028c351064604dc29784d9044a15aa00fc00b06a2000c00f85bf0646045c23685a2803f0144250805300160d4400185bf064604dc29784d9003e030c3c28047808e165200fc3510b7e0c8c09b852f09b2128402381ef04da08b40be801f0b99019e094829c80a3014c005824906e60d4400185bf0646045c236806700a21692033c5bf06a20c8c00a8351026e14bc26c804700ce15fc2cb80c501ed019e1a8831c80a7002c2ce83730562141427f806680a3089c0f780f08063) (ReplayFast.packedGroup 5 0x42ce80170006001c002800b00120dcc03e8355043213942938391002616e2004c35500320c8c1928219009e16fc2dd84e70b1a0bac32684db08820034031800f10861692002c003000e002c00a801b000a006402083230039000e00183730012005a001c011000e005400d80b30b7e00d4001401b8032171a00bc0050add005600280190bad00460028007063600441b9838f0a4e139410c80050ba6001c0028011056a15c2008c007003201ea004c35502c20e3a003c4c50a3e001600280010b39001600b800900360014158850509fe140c3e5837303da092400585c306a60a2c26e8015072100160028017001609040088020800b00240f685bf06de0c8c00d82490056170c00485bf00360ac428284ff01c6140c27c84f5002e002c133801f0482162c22c8807000a0ff40034021836a002200bc01b06e60024158850509fe01342dc401585c20872004c5ad01ba15f40058015064616fc00d8325004216e4115835306e619342208009095500562d6801b06e6002c00b802106a608ac1c782110a4e0ff43e581150956111422180dd06e60d4c1c7852509d2162c1ff857d002a0254420815d083e0b2a010c5ad098a170a004c5510012156a00ec0350b7d005e2ca8017003a037401040178036094c00e80170ade108410c826f0119008600d8253003a005c210808d0ad2136415885ac803f00641c480ac80130024227401d8afa165413d801b8b8a0066000859d00a200740e283870036030c251800b03da03642dc801f0b7e0bac09882ab0031007e00d801f003a07140f680d90b72002c1a98387044212fc19180770a4e14a429787cb09be1364255826d0882192403682d2803f013c00d801d06a60dbc110800b03da0c8c03b834b009200ac293852f00e607f427c87cb09b2068c256826d01d60ff40be8150803b12ec2e1401b897e16b200cc0c50706128c098801f049a1fc40398441028d00361ba800d0b8d004e17080330041003e2bf8035017615e2006c4e309ca1a5c004c55f09d20302003c1eb006100161698020800300043c6800f0012003400080050b7e0c8c04b85c306a600540bc8077012a07ec29285270b4614743e58165097e12ac31f8441016a064409940058012003c00681a1000e17e400282930b4604ac04a400f800215f2006c4c50712000407340098aaa000600581a1000e0024151800107120b6a004c00b00020b5c1c480e904ea0e24074800103ee0684003823308c2020c004823304c203140ca8173026606f432c8042801306840038261046607dc0008083097e11840048213001a003c20a802f0fb60192007c46101a900360cc82130106))) (q (ReplayFast.packedGroup 3 0x3e06f856e800700242d6800b0a061f2c272850109d200042b085b906c2052c2df813b00050036003857d01be0002005c0010006002413885ac800f001c00685bf001603242d6400b8002003c00685bf0016170c0038255002200e42b7401181c20002007c4c10b89003600680090b59003600083810016170c003824702b200a428085b905d6070c001400b89860002003c59d0002002c25e81f3000e171404980970b7e120441d827b0b29002e2d180010006000426185c3001207442d640078012001c2d64009898e0002003c0050b8a0dfc2af85010002130c2e181ef042d001625e8000800712f42e240018b82) (q (ReplayFast.packedGroup 2 0xe003857d0002003c0058503000601a42ce40038016140c3e584e50a0213a400485ad044e12740d080030b1600342b780bf015614b42168279026a0ebc1ff80050b8a09241bd8201096612d421a83cf099a150403c844a8007002c28180070afa000411b80030b46037c01e856e8007001c2be80010006) (ReplayFast.packedGroup 0 0x400184c30b85)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13679 : (runProg 6 (evenMask 217) (s13679,get4 s13679 0) p13679).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1.H2 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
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
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  intro h4 h12 h20 h56 h64 h72 h76 h80 h84 h103 h108 h120 h124 h128
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u4 Z141 4)
  have u3 := (R u20 (R u12 (R u4 Z149 4) 12) 20)
  have u2 := (R u20 (R u12 (R u4 Z155 4) 12) 20)
  have u8 := (R u20 (R u12 (R u4 Z158 4) 12) 20)
  have u36 := (R u20 (R u12 (R u4 Z161 4) 12) 20)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u17 := (R (R (R (R Z4033 u8 8) u56 56) u72 72) u120 120)
  have u81 := (R (R (R (R Z4034 u8 8) u56 56) u72 72) u120 120)
  have u33 := (R (R (R (R Z4035 u8 8) u56 56) u72 72) u120 120)
  have u97 := (R (R (R (R Z4036 u8 8) u56 56) u72 72) u120 120)
  have u100 := (R (R (R (R (R Z4864 u8 8) u36 36) u56 56) u72 72) u120 120)
  have u39 := (R (R (R (R (R Z4879 u8 8) u56 56) u72 72) u103 103) u120 120)
  have good : Claims4 f s13679 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u17 17) u33 33),(R u29 Z1483 29),Z2754,(R (R Z5504 u56 56) u120 120)⟩,⟨Z492,(R u100 Z1751 100),(R u124 Z3035 124),Z6204⟩,⟨Z979,(R Z2185 u108 108),Z3614,Z6502⟩,⟨Z1203,(R u109 Z2409 109),(R (R Z4799 u8 8) u72 72),Z7493⟩⟩,⟨⟨(R u65 Z126 65),(R u29 Z1501 29),(R u39 Z2807 39),Z5586⟩,⟨Z555,(R (R u100 (R Z1868 u68 68) 100) u108 108),(R u109 (R u93 Z3141 93) 109),Z6354⟩,⟨(R u20 (R u4 Z1008 4) 20),Z2243,Z3722,Z6546⟩,⟨Z1307,(R u113 Z2508 113),(R (R Z4840 u8 8) u72 72),(R Z7581 u108 108)⟩⟩,⟨⟨Z283,(R u93 Z1536 93),Z2946,Z5852⟩,⟨(R u45 (R u29 Z634 29) 45),Z1963,(R u128 Z3300 128),Z6412⟩,⟨Z1128,(R u109 Z2321 109),Z3842,Z6624⟩,⟨Z1357,(R u113 Z2555 113),(R (R (R (R Z4894 u8 8) u56 56) u72 72) u120 120),(R Z7798 u108 108)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R u93 Z1593 93),(R u124 Z2988 124),Z6118⟩,⟨(R u80 Z819 80),Z2030,Z3437,Z6458⟩,⟨Z1175,(R u109 Z2356 109),Z3881,Z6690⟩,⟨Z1411,(R u113 Z2616 113),Z5296,Z1411⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u93 Z1488 93),Z2777,Z5523⟩,⟨Z504,(R Z1763 u97 97),Z3051,Z6218⟩,⟨(R (R Z985 u81 81) u84 84),Z2189,Z3632,Z6510⟩,⟨(R (R (R Z1250 u72 72) u84 84) u120 120),Z2435,(R (R Z4804 u8 8) u72 72),Z7514⟩⟩,⟨⟨(R u65 Z130 65),(R u29 Z1506 29),(R Z2835 u120 120),(R (R Z5721 u56 56) u120 120)⟩,⟨(R Z559 u76 76),(R u109 Z1905 109),Z3158,Z6368⟩,⟨(R u93 Z1076 93),(R u45 Z2298 45),Z3760,Z6572⟩,⟨Z1336,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R (R Z4850 u8 8) u72 72),Z7635⟩⟩,⟨⟨Z293,(R u29 Z1557 29),(R Z2967 u60 60),Z6050⟩,⟨(R u109 (R u93 Z664 93) 109),Z1971,(R u128 (R Z3314 u120 120) 128),(R Z6422 u108 108)⟩,⟨Z1139,(R u109 Z2325 109),Z3855,(R Z6636 u108 108)⟩,⟨Z1383,Z2575,Z5071,Z1383⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z1629 u16 16) u64 64),Z2997,Z6146⟩,⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R u45 Z2084 45),Z3456,Z6470⟩,⟨Z1186,(R u109 Z2363 109),Z3886,(R Z6994 u108 108)⟩,⟨(R u20 (R u12 Z1421 12) 20),(R (R (R Z2649 u36 36) u56 56) u60 60),Z5419,(R u20 (R u12 Z1421 12) 20)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u93 Z1492 93),(R Z2781 u120 120),(R (R Z5538 u56 56) u120 120)⟩,⟨(R Z509 u76 76),(R u100 Z1800 100),(R u128 (R u124 Z3085 124) 128),Z6258⟩,⟨(R u20 (R u4 Z995 4) 20),Z2230,Z3639,Z6518⟩,⟨Z1254,(R (R Z2459 u16 16) u64 64),(R (R Z4814 u8 8) u72 72),Z7540⟩⟩,⟨⟨Z244,(R u29 Z1510 29),Z2893,Z5736⟩,⟨(R u12 Z569 12),Z1936,Z3209,Z6386⟩,⟨(R Z1091 u81 81),(R u109 Z2313 109),Z3765,Z6588⟩,⟨Z1344,(R u49 Z2528 49),(R (R Z4858 u8 8) u72 72),Z7663⟩⟩,⟨⟨(R Z297 u72 72),(R u29 Z1567 29),(R u124 Z2976 124),Z6060⟩,⟨Z722,Z1975,Z3331,Z6432⟩,⟨Z1144,(R u45 Z2331 45),Z3873,Z6654⟩,⟨Z1395,(R u113 Z2602 113),(R (R Z5161 u56 56) u120 120),Z1395⟩⟩,⟨⟨Z455,(R u80 Z1649 80),(R u124 Z3026 124),Z6178⟩,⟨Z927,Z2136,Z3464,Z6478⟩,⟨Z1195,(R u45 (R u39 Z2384 39) 45),(R (R Z4766 u8 8) u72 72),Z7165⟩,⟨Z1440,(R u49 Z2682 49),Z5434,Z1440⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u93 Z1496 93),Z2785,Z5558⟩,⟨(R u12 Z522 12),(R u100 Z1850 100),(R u128 (R u124 Z3096 124) 128),Z6276⟩,⟨(R u20 (R u4 Z1001 4) 20),(R Z2238 u108 108),Z3684,Z6534⟩,⟨(R u93 Z1287 93),(R u49 Z2490 49),(R (R Z4827 u8 8) u72 72),Z7567⟩⟩,⟨⟨(R (R Z270 u2 2) u8 8),(R u93 Z1532 93),(R u113 Z2933 113),(R (R Z5813 u56 56) u120 120)⟩,⟨(R u12 (R u4 Z580 4) 12),Z1948,Z3263,Z6404⟩,⟨Z1111,(R u109 Z2317 109),Z3799,(R Z6604 u108 108)⟩,⟨Z1353,(R u113 Z2551 113),(R (R (R (R Z4885 u8 8) u56 56) u72 72) u120 120),Z7725⟩⟩,⟨⟨(R u39 Z320 39),(R u93 Z1581 93),(R u124 Z2984 124),Z6078⟩,⟨(R u80 Z756 80),(R u39 Z1987 39),Z3339,Z6440⟩,⟨Z1154,(R u45 Z2336 45),Z3877,Z6676⟩,⟨Z1407,(R u113 Z2612 113),(R (R Z5231 u56 56) u120 120),Z1407⟩⟩,⟨⟨(R u12 Z472 12),(R (R (R Z1734 u2 2) u33 33) u36 36),(R u124 Z3031 124),Z6190⟩,⟨(R (R Z932 u81 81) u84 84),Z2159,Z3564,Z6494⟩,⟨Z1199,(R u45 Z2395 45),(R (R Z4775 u8 8) u72 72),Z7312⟩,⟨(R (R Z1460 u76 76) u84 84),(R u113 Z2720 113),Z5475,(R (R Z1460 u76 76) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u93 Z1485 93),(R Z2757 u56 56),Z5512⟩,⟨Z495,(R u100 Z1754 100),Z3037,(R Z6208 u108 108)⟩,⟨Z980,(R Z2186 u108 108),Z3615,Z6504⟩,⟨(R u20 Z1206 20),(R u109 Z2420 109),(R (R Z4800 u8 8) u72 72),(R Z7494 u108 108)⟩⟩,⟨⟨(R u65 Z127 65),(R u29 Z1502 29),Z2828,(R (R Z5676 u56 56) u120 120)⟩,⟨Z556,(R (R u100 (R Z1869 u68 68) 100) u108 108),(R u109 (R u93 Z3147 93) 109),Z6358⟩,⟨(R u20 (R u4 Z1009 4) 20),(R u12 Z2249 12),Z3756,Z6552⟩,⟨Z1328,(R u113 Z2511 113),(R (R (R (R Z4845 u8 8) u56 56) u72 72) u120 120),Z7582⟩⟩,⟨⟨Z290,(R u29 Z1554 29),Z2953,(R (R Z5871 u56 56) u120 120)⟩,⟨(R u109 (R u93 Z654 93) 109),Z1966,(R u128 (R u124 Z3302 124) 128),Z6414⟩,⟨Z1132,(R u109 Z2322 109),Z3848,(R Z6630 u108 108)⟩,⟨Z1359,(R u113 Z2556 113),(R (R (R (R Z4899 u8 8) u56 56) u72 72) u120 120),(R Z7825 u108 108)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R u93 Z1594 93),Z2989,Z6122⟩,⟨(R u80 (R (R Z824 u72 72) u76 76) 80),(R u39 Z2032 39),Z3451,Z6460⟩,⟨Z1179,(R u109 Z2360 109),Z3882,Z6692⟩,⟨Z1413,(R u113 Z2617 113),(R (R Z5308 u56 56) u120 120),Z1413⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u93 Z1489 93),Z2778,(R (R Z5528 u56 56) u120 120)⟩,⟨Z505,Z1765,(R u128 (R u124 Z3079 124) 128),Z6238⟩,⟨(R (R Z986 u81 81) u84 84),Z2199,Z3633,Z6512⟩,⟨(R (R Z1251 u72 72) u120 120),(R Z2456 u64 64),(R (R (R (R Z4809 u8 8) u56 56) u72 72) u120 120),(R Z7515 u108 108)⟩⟩,⟨⟨(R u1 Z195 1),(R u29 Z1507 29),(R (R Z2836 u103 103) u120 120),Z5723⟩,⟨(R Z560 u76 76),(R u109 Z1906 109),(R Z3181 u64 64),(R Z6374 u108 108)⟩,⟨(R u93 Z1077 93),(R u45 Z2299 45),Z3762,Z6580⟩,⟨Z1341,(R u49 Z2523 49),(R (R Z4852 u8 8) u72 72),(R Z7636 u108 108)⟩⟩,⟨⟨(R Z294 u72 72),(R u29 Z1564 29),(R Z2970 u60 60),Z6052⟩,⟨(R Z694 u16 16),Z1972,Z3317,Z6426⟩,⟨Z1140,(R u109 Z2326 109),Z3861,(R Z6638 u108 108)⟩,⟨Z1388,(R u49 Z2576 49),Z5093,Z1388⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z1630 u16 16) u64 64),Z2999,Z6150⟩,⟨Z883,(R u109 Z2110 109),Z3460,Z6472⟩,⟨Z1187,(R u109 Z2364 109),(R (R Z4753 u8 8) u72 72),(R Z7009 u108 108)⟩,⟨(R u20 Z1424 20),(R u124 (R u100 Z2662 100) 124),Z5422,(R u20 Z1424 20)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u93 Z1493 93),(R Z2782 u120 120),Z5552⟩,⟨Z512,Z1811,(R u124 Z3087 124),Z6264⟩,⟨(R u20 (R u4 Z997 4) 20),Z2235,Z3644,Z6520⟩,⟨(R u29 Z1255 29),(R (R Z2460 u16 16) u64 64),(R (R Z4817 u8 8) u72 72),Z7542⟩⟩,⟨⟨Z247,(R u93 Z1527 93),(R u49 Z2895 49),(R (R Z5749 u56 56) u120 120)⟩,⟨(R u12 (R u4 Z573 4) 12),Z1937,(R Z3234 u64 64),Z6390⟩,⟨Z1095,(R u109 Z2314 109),Z3771,Z6592⟩,⟨Z1347,(R u49 Z2530 49),(R (R Z4869 u8 8) u72 72),(R Z7667 u108 108)⟩⟩,⟨⟨Z298,(R u29 Z1568 29),Z2978,Z6066⟩,⟨(R Z747 u16 16),Z1976,Z3333,Z6434⟩,⟨Z1145,(R u45 Z2332 45),Z3874,Z6656⟩,⟨Z1400,(R u113 Z2603 113),(R (R Z5174 u56 56) u120 120),Z1400⟩⟩,⟨⟨Z459,(R u128 (R u80 Z1651 80) 128),(R u124 Z3028 124),Z6182⟩,⟨Z929,Z2150,Z3465,Z6480⟩,⟨Z1196,(R u45 Z2385 45),(R (R Z4767 u8 8) u72 72),Z7180⟩,⟨(R u124 Z1443 124),(R u113 Z2708 113),(R (R Z5439 u56 56) u120 120),(R u124 Z1443 124)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u93 Z1497 93),(R Z2786 u120 120),(R (R Z5568 u56 56) u120 120)⟩,⟨Z550,(R u100 Z1856 100),(R u124 (R Z3102 u108 108) 124),Z6278⟩,⟨(R u20 (R u4 Z1003 4) 20),(R Z2239 u108 108),Z3710,Z6536⟩,⟨(R u93 Z1292 93),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R (R Z4829 u8 8) u72 72),Z7570⟩⟩,⟨⟨(R (R Z273 u2 2) u8 8),(R u93 Z1533 93),(R u113 Z2934 113),Z5816⟩,⟨(R u12 (R u4 Z585 4) 12),Z1953,(R u128 (R u124 Z3291 124) 128),Z6406⟩,⟨Z1114,(R u109 Z2318 109),Z3813,Z6608⟩,⟨Z1354,(R u113 Z2552 113),(R (R Z4887 u8 8) u72 72),(R Z7741 u108 108)⟩⟩,⟨⟨Z340,(R u93 Z1590 93),(R u124 Z2985 124),Z6082⟩,⟨Z776,(R u39 Z1996 39),Z3373,Z6450⟩,⟨Z1155,(R u45 Z2337 45),Z3878,Z6680⟩,⟨Z1408,(R u113 Z2613 113),(R (R Z5281 u56 56) u120 120),Z1408⟩⟩,⟨⟨(R u12 Z475 12),(R (R (R Z1735 u2 2) u33 33) u36 36),(R u124 Z3032 124),Z6192⟩,⟨(R (R Z933 u81 81) u84 84),Z2182,Z3566,Z6496⟩,⟨Z1200,(R u45 (R u39 Z2396 39) 45),(R (R Z4777 u8 8) u72 72),Z7345⟩,⟨(R u29 Z1468 29),Z2731,(R (R Z5477 u56 56) u120 120),(R u29 Z1468 29)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u93 Z1486 93),Z2769,(R (R Z5517 u56 56) u120 120)⟩,⟨Z502,Z1755,Z3042,Z6210⟩,⟨(R (R Z983 u81 81) u84 84),Z2187,Z3618,(R Z6506 u108 108)⟩,⟨(R u20 Z1212 20),(R u109 Z2421 109),(R (R Z4801 u8 8) u72 72),Z7504⟩⟩,⟨⟨(R u65 Z128 65),(R u29 Z1503 29),Z2831,(R (R Z5689 u56 56) u120 120)⟩,⟨Z557,(R (R u100 (R Z1870 u68 68) 100) u108 108),(R u109 (R u93 Z3150 93) 109),Z6362⟩,⟨(R u29 Z1044 29),(R u12 Z2255 12),Z3758,Z6554⟩,⟨Z1330,(R u113 Z2512 113),(R (R Z4847 u8 8) u72 72),(R Z7612 u108 108)⟩⟩,⟨⟨Z291,(R u29 Z1555 29),Z2964,Z6030⟩,⟨(R u109 (R u93 Z660 93) 109),Z1967,(R u128 (R u124 Z3303 124) 128),Z6416⟩,⟨Z1133,(R u109 Z2323 109),Z3850,(R Z6632 u108 108)⟩,⟨Z1360,(R u113 Z2557 113),(R (R (R (R Z4900 u8 8) u56 56) u72 72) u120 120),Z7835⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R u93 Z1595 93),Z2990,Z6126⟩,⟨(R u80 (R (R Z825 u72 72) u76 76) 80),(R u100 Z2067 100),Z3452,Z6464⟩,⟨Z1180,(R u109 Z2361 109),Z3883,Z6694⟩,⟨(R u12 Z1416 12),Z2626,(R (R Z5309 u56 56) u120 120),(R u12 Z1416 12)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u93 Z1490 93),Z2779,Z5530⟩,⟨(R Z506 u76 76),(R (R (R Z1789 u3 3) u33 33) u36 36),(R u124 Z3080 124),Z6246⟩,⟨(R Z988 u81 81),Z2209,Z3635,Z6514⟩,⟨(R (R (R Z1252 u72 72) u84 84) u120 120),(R Z2457 u16 16),(R (R Z4811 u8 8) u72 72),Z7531⟩⟩,⟨⟨(R u65 Z221 65),(R u29 Z1508 29),(R (R Z2837 u103 103) u120 120),Z5724⟩,⟨(R Z562 u76 76),(R u109 Z1917 109),(R Z3182 u64 64),Z6378⟩,⟨(R u93 Z1082 93),(R u45 Z2302 45),Z3763,Z6582⟩,⟨Z1342,(R u49 Z2525 49),(R (R (R (R Z4855 u8 8) u56 56) u72 72) u120 120),Z7637⟩⟩,⟨⟨(R Z295 u72 72),(R u29 Z1565 29),(R u124 Z2973 124),Z6054⟩,⟨(R Z695 u16 16),Z1973,Z3318,Z6428⟩,⟨Z1142,(R u109 Z2328 109),Z3866,(R Z6640 u108 108)⟩,⟨Z1391,(R u49 Z2577 49),(R (R Z5111 u56 56) u120 120),Z1391⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z1631 u16 16) u64 64),Z3018,Z6154⟩,⟨(R u20 Z894 20),(R u109 Z2121 109),Z3462,Z6474⟩,⟨Z1190,(R u109 Z2365 109),(R (R Z4757 u8 8) u72 72),(R Z7017 u108 108)⟩,⟨(R u12 Z1425 12),(R u124 (R u100 Z2668 100) 124),Z5429,(R u12 Z1425 12)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u93 Z1494 93),(R Z2783 u120 120),(R (R Z5555 u56 56) u120 120)⟩,⟨(R u12 Z518 12),(R (R Z1817 u97 97) u103 103),(R u128 (R u124 Z3089 124) 128),Z6270⟩,⟨(R u20 Z998 20),(R Z2236 u108 108),Z3675,Z6522⟩,⟨(R u93 Z1281 93),(R (R Z2461 u16 16) u64 64),(R (R (R (R Z4822 u8 8) u56 56) u72 72) u120 120),(R Z7546 u108 108)⟩⟩,⟨⟨Z255,(R u93 Z1528 93),(R u49 Z2902 49),(R (R Z5798 u56 56) u120 120)⟩,⟨(R u12 (R u4 Z574 4) 12),Z1940,(R Z3235 u64 64),Z6394⟩,⟨Z1105,(R u109 Z2315 109),Z3793,Z6596⟩,⟨Z1348,(R u113 Z2549 113),(R (R (R (R Z4872 u8 8) u56 56) u72 72) u120 120),Z7680⟩⟩,⟨⟨(R Z299 u72 72),(R u29 Z1569 29),Z2979,Z6068⟩,⟨(R Z748 u16 16),(R u39 Z1983 39),Z3335,Z6436⟩,⟨Z1146,(R u45 Z2333 45),Z3875,Z6658⟩,⟨Z1403,(R u113 Z2604 113),Z5176,Z1403⟩⟩,⟨⟨(R u12 Z460 12),(R u128 (R u80 Z1652 80) 128),(R u124 Z3029 124),Z6184⟩,⟨(R (R Z930 u81 81) u84 84),Z2152,Z3528,Z6482⟩,⟨Z1197,(R u45 Z2386 45),(R (R Z4769 u8 8) u72 72),Z7240⟩,⟨(R u124 Z1446 124),(R u113 Z2713 113),(R (R Z5450 u56 56) u120 120),(R u124 Z1446 124)⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),(R u93 Z1498 93),Z2787,(R (R Z5582 u56 56) u120 120)⟩,⟨Z551,(R (R u100 (R Z1866 u68 68) 100) u108 108),(R u45 (R u29 Z3115 29) 45),Z6286⟩,⟨(R u20 (R u4 Z1005 4) 20),(R Z2240 u108 108),Z3716,Z6540⟩,⟨(R u93 Z1293 93),(R u113 Z2506 113),(R (R (R (R Z4834 u8 8) u56 56) u72 72) u120 120),Z7572⟩⟩,⟨⟨Z281,(R u93 Z1534 93),(R u113 Z2939 113),(R (R Z5848 u56 56) u120 120)⟩,⟨(R (R u12 Z588 12) u16 16),Z1956,(R u128 (R u124 Z3296 124) 128),Z6408⟩,⟨Z1117,(R u109 Z2319 109),Z3823,Z6610⟩,⟨Z1355,(R u113 Z2553 113),(R (R Z4888 u8 8) u72 72),(R Z7749 u108 108)⟩⟩,⟨⟨Z343,(R u93 Z1591 93),(R u124 Z2986 124),Z6102⟩,⟨(R u80 Z806 80),(R u39 Z1998 39),Z3375,Z6452⟩,⟨Z1158,(R u45 Z2338 45),Z3879,Z6682⟩,⟨Z1409,(R u113 Z2614 113),Z5283,Z1409⟩⟩,⟨⟨Z478,(R (R (R Z1736 u2 2) u33 33) u36 36),(R u124 Z3033 124),Z6198⟩,⟨Z936,(R Z2183 u108 108),Z3575,Z6498⟩,⟨Z1201,(R u45 (R u39 Z2397 39) 45),(R (R (R (R Z4780 u8 8) u56 56) u72 72) u120 120),Z7390⟩,⟨(R u29 Z1473 29),Z2734,Z5479,(R u29 Z1473 29)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u93 Z1487 93),Z2770,Z5519⟩,⟨Z503,Z1756,Z3044,Z6214⟩,⟨(R (R Z984 u81 81) u84 84),(R Z2188 u108 108),Z3619,(R Z6508 u108 108)⟩,⟨Z1229,(R u109 Z2424 109),(R (R Z4802 u8 8) u72 72),Z7506⟩⟩,⟨⟨(R u65 Z129 65),(R u29 Z1504 29),(R (R Z2834 u103 103) u120 120),(R (R Z5703 u56 56) u120 120)⟩,⟨Z558,(R u45 (R u39 Z1873 39) 45),(R u109 (R u93 Z3151 93) 109),Z6366⟩,⟨(R u93 Z1070 93),(R u45 Z2297 45),Z3759,Z6556⟩,⟨Z1335,(R u113 Z2515 113),(R (R Z4848 u8 8) u72 72),Z7625⟩⟩,⟨⟨Z292,(R u29 Z1556 29),Z2965,Z6046⟩,⟨(R u109 (R u93 Z663 93) 109),Z1969,(R u128 (R u124 Z3309 124) 128),Z6420⟩,⟨Z1134,(R u109 Z2324 109),Z3854,(R Z6634 u108 108)⟩,⟨Z1370,(R u113 Z2558 113),(R (R Z4903 u8 8) u72 72),Z7844⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z1606,Z2991,Z6130⟩,⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R (R (R Z2080 u72 72) u103 103) u120 120),Z3454,(R Z6466 u108 108)⟩,⟨Z1181,(R u109 Z2362 109),Z3885,Z6696⟩,⟨(R u12 Z1419 12),Z2628,Z5418,(R u12 Z1419 12)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R u93 Z1491 93),Z2780,Z5533⟩,⟨(R Z507 u76 76),(R u100 Z1799 100),(R u128 (R u124 Z3083 124) 128),Z6250⟩,⟨(R u20 (R u4 Z992 4) 20),Z2212,Z3637,Z6516⟩,⟨(R (R (R Z1253 u72 72) u84 84) u120 120),(R (R Z2458 u16 16) u64 64),(R (R Z4812 u8 8) u72 72),(R Z7539 u108 108)⟩⟩,⟨⟨(R u65 Z232 65),(R u29 Z1509 29),(R (R Z2838 u103 103) u120 120),(R (R Z5734 u56 56) u120 120)⟩,⟨(R u12 (R u4 Z567 4) 12),Z1924,(R u128 Z3195 128),Z6382⟩,⟨(R u93 Z1083 93),(R u45 Z2303 45),Z3764,Z6584⟩,⟨Z1343,(R u49 Z2527 49),(R (R Z4857 u8 8) u72 72),Z7662⟩⟩,⟨⟨(R Z296 u72 72),(R u29 Z1566 29),(R u124 Z2975 124),Z6058⟩,⟨(R u80 Z708 80),Z1974,Z3326,Z6430⟩,⟨Z1143,(R u45 Z2330 45),Z3868,(R Z6646 u108 108)⟩,⟨Z1394,(R u49 Z2586 49),Z5114,Z1394⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z1632 u16 16) u64 64),(R Z3023 u60 60),Z6156⟩,⟨Z926,(R u109 Z2122 109),Z3463,Z6476⟩,⟨Z1193,(R u45 Z2383 45),(R (R (R (R Z4764 u8 8) u56 56) u72 72) u120 120),Z7087⟩,⟨(R u20 (R u12 Z1430 12) 20),Z2681,Z5430,(R u20 (R u12 Z1430 12) 20)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u93 Z1495 93),(R Z2784 u120 120),Z5557⟩,⟨(R u12 Z519 12),(R u100 Z1847 100),(R u124 Z3093 124),Z6274⟩,⟨(R u20 (R u4 Z999 4) 20),(R Z2237 u108 108),Z3680,Z6526⟩,⟨(R u93 Z1286 93),(R u128 (R u80 Z2481 80) 128),(R (R Z4824 u8 8) u72 72),Z7559⟩⟩,⟨⟨Z267,(R u93 Z1531 93),(R u113 Z2928 113),Z5800⟩,⟨(R u12 (R u4 Z579 4) 12),Z1943,(R u128 Z3242 128),Z6402⟩,⟨Z1107,(R u109 Z2316 109),Z3794,(R Z6602 u108 108)⟩,⟨Z1350,(R u113 Z2550 113),(R (R Z4874 u8 8) u72 72),(R Z7712 u108 108)⟩⟩,⟨⟨Z300,(R u93 Z1580 93),(R u124 Z2983 124),(R Z6074 u108 108)⟩,⟨(R u80 Z755 80),(R u39 Z1984 39),Z3337,Z6438⟩,⟨Z1147,(R u45 Z2335 45),Z3876,Z6674⟩,⟨Z1406,(R u113 Z2605 113),(R (R Z5189 u56 56) u120 120),Z1406⟩⟩,⟨⟨(R u12 Z471 12),Z1712,(R u124 Z3030 124),Z6186⟩,⟨(R (R Z931 u81 81) u84 84),Z2156,Z3536,Z6486⟩,⟨Z1198,(R u45 Z2394 45),(R (R Z4771 u8 8) u72 72),Z7285⟩,⟨(R u124 Z1452 124),(R u113 Z2719 113),Z5474,(R u124 Z1452 124)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u93 Z1499 93),(R u39 Z2804 39),(R (R Z5583 u56 56) u120 120)⟩,⟨Z554,(R u100 (R Z1867 u68 68) 100),(R u45 (R u29 Z3121 29) 45),Z6350⟩,⟨(R u20 (R u4 Z1006 4) 20),Z2241,Z3719,(R Z6542 u108 108)⟩,⟨(R Z1304 u81 81),(R u113 Z2507 113),(R (R Z4837 u8 8) u72 72),Z7580⟩⟩,⟨⟨Z282,(R u93 Z1535 93),Z2942,(R (R Z5849 u56 56) u120 120)⟩,⟨(R u45 (R u29 Z628 29) 45),Z1962,(R u128 (R u124 Z3297 124) 128),Z6410⟩,⟨Z1122,(R u109 Z2320 109),Z3830,Z6620⟩,⟨Z1356,(R u113 Z2554 113),(R (R (R (R Z4890 u8 8) u56 56) u72 72) u120 120),Z7789⟩⟩,⟨⟨(R Z347 u72 72),(R u93 Z1592 93),(R u124 Z2987 124),Z6114⟩,⟨(R u80 Z807 80),(R u39 Z2001 39),Z3434,Z6454⟩,⟨Z1170,(R u45 Z2339 45),Z3880,Z6684⟩,⟨Z1410,(R u113 Z2615 113),(R (R Z5294 u56 56) u120 120),Z1410⟩⟩,⟨⟨Z491,(R u100 Z1749 100),(R u124 Z3034 124),Z6200⟩,⟨(R u20 Z941 20),(R Z2184 u108 108),Z3591,Z6500⟩,⟨(R u20 Z1202 20),(R u45 Z2398 45),(R (R Z4782 u8 8) u72 72),Z7489⟩,⟨(R u29 Z1477 29),Z2743,Z5480,(R u29 Z1477 29)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13679 ok13679)
