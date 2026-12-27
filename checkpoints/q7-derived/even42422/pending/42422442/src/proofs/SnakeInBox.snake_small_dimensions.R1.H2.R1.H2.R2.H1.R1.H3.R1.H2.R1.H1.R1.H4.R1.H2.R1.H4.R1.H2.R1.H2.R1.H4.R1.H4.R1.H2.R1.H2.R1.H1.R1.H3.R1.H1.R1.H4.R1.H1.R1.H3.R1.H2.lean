import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s29032 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13087522846) (lf 57349) (lf 57349)) (node (lf 1286173) (lf 7084360458003596869660) (lf 1286173) (lf 1286173)) (node (lf 1613893) (lf 123158187999296) (lf 1613893) (lf 1613893)) (node (lf 7315742797) (lf 129752439291926) (lf 7315742797) (lf 7315742797))) (node (node (lf 22541129293831) (lf 1008922877850550356) (lf 22541129293831) (lf 22541129293831)) (node (lf 7181033515) (lf 7896026205547059920926) (lf 7181033515) (lf 7181033515)) (node (lf 59928820162573) (lf 137998239465486) (lf 59928820162573) (lf 59928820162573)) (node (lf 2089185) (lf 852056) (lf 2089185) (lf 2089185))) (node (node (lf 87420906365063) (lf 7822284257551779889168) (lf 87420906365063) (lf 87420906365063)) (node (lf 105564995960976) (lf 1144030862041055272) (lf 105564995960976) (lf 105564995960976)) (node (lf 53332287348821) (lf 138001863475268) (lf 53332287348821) (lf 53332287348821)) (node (lf 3391797) (lf 891820484265033796) (lf 3391797) (lf 3391797))) (node (node (lf 99516071190661) (lf 7084360455804573614104) (lf 99516071190661) (lf 99516071190661)) (node (lf 2056381) (lf 963865983540887598) (lf 2056381) (lf 2056381)) (node (lf 12986944728738600517712) (lf 8707754990291166740488) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3408241))) (node (node (node (lf 1597579) (lf 1008913530995081268) (lf 1597579) (lf 1597579)) (node (lf 999886538786652302) (lf 8265006121918684200988) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 98531217821732469624815622) (lf 9371954905720602493000) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8523735087) (lf 11812503588) (lf 8523735087) (lf 8523735087))) (node (node (lf 684626317392527492) (lf 9371630615761105649680) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 97318390292645) (lf 117658348077086) (lf 97318390292645) (lf 97318390292645)) (node (lf 123709085524113) (lf 11006148635) (lf 123709085524113) (lf 123709085524113)) (node (lf 3449251) (lf 747687704002871332) (lf 3449251) (lf 3449251))) (node (node (lf 1225023080250851340) (lf 5829873772398985314328) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 64324987412501) (lf 100067101294636) (lf 64324987412501) (lf 64324987412501)) (node (lf 778315) (lf 16845275224) (lf 778315) (lf 778315)) (node (lf 3178821) (lf 1062963868517204048) (lf 3178821) (lf 3178821))) (node (node (lf 30238650343447) (lf 8265006119719660945432) (lf 30238650343447) (lf 30238650343447)) (node (lf 4094074925) (lf 864790089602433076) (lf 4094074925) (lf 4094074925)) (node (lf 1990887) (lf 129751768203276) (lf 1990887) (lf 1990887)) (lf 3391869))) (node (node (node (lf 10000343173) (lf 963875879145463872) (lf 10000343173) (lf 10000343173)) (node (lf 88255274414891845003001860) (lf 783713199668396062) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 44535120453641) (lf 139653010145376) (lf 44535120453641) (lf 44535120453641)) (node (lf 7986913395) (lf 130853024677926) (lf 7986913395) (lf 7986913395))) (node (node (lf 15944059559947) (lf 86871082516496) (lf 15944059559947) (lf 15944059559947)) (node (lf 8707709974640019669132) (lf 864790088797028392) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1744981) (lf 15838961772) (lf 1744981) (lf 1744981)) (node (lf 3277077) (lf 96768164167718) (lf 3277077) (lf 3277077))) (node (node (lf 936845489248256136) (lf 7822131139562495524888) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 11437512784544503578646) (lf 116559775957036) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 2056395) (lf 91268592222216) (lf 2056395) (lf 2056395)) (lf 3424599)) (node (node (lf 118208171532435) (lf 9371954879332323426328) (lf 118208171532435) (lf 118208171532435)) (node (lf 8523358271) (lf 9371909858729212428340) (lf 8523358271) (lf 8523358271)) (node (lf 15906676933) (lf 129751902421006) (lf 15906676933) (lf 15906676933)) (lf 79169938022416))) (node (node (node (lf 4764852231) (lf 117653516156963) (lf 4764852231) (lf 4764852231)) (node (lf 88859811120682653817520134) (lf 6715398556030482104350) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 114912455614601) (lf 137997836812296) (lf 114912455614601) (lf 114912455614601)) (node (lf 13798732086116386390102) (lf 130855037943876) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 95118293049477) (lf 9371729694952907980816) (lf 95118293049477) (lf 95118293049477)) (node (lf 131403384971407) (lf 1144019866924613672) (lf 131403384971407) (lf 131403384971407)) (node (lf 120960574849172) (lf 1130512369261789222) (lf 120960574849172) (lf 120960574849172)) (node (lf 3260709) (lf 936857585956028486) (lf 3260709) (lf 3260709))) (node (node (lf 29139004497941) (lf 7084324427007554584600) (lf 29139004497941) (lf 29139004497941)) (node (lf 1581237) (lf 7084369475098456277038) (lf 1581237) (lf 1581237)) (node (lf 123160135106716) (lf 747672310840082440) (lf 123160135106716) (lf 123160135106716)) (lf 3514795)) (node (node (lf 48929945329673) (lf 963856087935942684) (lf 48929945329673) (lf 48929945329673)) (node (lf 1581121) (lf 123157516910646) (lf 1581121) (lf 1581121)) (node (lf 15503777959) (lf 9932832788) (lf 15503777959) (lf 15503777959)) (lf 963853888912908312)))) (node (node (node (node (lf 77978150488493595035746308) (lf 10939367464) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 103914386137229) (lf 7896017197248293535772) (lf 103914386137229) (lf 103914386137229)) (node (lf 97926681115941660810297348) (lf 9371900858127027437632) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315497005) (lf 747680007421476886) (lf 7315497005) (lf 7315497005))) (node (node (lf 40134926082057) (lf 5756068777307456864272) (lf 40134926082057) (lf 40134926082057)) (node (lf 15772000427) (lf 105563719991326) (lf 15772000427) (lf 15772000427)) (node (lf 100344827939109294114947084) (lf 1130511268542185492) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 17047486656) (lf 966744) (lf 17047486656) (lf 17047486656))) (node (node (lf 96217938911367) (lf 109960827043856) (lf 96217938911367) (lf 96217938911367)) (node (lf 3691405331) (lf 95669054717996) (lf 3691405331) (lf 3691405331)) (node (lf 48934106505241) (lf 138001863589956) (lf 48934106505241) (lf 48934106505241)) (node (lf 3359035) (lf 1062957271447437380) (lf 3359035) (lf 3359035))) (node (node (lf 117108525670533) (lf 8264952076524132401176) (lf 117108525670533) (lf 117108525670533)) (node (lf 2056383) (lf 117659421818926) (lf 2056383) (lf 2056383)) (node (lf 1585320401457315920) (lf 1062924286098604040) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3228021))) (node (node (node (lf 1089541) (lf 12215148598) (lf 1089541) (lf 1089541)) (node (lf 303139) (lf 954848888547278876) (lf 303139) (lf 303139)) (node (lf 1035945575462789314) (lf 17046683724) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1144045712696983726) (lf 11006574628) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 900803498022609030) (lf 7084252365015470014480) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 103915728511141) (lf 9371900839435329765406) (lf 103915728511141) (lf 103915728511141)) (node (lf 15034097808) (lf 1441947) (lf 15034097808) (lf 15034097808)) (node (lf 3178761) (lf 1062946280089419812) (lf 3178761) (lf 3178761))) (node (node (lf 97316511015053) (lf 6715317487938654404632) (lf 97316511015053) (lf 97316511015053)) (node (lf 12148170917) (lf 9371765739143089799212) (lf 12148170917) (lf 12148170917)) (node (lf 1827037) (lf 138004547928172) (lf 1827037) (lf 1827037)) (node (lf 3293509) (lf 129749620686936) (lf 3293509) (lf 3293509))) (node (node (lf 47830836371463) (lf 10201169944) (lf 47830836371463) (lf 47830836371463)) (node (lf 499757) (lf 9371810779537410097204) (lf 499757) (lf 499757)) (node (lf 1925315) (lf 96766419337228) (lf 1925315) (lf 1925315)) (lf 3506557))) (node (node (node (lf 11074117765) (lf 13422362691) (lf 11074117765) (lf 11074117765)) (node (lf 810742502000967812) (lf 86866519195678) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 48933703852101) (lf 1130480481410842632) (lf 48933703852101) (lf 48933703852101)) (node (lf 137455262646450) (lf 13960085584) (lf 137455262646450) (lf 137455262646450))) (node (node (lf 42334217707533) (lf 864770297587630096) (lf 42334217707533) (lf 42334217707533)) (node (lf 11142112669538808283150) (lf 963869282075574312) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 64327403610133) (lf 966683) (lf 64327403610133) (lf 64327403610133)) (node (lf 3391773) (lf 8781541983078813581350) (lf 3391773) (lf 3391773))) (node (node (lf 82814444134824463330082835) (lf 810731499300388888) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12282388631) (lf 7896161321232462676012) (lf 12282388631) (lf 12282388631)) (node (lf 6510321741) (lf 114358336749576) (lf 6510321741) (lf 6510321741)) (lf 3277145)) (node (node (lf 118209782210711) (lf 6641539521041959993372) (lf 118209782210711) (lf 118209782210711)) (node (lf 4228243487) (lf 7896071254737473241142) (lf 4228243487) (lf 4228243487)) (node (lf 7449944167) (lf 891809492772634638) (lf 7449944167) (lf 7449944167)) (lf 954870333050617872))) (node (node (node (lf 9597689991) (lf 123158389325900) (lf 9597689991) (lf 9597689991)) (node (lf 1035927981531652258) (lf 7822203200455068467230) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 110514207752328) (lf 1130534357481406472) (lf 110514207752328) (lf 110514207752328)) (node (lf 2056427) (lf 13288276038) (lf 2056427) (lf 2056427))) (node (node (lf 774704907278172292) (lf 98965710602256) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 8781442908838841073806) (lf 1144024264971190312) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 48934106488855) (lf 138001998282822) (lf 48934106488855) (lf 48934106488855)) (node (lf 3211559) (lf 114361021169744) (lf 3211559) (lf 3211559))) (node (node (lf 46732801187861) (lf 7895981166252251250712) (lf 46732801187861) (lf 46732801187861)) (node (lf 516157) (lf 7896026214343152943150) (lf 516157) (lf 516157)) (node (lf 6510338079) (lf 891809492369981448) (lf 6510338079) (lf 6510338079)) (lf 3228003)) (node (node (lf 84122774184073) (lf 94568469331996) (lf 84122774184073) (lf 84122774184073)) (node (lf 175926223028284) (lf 9371900852629469298742) (lf 175926223028284) (lf 175926223028284)) (node (lf 7449976939) (lf 9933062164) (lf 7449976939) (lf 7449976939)) (lf 864780749122306076)))) (node (node (node (node (lf 1335429) (lf 963864884029186092) (lf 1335429) (lf 1335429)) (node (lf 990895282651873420) (lf 819740899189112860) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 125908377182341) (lf 963880277192048712) (lf 125908377182341) (lf 125908377182341)) (node (lf 130307833233580) (lf 882787996242837526) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 79791760605869320014209028) (lf 6641512492847125954576) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 1417261) (lf 900806791993557022) (lf 1417261) (lf 1417261)) (node (lf 5436448841) (lf 1130533258775068692) (lf 5436448841) (lf 5436448841)) (node (lf 3219847) (lf 966760) (lf 3219847) (lf 3219847))) (node (node (lf 783713206245908618) (lf 1008885487811264528) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 12148170899) (lf 6715425585324827770924) (lf 12148170899) (lf 12148170899)) (node (lf 53332287234073) (lf 138001997791302) (lf 53332287234073) (lf 53332287234073)) (node (lf 3350935) (lf 936857581124190278) (lf 3350935) (lf 3350935))) (node (node (lf 7822122132367603810436) (lf 819738700165857304) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 2056363) (lf 8265096203806836424750) (lf 2056363) (lf 2056363)) (node (lf 123709958095056) (lf 74774576168968) (lf 123709958095056) (lf 123709958095056)) (lf 3252619))) (node (node (node (lf 4630585349) (lf 105564055633984) (lf 4630585349) (lf 4630585349)) (node (lf 1351843) (lf 116558702215196) (lf 1351843) (lf 1351843)) (node (lf 1035945575395639430) (lf 1008923970718318668) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7449976937) (lf 11006820388) (lf 7449976937) (lf 7449976937))) (node (node (lf 5033287691) (lf 9371648630159615164432) (lf 5033287691) (lf 5033287691)) (node (lf 130304812916909) (lf 783720896249823272) (lf 130304812916909) (lf 130304812916909)) (node (lf 5839167571) (lf 13288824902) (lf 5839167571) (lf 5839167571)) (node (lf 3178765) (lf 891802893152731172) (lf 3178765) (lf 3178765))) (node (node (lf 114910844559503) (lf 7895909108658213191704) (lf 114910844559503) (lf 114910844559503)) (node (lf 12685058197) (lf 8265006130714777223212) (lf 12685058197) (lf 12685058197)) (node (lf 1810587) (lf 792710509358055432) (lf 1810587) (lf 1810587)) (lf 3260743)) (node (node (lf 87421443301523) (lf 1143997876692156440) (lf 87421443301523) (lf 87421443301523)) (node (lf 12685058221) (lf 1008905279020564532) (lf 12685058221) (lf 12685058221)) (node (lf 7852597349) (lf 90169483231246) (lf 7852597349) (lf 7852597349)) (lf 3408255))) (node (node (node (lf 13221798021) (lf 963880284506996808) (lf 13221798021) (lf 13221798021)) (node (lf 8412526040113556504708) (lf 1144001175226744862) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 48933166948361) (lf 1130493675550572552) (lf 48933166948361) (lf 48933166948361)) (node (lf 7852433461) (lf 15973351534) (lf 7852433461) (lf 7852433461))) (node (node (lf 42334217805837) (lf 774698305845559312) (lf 42334217805837) (lf 42334217805837)) (node (lf 11142328850567594819598) (lf 12214255656) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 102762974726246480931749908) (lf 1130511269615927332) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3522845) (lf 1062940778773151782) (lf 3522845) (lf 3522845))) (node (node (lf 12013723795) (lf 10200875032) (lf 12013723795) (lf 12013723795)) (node (lf 855784546461073558) (lf 9371909854331165917228) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 761941) (lf 130851011411976) (lf 761941) (lf 761941)) (lf 3490139)) (node (node (lf 7896026205551489900690) (lf 86871887822876) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 12953575583) (lf 8265042165009354391606) (lf 12953575583) (lf 12953575583)) (node (lf 7986864231) (lf 82473304375316) (lf 7986864231) (lf 7986864231)) (lf 864774695835664408))) (node (node (node (lf 10134610055) (lf 14362001475) (lf 10134610055) (lf 10134610055)) (node (lf 22542605918217) (lf 7084360459103108497438) (lf 22542605918217) (lf 22542605918217)) (node (lf 12175328511995280900106) (lf 1130485979237498892) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 1711431637323710524) (lf 13288505414) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 17043571204103) (lf 7084369458605781860368) (lf 17043571204103) (lf 17043571204103)) (node (lf 106114751783085) (lf 123151745384488) (lf 106114751783085) (lf 106114751783085)) (node (lf 103367511432038939215151126) (lf 138004548419692) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3162411) (lf 114361021415504) (lf 3162411) (lf 3162411))) (node (node (lf 99516071190675) (lf 6715398552731947221016) (lf 99516071190675) (lf 99516071190675)) (node (lf 516139) (lf 105564793733166) (lf 516139) (lf 516139)) (node (lf 15101321431) (lf 1062946278210371592) (lf 15101321431) (lf 15101321431)) (lf 3178857)) (node (node (lf 84122707067016) (lf 6641611578635998052380) (lf 84122707067016) (lf 84122707067016)) (node (lf 565315) (lf 109964048269376) (lf 565315) (lf 565315)) (node (lf 15906726091) (lf 90170020102166) (lf 15906726091) (lf 15906726091)) (lf 10469531676)))) (node (node (node (node (lf 1335431) (lf 98961147322420) (lf 1335431) (lf 1335431)) (node (lf 10551960982613777399830) (lf 9371765730346996776988) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8412670170696942895236) (lf 139651399532616) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1957999) (lf 82471157432342) (lf 1957999) (lf 1957999))) (node (node (lf 84122371432581) (lf 684626313297985552) (lf 84122371432581) (lf 84122371432581)) (node (lf 11068532865973856059428) (lf 963857187447865374) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 6510223433) (lf 138000521674774) (lf 6510223433) (lf 6510223433)) (node (lf 3293443) (lf 15972860014) (lf 3293443) (lf 3293443))) (node (node (lf 9346855575561) (lf 123154966773776) (lf 9346855575561) (lf 9346855575561)) (node (lf 8929043885775664726162) (lf 7896017206044386557996) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 12691792317210304249880) (lf 10402725976) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3473729) (lf 1062958370959196230) (lf 3473729) (lf 3473729))) (node (node (lf 7822230220957885309060) (lf 864774696439644184) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 4362575925) (lf 819754093328646196) (lf 4362575925) (lf 4362575925)) (node (lf 1990885) (lf 90169349013516) (lf 1990885) (lf 1990885)) (lf 3449251))) (node (node (node (lf 2483200005) (lf 12885450816) (lf 2483200005) (lf 2483200005)) (node (lf 29140078370853) (lf 7896161312436369653788) (lf 29140078370853) (lf 29140078370853)) (node (lf 57729259987013) (lf 123159530176596) (lf 57729259987013) (lf 57729259987013)) (node (lf 1657385143260479568) (lf 114360350015526) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 13624270987) (lf 6715326490739862650896) (lf 13624270987) (lf 13624270987)) (node (lf 6936768500368374268044) (lf 963864884028997672) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14295916691) (lf 720923) (lf 14295916691) (lf 14295916691)) (node (lf 3408145) (lf 882802295128490022) (lf 3408145) (lf 3408145))) (node (node (lf 114910844559497) (lf 6641539518842936737816) (lf 114910844559497) (lf 114910844559497)) (node (lf 65424633258023) (lf 954857684640301100) (lf 65424633258023) (lf 65424633258023)) (node (lf 1826971) (lf 7674512142180183867400) (lf 1826971) (lf 1826971)) (lf 3391821)) (node (node (lf 118208171548823) (lf 139648178307096) (lf 118208171548823) (lf 118208171548823)) (node (lf 1564735) (lf 123157382692916) (lf 1564735) (lf 1564735)) (node (lf 7315693637) (lf 108861181181966) (lf 7315693637) (lf 7315693637)) (lf 3539327))) (node (node (node (lf 2617319431) (lf 622659) (lf 2617319431) (lf 2617319431)) (node (lf 30239724199943) (lf 7822194193255813709854) (lf 30239724199943) (lf 30239724199943)) (node (lf 57729796874249) (lf 1130512367248523272) (lf 57729796874249) (lf 57729796874249)) (node (lf 69826975162455) (lf 114362363281476) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 95118293049483) (lf 7084333429808762830864) (lf 95118293049483) (lf 95118293049483)) (node (lf 97318524477583) (lf 12885426216) (lf 97318524477583) (lf 97318524477583)) (node (lf 990909030104334484) (lf 137999716089892) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3490079) (lf 107763951403076) (lf 3490079) (lf 3490079))) (node (node (lf 1220629) (lf 1143997876691861528) (lf 1220629) (lf 1220629)) (node (lf 12953510041) (lf 810743595539005486) (lf 12953510041) (lf 12953510041)) (node (lf 761885) (lf 738665111585325064) (lf 761885) (lf 761885)) (lf 3408225)) (node (node (lf 1253401) (lf 864776894657396764) (lf 1253401) (lf 1253401)) (node (lf 12819226783) (lf 1008906378532192310) (lf 12819226783) (lf 12819226783)) (node (lf 7986798631) (lf 11812372500) (lf 7986798631) (lf 7986798631)) (lf 10939990040))) (node (node (node (lf 13355901063) (lf 15033983072) (lf 13355901063) (lf 13355901063)) (node (lf 1333088032240467976) (lf 8264952079822667284510) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 42336231399437) (lf 85221547114508) (lf 42336231399437) (lf 42336231399437)) (node (lf 1720444884026638398) (lf 129756331606096) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 9961376916589078724614) (lf 8264961079325340647440) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 864788446912544912) (lf 15033172008) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 122060220809366) (lf 1130512371275055172) (lf 122060220809366) (lf 122060220809366)) (node (lf 3457325) (lf 129754184122472) (lf 3457325) (lf 3457325))) (node (node (lf 117110136283283) (lf 7822203197156533583896) (lf 117110136283283) (lf 117110136283283)) (node (lf 1564861) (lf 900815588086579246) (lf 1564861) (lf 1564861)) (node (lf 14967038111) (lf 8707745983091911983112) (lf 14967038111) (lf 14967038111)) (lf 3342697)) (node (node (lf 1286299) (lf 95667980976156) (lf 1286299) (lf 1286299)) (node (lf 1614019) (lf 1008911876090331200) (lf 1614019) (lf 1614019)) (node (lf 15772246187) (lf 108861718052886) (lf 15772246187) (lf 15772246187)) (lf 89620801486878))))) (node (node (node (node (node (lf 286727) (lf 963857187447791646) (lf 286727) (lf 286727)) (node (lf 10478164998020038606868) (lf 810733699934355484) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 46734412161093) (lf 139650862661696) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315742765) (lf 130851950936086) (lf 7315742765) (lf 7315742765))) (node (node (lf 40133315338247) (lf 1144030862041055299) (lf 40133315338247) (lf 40133315338247)) (node (lf 90068884478223274941366282) (lf 8264961087021922041886) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 59928551661581) (lf 16845537300) (lf 59928551661581) (lf 59928551661581)) (node (lf 2089153) (lf 15838576728) (lf 2089153) (lf 2089153))) (node (node (lf 96216999387271) (lf 8265006115321614434320) (lf 96216999387271) (lf 96216999387271)) (node (lf 105564995944592) (lf 1008923970718318632) (lf 105564995944592) (lf 105564995944592)) (node (lf 48934106603545) (lf 1130533261996294212) (lf 48934106603545) (lf 48934106603545)) (node (lf 3424565) (lf 936856480538820676) (lf 3424565) (lf 3424565))) (node (node (lf 117108257235077) (lf 810731500911099928) (lf 117108257235077) (lf 117108257235077)) (node (lf 1564851) (lf 1008901980485681198) (lf 1564851) (lf 1564851)) (node (lf 12986944728738600517712) (lf 936823495189987336) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3457393))) (node (node (node (lf 1335443) (lf 1144013269854871604) (lf 1335443) (lf 1335443)) (node (lf 999903581552459926) (lf 9371810766343270563868) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 127008023060679) (lf 14227767372) (lf 127008023060679) (lf 127008023060679)) (node (lf 140203773485231) (lf 107763145932836) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 7379382255801213173892) (lf 5829873768000938803216) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 97318390292621) (lf 123155906297886) (lf 97318390292621) (lf 97318390292621)) (node (lf 15034097864) (lf 16845668388) (lf 15034097864) (lf 15034097864)) (node (lf 3482023) (lf 8707610890496253411364) (lf 3482023) (lf 3482023))) (node (node (lf 1225023080250851336) (lf 702645107438092312) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 64324987297813) (lf 7822239236948668891180) (lf 64324987297813) (lf 64324987297813)) (node (lf 778267) (lf 138004547862632) (lf 778267) (lf 778267)) (node (lf 3195205) (lf 114356994637904) (lf 3195205) (lf 3195205))) (node (node (lf 47830836387863) (lf 9371810764144247308312) (lf 47830836387863) (lf 47830836387863)) (node (lf 4094074909) (lf 105565196386356) (lf 4094074909) (lf 4094074909)) (node (lf 1892547) (lf 130851279847436) (lf 1892547) (lf 1892547)) (lf 3416479))) (node (node (node (lf 11074084997) (lf 1144019866924638272) (lf 11074084997) (lf 11074084997)) (node (lf 88255274414894044026257412) (lf 819741997224230942) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 57730333745223) (lf 8265105231896812109908) (lf 57730333745223) (lf 57730333745223)) (node (lf 7852679219) (lf 11141038118) (lf 7852679219) (lf 7852679219))) (node (node (lf 15944059559941) (lf 7822131135164449013776) (lf 15944059559941) (lf 15944059559941)) (node (lf 8707709976289488437388) (lf 900818886352863272) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 64327135158293) (lf 16846258284) (lf 64327135158293) (lf 64327135158293)) (node (lf 3277079) (lf 1062946280223637542) (lf 3277079) (lf 3277079))) (node (node (lf 936845489248239752) (lf 7895918115857467949080) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 11437512780695877238806) (lf 117659287601196) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 9224371956932425629850) (lf 11812274184) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3490135)) (node (node (lf 118209782145171) (lf 711654505716105244) (lf 118209782145171) (lf 118209782145171)) (node (lf 4228309039) (lf 9371954894725486215220) (lf 4228309039) (lf 4228309039)) (node (lf 15906676901) (lf 130851414065166) (lf 15906676901) (lf 15906676901)) (lf 10939924496))) (node (node (node (lf 2617434119) (lf 117653516156995) (lf 2617434119) (lf 2617434119)) (node (lf 88859811120685952352403462) (lf 7084333437505344225310) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114912455598217) (lf 85221278810120) (lf 114912455598217) (lf 114912455598217)) (node (lf 13798700558169410289718) (lf 13154287684) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 702640716170477700) (lf 6715425569931664982032) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 131403384938639) (lf 13422362664) (lf 131403384938639) (lf 131403384938639)) (node (lf 1761367) (lf 137999850078246) (lf 1761367) (lf 1761367)) (node (lf 3309861) (lf 108863463030854) (lf 3309861) (lf 3309861))) (node (node (lf 46731190542357) (lf 774702703892070424) (lf 46731190542357) (lf 46731190542357)) (node (lf 1482905) (lf 819750794793762862) (lf 1482905) (lf 1482905)) (node (lf 1826911) (lf 8707610875103090622472) (lf 1826911) (lf 1826911)) (lf 3539297)) (node (node (lf 1261021641035644936) (lf 6641602571436743295004) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 175926223028284) (lf 139650191573046) (lf 175926223028284) (lf 175926223028284)) (node (lf 7047028777) (lf 9932963860) (lf 7047028777) (lf 7047028777)) (lf 963877532842246168)))) (node (node (node (node (lf 1106053) (lf 1335336) (lf 1106053) (lf 1106053)) (node (lf 846763051944411276) (lf 8264952078723155656732) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 125908377215173) (lf 9371909865326282195008) (lf 125908377215173) (lf 125908377215173)) (node (lf 7315693613) (lf 747680009300525078) (lf 7315693613) (lf 7315693613))) (node (node (lf 79791760605864921497911300) (lf 5829855753602429288464) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11745452171) (lf 7896071241543333707806) (lf 11745452171) (lf 11745452171)) (node (lf 100344827939107644646129676) (lf 1130512368053829652) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 3162371) (lf 15838576744) (lf 3162371) (lf 3162371))) (node (node (lf 6420178585566483398790) (lf 7822320286348798918672) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 7717969971) (lf 7822203208151649861676) (lf 7717969971) (lf 7717969971)) (node (lf 53332287332425) (lf 138001997561926) (lf 53332287332425) (lf 53332287332425)) (node (lf 3391803) (lf 107760059088964) (lf 3391803) (lf 3391803))) (node (node (lf 117110136348821) (lf 9371756720948718764056) (lf 117110136348821) (lf 117110136348821)) (node (lf 1466539) (lf 123156980039726) (lf 1466539) (lf 1466539)) (node (lf 1585320401323098192) (lf 1071931485487562760) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3277173))) (node (node (node (lf 872488965) (lf 13087719478) (lf 872488965) (lf 872488965)) (node (lf 319523) (lf 963856087936237596) (lf 319523) (lf 319523)) (node (lf 963880284776317062) (lf 963886874261880908) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 131407344877742) (lf 11006705700) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 900803498022609028) (lf 702640711807500304) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 97318390243469) (lf 8265105202209998159902) (lf 97318390243469) (lf 97318390243469)) (node (lf 123159329702032) (lf 2056368) (lf 123159329702032) (lf 123159329702032)) (node (lf 3211529) (lf 7305793448880598712356) (lf 3211529) (lf 3211529))) (node (node (lf 114908697059469) (lf 7084252369413516525592) (lf 114908697059469) (lf 114908697059469)) (node (lf 12148170901) (lf 864785691555921964) (lf 12148170901) (lf 12148170901)) (node (lf 1810643) (lf 138004682145902) (lf 1810643) (lf 1810643)) (node (lf 3162439) (lf 130849266532440) (lf 3162439) (lf 3162439))) (node (node (lf 47832447049751) (lf 954846689524023320) (lf 47832447049751) (lf 47832447049751)) (node (lf 499741) (lf 900818886621462580) (lf 499741) (lf 499741)) (node (lf 1925283) (lf 936825694213242892) (lf 1925283) (lf 1925283)) (lf 3539325))) (node (node (node (lf 13221601413) (lf 13423370312) (lf 13221601413) (lf 13221601413)) (node (lf 1026919682631049378) (lf 10603528222) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 57729796874309) (lf 1130484879457419272) (lf 57729796874309) (lf 57729796874309)) (node (lf 7852679221) (lf 1441880) (lf 7852679221) (lf 7852679221))) (node (node (lf 24740957888517) (lf 6420241635954756255760) (lf 24740957888517) (lf 24740957888517)) (node (lf 11142328850567594852390) (lf 1008905279020367912) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 64327135043605) (lf 1269878) (lf 64327135043605) (lf 64327135043605)) (node (lf 3440925) (lf 936839989877669926) (lf 3440925) (lf 3440925))) (node (node (lf 10134659219) (lf 819738698689347608) (lf 10134659219) (lf 10134659219)) (node (lf 12819292327) (lf 8265096202707324796972) (lf 12819292327) (lf 12819292327)) (node (lf 794717) (lf 9127526408) (lf 794717) (lf 794717)) (lf 3293529)) (node (node (lf 118209782145159) (lf 6715326497336932417564) (lf 118209782145159) (lf 118209782145159)) (node (lf 8523341871) (lf 8265006136212335362102) (lf 8523341871) (lf 8523341871)) (node (lf 7986815079) (lf 936845489046421518) (lf 7986815079) (lf 7986815079)) (lf 963877532305375248))) (node (node (node (lf 10134560903) (lf 139646433067075) (lf 10134560903) (lf 10134560903)) (node (lf 1035923583015338118) (lf 7895990176750040891422) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 114362699792520) (lf 137997837041672) (lf 114362699792520) (lf 114362699792520)) (node (lf 208914994790460) (lf 13288407110) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 774704907479523460) (lf 7822230214356251344912) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 8781505959783715651726) (lf 622632) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 65426915254295) (lf 138002669371472) (lf 65426915254295) (lf 65426915254295)) (node (lf 3260711) (lf 114361021300816) (lf 3260711) (lf 3260711))) (node (node (lf 83418980732527781374738436) (lf 8264916047727113371672) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 499763) (lf 8264961095818015064110) (lf 499763) (lf 499763)) (node (lf 8523604055) (lf 936845488643768328) (lf 8523604055) (lf 8523604055)) (lf 3260771)) (node (node (lf 10268893333) (lf 7822194192156302082076) (lf 10268893333) (lf 10268893333)) (node (lf 21475369022) (lf 8265105215404137693238) (lf 21475369022) (lf 21475369022)) (node (lf 7315742763) (lf 9933078548) (lf 7315742763) (lf 7315742763)) (lf 900827138327379996)))) (node (node (node (node (lf 1597573) (lf 11678277678) (lf 1597573) (lf 1597573)) (node (lf 8117414155484147122316) (lf 100066027552796) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1026937276696404162) (lf 1144024264971223112) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 130307833233580) (lf 891795196571336726) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 84122371432583) (lf 6715299469142098378768) (lf 84122371432583) (lf 84122371432583)) (node (lf 59926403964941) (lf 109961766567966) (lf 59926403964941) (lf 59926403964941)) (node (lf 6510223437) (lf 137998642348052) (lf 6510223437) (lf 6510223437)) (node (lf 3227907) (lf 130857722298476) (lf 3227907) (lf 3227907))) (node (node (lf 783713206245908614) (lf 1143993478645645328) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 16308936883) (lf 7084360466799689891884) (lf 16308936883) (lf 16308936883)) (node (lf 12691792317210438565960) (lf 114359611883600) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3375425) (lf 108858631192646) (lf 3375425) (lf 3375425))) (node (node (lf 7822230220957885309074) (lf 100065759117336) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 2056347) (lf 9371900848231422787630) (lf 2056347) (lf 2056347)) (node (lf 106994141370981130044981282) (lf 78074720927756) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3277175))) (node (node (node (lf 1409392645) (lf 105558217089088) (lf 1409392645) (lf 1409392645)) (node (lf 1368227) (lf 117658213859356) (lf 1368227) (lf 1368227)) (node (lf 1646665) (lf 1144031961552699468) (lf 1646665) (lf 1646665)) (node (lf 7449976913) (lf 11812519974) (lf 7449976913) (lf 7449976913))) (node (node (lf 9597722763) (lf 711647908646338576) (lf 9597722763) (lf 9597722763)) (node (lf 130304007577741) (lf 864785690750451752) (lf 130304007577741) (lf 130304007577741)) (node (lf 5839151123) (lf 16845946950) (lf 5839151123) (lf 5839151123)) (node (lf 3244301) (lf 90166933520420) (lf 3244301) (lf 3244301))) (node (node (lf 97316510998665) (lf 9371648634557661675544) (lf 97316510998665) (lf 97316510998665)) (node (lf 12148056213) (lf 9371810775139363586092) (lf 12148056213) (lf 12148056213)) (node (lf 1827027) (lf 78074452492296) (lf 1827027) (lf 1827027)) (lf 3293511)) (node (node (lf 118207768879251) (lf 116558433779736) (lf 118207768879251) (lf 118207768879251)) (node (lf 12685058205) (lf 1144013269854945332) (lf 12685058205) (lf 12685058205)) (node (lf 7047258181) (lf 91268994875406) (lf 7047258181) (lf 7047258181)) (lf 3441023))) (node (node (node (lf 1105927) (lf 1144024264971190339) (lf 1105927) (lf 1105927)) (node (lf 1368103) (lf 6715389548831227346974) (lf 1368103) (lf 1368103)) (node (lf 57729259970569) (lf 1130494775062216712) (lf 57729259970569) (lf 57729259970569)) (node (lf 13724904574675183108148) (lf 1441908) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 81000834017446539126980612) (lf 94567664025616) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318524510375) (lf 1008906378532012072) (lf 97318524510375) (lf 97318524510375)) (node (lf 117112149942421) (lf 891802896575283236) (lf 117112149942421) (lf 117112149942421)) (node (lf 3359007) (lf 91267250585638) (lf 3359007) (lf 3359007))) (node (node (lf 14161207443) (lf 954846689523728408) (lf 14161207443) (lf 14161207443)) (node (lf 12953510069) (lf 9371954890327439704108) (lf 12953510069) (lf 12953510069)) (node (lf 6241820701) (lf 9127755784) (lf 6241820701) (lf 6241820701)) (lf 3539291)) (node (node (lf 7896026202252887867526) (lf 8264852999531353325596) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12819292335) (lf 12214435894) (lf 12819292335) (lf 12819292335)) (node (lf 7449927751) (lf 7674521155976508391444) (lf 7449927751) (lf 7449927751)) (lf 900827138058944536))) (node (node (node (lf 11208351879) (lf 14362894422) (lf 11208351879) (lf 11208351879)) (node (lf 57727112241189) (lf 810734799445983262) (lf 57727112241189) (lf 57727112241189)) (node (lf 15772246155) (lf 10403020812) (lf 15772246155) (lf 15772246155)) (node (lf 2089087) (lf 13288521798) (lf 2089087) (lf 2089087))) (node (node (lf 25840603766799) (lf 819734302119346192) (lf 25840603766799) (lf 25840603766799)) (node (lf 97318524526737) (lf 139646433067048) (lf 97318524526737) (lf 97318524526737)) (node (lf 118211661586583) (lf 138004682637422) (lf 118211661586583) (lf 118211661586583)) (node (lf 3244331) (lf 11812012120) (lf 3244331) (lf 3244331))) (node (node (lf 117108257235091) (lf 7084333434206809341976) (lf 117108257235091) (lf 117108257235091)) (node (lf 516123) (lf 7822284274044454305838) (lf 516123) (lf 516123)) (node (lf 17114603743) (lf 7674728314962298044424) (lf 17114603743) (lf 17114603743)) (lf 3211625)) (node (node (lf 237595) (lf 6715398554930970476572) (lf 237595) (lf 237595)) (node (lf 581699) (lf 12885524544) (lf 581699) (lf 581699)) (node (lf 15906726059) (lf 91269531746326) (lf 15906726059) (lf 15906726059)) (lf 13087506460)))) (node (node (node (node (lf 1597575) (lf 12080144436) (lf 1597575) (lf 1597575)) (node (lf 10551960982613777399822) (lf 864776895462899740) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1026937276495052932) (lf 7896161336625625464904) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 8523735147) (lf 82471291781142) (lf 8523735147) (lf 8523735147))) (node (node (lf 110510650499205) (lf 83572547584016) (lf 110510650499205) (lf 110510650499205)) (node (lf 11068532857727317475340) (lf 1008893184392658974) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 53331750363153) (lf 1130511268676403222) (lf 53331750363153) (lf 53331750363153)) (node (lf 3326211) (lf 15972876398) (lf 3326211) (lf 3326211))) (node (node (lf 44531361898509) (lf 139647641436176) (lf 44531361898509) (lf 44531361898509)) (node (lf 1482805) (lf 8264952087519248678956) (lf 1482805) (lf 1482805)) (node (lf 778333) (lf 16845176920) (lf 778333) (lf 778333)) (node (lf 3506497) (lf 108859570847814) (lf 3506497) (lf 3506497))) (node (node (lf 1237015) (lf 105563317338136) (lf 1237015) (lf 1237015)) (node (lf 4362575917) (lf 100067638165556) (lf 4362575917) (lf 4362575917)) (node (lf 1876163) (lf 11812306956) (lf 1876163) (lf 1876163)) (lf 3187075))) (node (node (node (lf 4630683653) (lf 13087801408) (lf 4630683653) (lf 4630683653)) (node (lf 55528357437477) (lf 9371900838335818137628) (lf 55528357437477) (lf 55528357437477)) (node (lf 40136939708425) (lf 139652204838996) (lf 40136939708425) (lf 40136939708425)) (node (lf 202317522370664) (lf 11140792358) (lf 202317522370664) (lf 202317522370664))) (node (node (lf 13624500363) (lf 7084261372214724771856) (lf 13624500363) (lf 13624500363)) (node (lf 8707709976289488486564) (lf 1008900880973791272) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 16309215443) (lf 1269848) (lf 16309215443) (lf 16309215443)) (node (lf 3457297) (lf 891809494383247398) (lf 3457297) (lf 3457297))) (node (node (lf 792713258540826760) (lf 7084261376612771282968) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 65424633159703) (lf 963864884029259820) (lf 65424633159703) (lf 65424633159703)) (node (lf 1728715) (lf 82472499068936) (lf 1728715) (lf 1728715)) (lf 3457357)) (node (node (lf 100615582834823) (lf 8265096191712208519192) (lf 100615582834823) (lf 100615582834823)) (node (lf 4362592311) (lf 139650057355316) (lf 4362592311) (lf 4362592311)) (node (lf 7852564549) (lf 114358739402766) (lf 7852564549) (lf 7852564549)) (lf 878285499884830736))) (node (node (node (lf 4764803079) (lf 1597516) (lf 4764803079) (lf 4764803079)) (node (lf 56628540203047) (lf 7895981169550786134046) (lf 56628540203047) (lf 56628540203047)) (node (lf 57730333745161) (lf 936833943771676680) (lf 57730333745161) (lf 57730333745161)) (node (lf 69826975162423) (lf 13154058308) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 86321394720901) (lf 783705505100316688) (lf 86321394720901) (lf 86321394720901)) (node (lf 131403519221927) (lf 954868679756480552) (lf 131403519221927) (lf 131403519221927)) (node (lf 120960574963860) (lf 137999716106276) (lf 120960574963860) (lf 120960574963860)) (node (lf 3522847) (lf 107763951534148) (lf 3522847) (lf 3522847))) (node (node (lf 15944596496403) (lf 6420241640352802766872) (lf 15944596496403) (lf 15944596496403)) (node (lf 1581239) (lf 98967723868206) (lf 1581239) (lf 1581239)) (node (lf 15101305045) (lf 8707601867903835865096) (lf 15101305045) (lf 15101305045)) (lf 3440993)) (node (node (lf 13745439023113) (lf 900805692213231644) (lf 13745439023113) (lf 13745439023113)) (node (lf 17114325167) (lf 1144014369366573110) (lf 17114325167) (lf 17114325167)) (node (lf 6912794663) (lf 107762072190996) (lf 6912794663) (lf 6912794663)) (lf 10201096216))) (node (node (node (lf 13356032135) (lf 17046986878) (lf 13356032135) (lf 13356032135)) (node (lf 1400875) (lf 9371756724247253647390) (lf 1400875) (lf 1400875)) (node (lf 59928551710733) (lf 137998105247756) (lf 59928551710733) (lf 59928551710733)) (node (lf 14093884494345342271550) (lf 130855843250256) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 9961448974183116652550) (lf 9371765723749927010320) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 105564995961004) (lf 17046683688) (lf 105564995961004) (lf 105564995961004)) (node (lf 118211594469526) (lf 1130517868833275972) (lf 118211594469526) (lf 118211594469526)) (node (lf 3359023) (lf 130853695766632) (lf 3359023) (lf 3359023))) (node (node (lf 86321931657349) (lf 7895990173451506008088) (lf 86321931657349) (lf 86321931657349)) (node (lf 1548467) (lf 109962840309806) (lf 1548467) (lf 1548467)) (node (lf 17114587295) (lf 7674737322161552801800) (lf 17114587295) (lf 17114587295)) (lf 3359083)) (node (node (lf 1302683) (lf 8264925057125391384604) (lf 1302683) (lf 1302683)) (node (lf 1630403) (lf 1144019866924712000) (lf 1630403) (lf 1630403)) (node (lf 9224444023324234301610) (lf 114359276273686) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 86866519416862))))) (node (node (node (node (node (lf 548871) (lf 1144001175226966046) (lf 548871) (lf 548871)) (node (lf 10478164998020038606860) (lf 98966515908636) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 97926090784102505085681668) (lf 7896161332227578953792) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 893005) (lf 10067279894) (lf 893005) (lf 893005))) (node (node (lf 13745036271621) (lf 1144031961552699459) (lf 13745036271621) (lf 13745036271621)) (node (lf 11745468587) (lf 9371765731446508404766) (lf 11745468587) (lf 11745468587)) (node (lf 100344827939109294114947140) (lf 1130493676355878932) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 17114603713) (lf 15972810840) (lf 17114603713) (lf 17114603713))) (node (node (lf 96217938927759) (lf 9371810759746200797200) (lf 96217938927759) (lf 96217938927759)) (node (lf 1466419) (lf 1144031961552699432) (lf 1466419) (lf 1466419)) (node (lf 53332287348809) (lf 1130534361507938372) (lf 53332287348809) (lf 53332287348809)) (node (lf 3359031) (lf 936856481612562500) (lf 3359031) (lf 3359031))) (node (node (lf 117110136316053) (lf 98966247473176) (lf 117110136316053) (lf 117110136316053)) (node (lf 1564843) (lf 1144009971320061998) (lf 1564843) (lf 1564843)) (node (lf 1585320401457348696) (lf 936823496263729160) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3482023))) (node (node (node (lf 1597587) (lf 878307492667850806) (lf 1597587) (lf 1597587)) (node (lf 999903581552459918) (lf 109961632350236) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 118210990497927) (lf 14362001484) (lf 118210990497927) (lf 118210990497927)) (node (lf 140203773452463) (lf 108862657576996) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 900799099506311300) (lf 6641530507245635469328) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 130304007577771) (lf 139648580960286) (lf 130304007577771) (lf 130304007577771)) (node (lf 123159329702032) (lf 16845684774) (lf 123159329702032) (lf 123159329702032)) (node (lf 3514795) (lf 747687705881919524) (lf 3514795) (lf 3514795))) (node (node (lf 1225023080250834952) (lf 6420169582758764707864) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 11363464594523139899412) (lf 7896026213243641315372) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 680011) (lf 16845275240) (lf 680011) (lf 680011)) (node (lf 3227973) (lf 114356994768976) (lf 3227973) (lf 3227973))) (node (node (lf 47832447000599) (lf 109961363914776) (lf 47832447000599) (lf 47832447000599)) (node (lf 499765) (lf 7896071253637961613364) (lf 499765) (lf 499765)) (node (lf 1892515) (lf 9396207628) (lf 1892515) (lf 1892515)) (lf 3441021))) (node (node (node (lf 13221568645) (lf 109964249628744) (lf 13221568645) (lf 13221568645)) (node (lf 99517413499013) (lf 864777994169024542) (lf 99517413499013) (lf 99517413499013)) (node (lf 48933166964745) (lf 9371909876321398472788) (lf 48933166964745) (lf 48933166964745)) (node (lf 7718199347) (lf 13154779204) (lf 7718199347) (lf 7718199347))) (node (node (lf 24740957921293) (lf 9371657637358869921808) (lf 24740957921293) (lf 24740957921293)) (node (lf 1433647) (lf 12080021544) (lf 1433647) (lf 1433647)) (node (lf 64327403610181) (lf 16846274670) (lf 64327403610181) (lf 64327403610181)) (node (lf 3424537) (lf 1071953479478394918) (lf 3424537) (lf 3424537))) (node (node (lf 1204243) (lf 9371657641756916432920) (lf 1204243) (lf 1204243)) (node (lf 11437512784544503480342) (lf 123156845821996) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1810525) (lf 107761266884616) (lf 1810525) (lf 1810525)) (lf 3178841)) (node (node (lf 100615985488007) (lf 6346391615862070296604) (lf 100615985488007) (lf 100615985488007)) (node (lf 4228309023) (lf 864791189114060854) (lf 4228309023) (lf 4228309023)) (node (lf 15369543845) (lf 9530425358) (lf 15369543845) (lf 15369543845)) (lf 9664225296))) (node (node (node (lf 4764917767) (lf 117660831105100) (lf 4764917767) (lf 4764917767)) (node (lf 100617059360903) (lf 783713201681711134) (lf 100617059360903) (lf 100617059360903)) (node (lf 114362699792580) (lf 137997836943368) (lf 114362699792580) (lf 114362699792580)) (node (lf 2089211) (lf 13154304068) (lf 2089211) (lf 2089211))) (node (node (lf 774698310208405636) (lf 7084360451406527102992) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 7010555477762724118670) (lf 954873077803057192) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 48934106587159) (lf 137999850307622) (lf 48934106587159) (lf 48934106587159)) (node (lf 3326245) (lf 108863463161926) (lf 3326245) (lf 3326245))) (node (node (lf 46732801155093) (lf 94568200896536) (lf 46732801155093) (lf 46732801155093)) (node (lf 1581209) (lf 100067235512366) (lf 1581209) (lf 1581209)) (node (lf 6510338135) (lf 747672312719130632) (lf 6510338135) (lf 6510338135)) (lf 3162467)) (node (node (lf 1261056275853262868) (lf 6715389547731715719196) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 175926223028284) (lf 7896161326730020814902) (lf 175926223028284) (lf 175926223028284)) (node (lf 13282128667113555558440) (lf 129752305074196) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 1143997876692082712)))) (node (node (node (node (lf 1138821) (lf 107213927055404) (lf 1138821) (lf 1138821)) (node (lf 990878240020267148) (lf 9371756723147742019612) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 117111478853765) (lf 13422395464) (lf 117111478853765) (lf 117111478853765)) (node (lf 7315497005) (lf 936845489583292438) (lf 7315497005) (lf 7315497005))) (node (node (lf 79791760605869319544422404) (lf 684626310882066448) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 15772016811) (lf 8265006123018195828766) (lf 15772016811) (lf 15772016811)) (node (lf 100344827939109294114897932) (lf 1130517865612050452) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 3187075) (lf 15972810856) (lf 3187075) (lf 3187075))) (node (node (lf 711647915559436422) (lf 9664299024) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 92487031301390908245950482) (lf 8264925065921484406828) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 53332287332377) (lf 138001997692998) (lf 53332287332377) (lf 53332287332377)) (node (lf 3473723) (lf 1062957271447568452) (lf 3473723) (lf 3473723))) (node (node (lf 117110136283269) (lf 7084369463003828371480) (lf 117110136283269) (lf 117110136283269)) (node (lf 2056371) (lf 139649654702126) (lf 2056371) (lf 2056371)) (node (lf 15101321425) (lf 1062924286098735112) (lf 15101321425) (lf 15101321425)) (lf 3162487))) (node (node (node (lf 1409359877) (lf 963877534855512118) (lf 1409359877) (lf 1409359877)) (node (lf 352291) (lf 1008892084881031196) (lf 352291) (lf 352291)) (node (lf 1035937878814244998) (lf 1008922871206674508) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 139654017663150) (lf 130852890460196) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 1006739467) (lf 85771570872336) (lf 1006739467) (lf 1006739467)) (node (lf 130304007577765) (lf 9371909846634584522782) (lf 130304007577765) (lf 130304007577765)) (node (lf 123159329702032) (lf 13154607172) (lf 123159329702032) (lf 123159329702032)) (node (lf 3293449) (lf 882795693897973796) (lf 3293449) (lf 3293449))) (node (node (lf 97316511015049) (lf 702645109854011416) (lf 97316511015049) (lf 97316511015049)) (node (lf 99517816152213) (lf 105564659515436) (lf 99517816152213) (lf 99517816152213)) (node (lf 1810635) (lf 138004682162286) (lf 1810635) (lf 1810635)) (node (lf 3211591) (lf 7919796312) (lf 3211591) (lf 3211591))) (node (node (lf 47832446984199) (lf 963853888912982040) (lf 47832446984199) (lf 47832446984199)) (node (lf 12953559213) (lf 12080218164) (lf 12953559213) (lf 12953559213)) (node (lf 8929278100447367282850) (lf 81373390077966) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3359103))) (node (node (node (lf 11074183301) (lf 954873077803057187) (lf 11074183301) (lf 11074183301)) (node (lf 1026915284114751620) (lf 963857187447570462) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535120437257) (lf 10402988040) (lf 44535120437257) (lf 44535120437257)) (node (lf 7852564565) (lf 1441896) (lf 7852564565) (lf 7852564565))) (node (node (lf 42333143932933) (lf 6641602564839673528336) (lf 42333143932933) (lf 42333143932933)) (node (lf 11142328842320922066958) (lf 864791188308672552) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 102762089264516544363790356) (lf 2056310) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 3473693) (lf 91266445148198) (lf 3473693) (lf 3473693))) (node (node (lf 12013707411) (lf 900803493189976088) (lf 12013707411) (lf 12013707411)) (node (lf 12819292311) (lf 9371900847131911159852) (lf 12819292311) (lf 12819292311)) (node (lf 6510321693) (lf 9127657480) (lf 6510321693) (lf 6510321693)) (lf 3359067)) (node (node (lf 6715326495144419672198) (lf 7084261378811794538524) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 8523341855) (lf 9371810780636921724982) (lf 8523341855) (lf 8523341855)) (node (lf 7047274567) (lf 96766553423886) (lf 7047274567) (lf 7047274567)) (lf 711652308504789016))) (node (node (node (lf 11208302727) (lf 139651063988300) (lf 11208302727) (lf 11208302727)) (node (lf 1035927981061849222) (lf 8264925058224903012382) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 114362699776136) (lf 137997837058056) (lf 114362699776136) (lf 114362699776136)) (node (lf 208914994659388) (lf 129755660517446) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 1171471) (lf 8264952072126085890064) (lf 1171471) (lf 1171471)) (node (lf 8781505959783715618958) (lf 116553870311464) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 65426781003799) (lf 16845766744) (lf 65426781003799) (lf 65426781003799)) (node (lf 3309863) (lf 1062963873080770640) (lf 3309863) (lf 3309863))) (node (node (lf 83418980840614172431630340) (lf 9371720692151699734552) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 499755) (lf 9371765740242601426990) (lf 499755) (lf 499755)) (node (lf 6376054815) (lf 96766150770696) (lf 6376054815) (lf 6376054815)) (lf 3309923)) (node (node (lf 10268893321) (lf 7895981168451274506268) (lf 10268893321) (lf 10268893321)) (node (lf 21475369020) (lf 9371909859828724056118) (lf 21475369020) (lf 21475369020)) (node (lf 13355938164705535279146) (lf 936830092259754004) (lf 13355938164705535279146) (lf 13355938164705535279146)) (lf 107212853313564)))) (node (node (node (node (lf 1138823) (lf 13087653934) (lf 1138823) (lf 1138823)) (node (lf 1302559) (lf 7822239228152575868956) (lf 1302559) (lf 1302559)) (node (lf 954873085387358340) (lf 117661166649416) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 15906717868) (lf 891795197376643094) (lf 15906717868) (lf 15906717868))) (node (node (lf 110510650499207) (lf 7084234350616960499728) (lf 110510650499207) (lf 110510650499207)) (node (lf 59926403915789) (lf 10603823134) (lf 59926403915789) (lf 59926403915789)) (node (lf 53331750395921) (lf 10403102742) (lf 53331750395921) (lf 53331750395921)) (node (lf 3260675) (lf 15838642284) (lf 3260675) (lf 3260675))) (node (node (lf 783713206178758790) (lf 116557896908816) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 12282388627) (lf 810742496027377708) (lf 12282388627) (lf 12282388627)) (node (lf 12691760790363645214744) (lf 138002668650576) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3408193) (lf 1062958370959065158) (lf 3408193) (lf 3408193))) (node (node (lf 7822230218758660702340) (lf 8264961083723387158552) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9224227824150015983770) (lf 9371909855430677545006) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1892581) (lf 792711609138135052) (lf 1892581) (lf 1892581)) (lf 3309943))) (node (node (node (lf 2483134469) (lf 107215269232704) (lf 2483134469) (lf 2483134469)) (node (lf 1400995) (lf 123155772080156) (lf 1400995) (lf 1400995)) (node (lf 44535120453701) (lf 1144037459110920268) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449944145) (lf 107763280150566) (lf 7449944145) (lf 7449944145))) (node (node (lf 13624254603) (lf 6346391609265000529936) (lf 13624254603) (lf 13624254603)) (node (lf 130304812884133) (lf 94563100622888) (lf 130304812884133) (lf 130304812884133)) (node (lf 14430150867) (lf 13959913552) (lf 14430150867) (lf 14430150867)) (node (lf 3162383) (lf 1062939679261524004) (lf 3162383) (lf 3162383))) (node (node (lf 114908697043081) (lf 6346391613663047041048) (lf 114908697043081) (lf 114908697043081)) (node (lf 846776247694688404) (lf 109962706092076) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1827019) (lf 792711608869699592) (lf 1827019) (lf 1827019)) (lf 3244363)) (node (node (lf 87421443301511) (lf 117657945423896) (lf 87421443301511) (lf 87421443301511)) (node (lf 12684992669) (lf 116560312827956) (lf 12684992669) (lf 12684992669)) (node (lf 7047258149) (lf 11812323342) (lf 7047258149) (lf 7047258149)) (lf 3473791))) (node (node (node (lf 1006706695) (lf 622627) (lf 1006706695) (lf 1006706695)) (node (lf 30239724216359) (lf 774706002426953758) (lf 30239724216359) (lf 30239724216359)) (node (lf 57730333810761) (lf 138000521560072) (lf 57730333810761) (lf 57730333810761)) (node (lf 69826975260759) (lf 1441910) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 86321394720907) (lf 7822194185559232315408) (lf 86321394720907) (lf 86321394720907)) (node (lf 97318524510351) (lf 900825483422728232) (lf 97318524510351) (lf 97318524510351)) (node (lf 121510330671253) (lf 1130512369127571492) (lf 121510330671253) (lf 121510330671253)) (node (lf 3408159) (lf 8781713119864653971494) (lf 3408159) (lf 3408159))) (node (node (lf 14161436819) (lf 963853888912687128) (lf 14161436819) (lf 14161436819)) (node (lf 12282405017) (lf 6715425586424339398702) (lf 12282405017) (lf 12282405017)) (node (lf 761933) (lf 9127772168) (lf 761933) (lf 761933)) (lf 3318163)) (node (node (lf 7896026205551489900678) (lf 9371657643955939688476) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12819292319) (lf 954863182198439990) (lf 12819292319) (lf 12819292319)) (node (lf 7449927719) (lf 90169885884436) (lf 7449927719) (lf 7449927719)) (lf 83567984533528))) (node (node (node (lf 13355835527) (lf 15033720928) (lf 13355835527) (lf 13355835527)) (node (lf 57727112241161) (lf 98966650126366) (lf 57727112241161) (lf 57727112241161)) (node (lf 128656485138570) (lf 16845471756) (lf 128656485138570) (lf 128656485138570)) (node (lf 1720444884563640382) (lf 13959364688) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 25840603750411) (lf 100065222246416) (lf 25840603750411) (lf 25840603750411)) (node (lf 106114751783057) (lf 14227767336) (lf 106114751783057) (lf 106114751783057)) (node (lf 122060220809414) (lf 16845766772) (lf 122060220809414) (lf 122060220809414)) (node (lf 3309867) (lf 129754184122456) (lf 3309867) (lf 3309867))) (node (node (lf 99516339626131) (lf 783709903146827800) (lf 99516339626131) (lf 99516339626131)) (node (lf 417835) (lf 7896071250339426730030) (lf 417835) (lf 417835)) (node (lf 15101321375) (lf 882780299661443080) (lf 15101321375) (lf 15101321375)) (lf 3260777)) (node (node (lf 253979) (lf 7084333436405832597532) (lf 253979) (lf 253979)) (node (lf 614467) (lf 954868679756578880) (lf 614467) (lf 614467)) (node (lf 16040943819) (lf 11812388886) (lf 16040943819) (lf 16040943819)) (lf 1144021518205829148)))) (node (node (node (node (lf 1204363) (lf 963877534721294388) (lf 1204363) (lf 1204363)) (node (lf 105014031999119) (lf 105563585773596) (lf 105014031999119) (lf 105014031999119)) (node (lf 1630279) (lf 8265096218100487585864) (lf 1630279) (lf 1630279)) (node (lf 7449960495) (lf 82471291879446) (lf 7449960495) (lf 7449960495))) (node (node (lf 110511187370117) (lf 7822104113566684741648) (lf 110511187370117) (lf 110511187370117)) (node (lf 11068532865973856059404) (lf 1144001175227039774) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 5436416017) (lf 137998776565782) (lf 5436416017) (lf 5436416017)) (node (lf 3350935) (lf 966772) (lf 3350935) (lf 3350935))) (node (node (lf 44531361898505) (lf 9371900831738748370960) (lf 44531361898505) (lf 44531361898505)) (node (lf 29140480991253) (lf 9371756731943835041836) (lf 29140480991253) (lf 29140480991253)) (node (lf 761931) (lf 138004547862616) (lf 761931) (lf 761931)) (node (lf 3522881) (lf 108859570946118) (lf 3522881) (lf 3522881))) (node (node (lf 17044108140563) (lf 7822284261949826400280) (lf 17044108140563) (lf 17044108140563)) (node (lf 4362575901) (lf 8264961099116549947444) (lf 4362575901) (lf 4362575901)) (node (lf 1876131) (lf 107761535320076) (lf 1876131) (lf 1876131)) (lf 3219847))) (node (node (node (lf 4630814725) (lf 954868679756505152) (lf 4630814725) (lf 4630814725)) (node (lf 88255274414894044227608610) (lf 8265105201110486532124) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 48933703852103) (lf 123159664394326) (lf 48933703852103) (lf 48933703852103)) (node (lf 202317522370640) (lf 11140923430) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 7453250302387237781643) (lf 7379409277394614468624) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8707655931444491223180) (lf 900815587817930792) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14430134419) (lf 2056280) (lf 14430134419) (lf 14430134419)) (node (lf 3490065) (lf 936845490657034278) (lf 3490065) (lf 3490065))) (node (node (lf 936828446616682632) (lf 711652309108768792) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 11437260579116744491030) (lf 1008900880974053420) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 2056403) (lf 7674521149379438624776) (lf 2056403) (lf 2056403)) (lf 3490125)) (node (node (lf 118207768879239) (lf 9371900836136794882072) (lf 118207768879239) (lf 118207768879239)) (node (lf 4362592303) (lf 7896161325630509187124) (lf 4362592303) (lf 4362592303)) (node (lf 7852564517) (lf 9530179598) (lf 7852564517) (lf 7852564517)) (lf 878300893047848976))) (node (node (node (lf 1543626759) (lf 116553870311491) (lf 1543626759) (lf 1543626759)) (node (lf 56628003266567) (lf 8264916051025648255006) (lf 56628003266567) (lf 56628003266567)) (node (lf 114912455614661) (lf 1130517864806744072) (lf 114912455614661) (lf 114912455614661)) (node (lf 69826975031351) (lf 13154189380) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 95117487743109) (lf 95667175669776) (lf 95117487743109) (lf 95117487743109)) (node (lf 131403519221903) (lf 963875879145439272) (lf 131403519221903) (lf 131403519221903)) (node (lf 117112082825364) (lf 138000521805862) (lf 117112082825364) (lf 117112082825364)) (node (lf 3178789) (lf 1062957276011003972) (lf 3178789) (lf 3178789))) (node (node (lf 29139004465171) (lf 6641602569237720039448) (lf 29139004465171) (lf 29139004465171)) (node (lf 1499289) (lf 7896017207143898185774) (lf 1499289) (lf 1499289)) (node (lf 15101304989) (lf 738665113464373256) (lf 15101304989) (lf 15101304989)) (lf 3473761)) (node (node (lf 48929945346069) (lf 10469310492) (lf 48929945346069) (lf 48929945346069)) (node (lf 17114325151) (lf 116560447045686) (lf 17114325151) (lf 17114325151)) (node (lf 16040911047) (lf 108861583835156) (lf 16040911047) (lf 16040911047)) (lf 13087473688))) (node (node (node (lf 1122313) (lf 17046683715) (lf 1122313) (lf 1122313)) (node (lf 3154485291) (lf 7084369466302363254814) (lf 3154485291) (lf 3154485291)) (node (lf 59928820162629) (lf 137998105378828) (lf 59928820162629) (lf 59928820162629)) (node (lf 17114718399) (lf 13959594064) (lf 17114718399) (lf 17114718399))) (node (node (lf 87420906365067) (lf 864770298393133072) (lf 87420906365067) (lf 87420906365067)) (node (lf 97318457409680) (lf 963886874261880872) (lf 97318457409680) (lf 97318457409680)) (node (lf 122060220711062) (lf 107762542116932) (lf 122060220711062) (lf 122060220711062)) (node (lf 3457327) (lf 1071986465498316908) (lf 3457327) (lf 3457327))) (node (node (lf 99516339658901) (lf 9371729699350954491928) (lf 99516339658901) (lf 99516339658901)) (node (lf 1548459) (lf 11677564974) (lf 1548459) (lf 1548459)) (node (lf 1843297) (lf 891787498916200456) (lf 1843297) (lf 1843297)) (lf 3285391)) (node (node (lf 1269907) (lf 9371729701549977747484) (lf 1269907) (lf 1269907)) (node (lf 1663171) (lf 116561118134336) (lf 1663171) (lf 1663171)) (node (lf 1941613) (lf 10067050518) (lf 1941613) (lf 1941613)) (lf 10940039198))))) (node (node (node (node (node (lf 548875) (lf 109955995164712) (lf 548875) (lf 548875)) (node (lf 85837127663780156267462668) (lf 7822230220953321111580) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 97926681079912863791333380) (lf 8265096213702441074752) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 892973) (lf 10067296278) (lf 892973) (lf 892973))) (node (node (lf 22541666230281) (lf 1144037459110920227) (lf 22541666230281) (lf 22541666230281)) (node (lf 11611234443) (lf 864777994974527518) (lf 11611234443) (lf 11611234443)) (node (lf 100344827885064449117683724) (lf 138000521658388) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1843393) (lf 950360) (lf 1843393) (lf 1843393))) (node (node (lf 96217938911371) (lf 900799095412162576) (lf 96217938911371) (lf 96217938911371)) (node (lf 3691421747) (lf 1144037459110920232) (lf 3691421747) (lf 3691421747)) (node (lf 53332287348761) (lf 138001863573572) (lf 53332287348761) (lf 53332287348761)) (node (lf 3424567) (lf 107759119564868) (lf 3424567) (lf 3424567))) (node (node (lf 99516339626117) (lf 7896017195049270280216) (lf 99516339626117) (lf 99516339626117)) (node (lf 1564827) (lf 116559910174766) (lf 1564827) (lf 1564827)) (node (lf 1585320401457348688) (lf 74773770731528) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3178869))) (node (node (node (lf 7158066364012550996100) (lf 100060658950198) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8191210140077751713934) (lf 10469605404) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 127007083520135) (lf 15033172044) (lf 127007083520135) (lf 127007083520135)) (node (lf 139654017663206) (lf 114360215797796) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 900803497552822404) (lf 6715317483540607893520) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 130303739125925) (lf 8265096195010743402526) (lf 130303739125925) (lf 130303739125925)) (node (lf 14027391120) (lf 1441819) (lf 14027391120) (lf 14027391120)) (node (lf 3547567) (lf 96768029949988) (lf 3547567) (lf 3547567))) (node (node (lf 79724190736521) (lf 6641530511643681980440) (lf 79724190736521) (lf 79724190736521)) (node (lf 11363716799950764785684) (lf 8264961094718503436332) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 12765570287955020955674) (lf 16845291624) (lf 12765570287955020955674) (lf 12765570287955020955674)) (node (lf 3260741) (lf 114357128986704) (lf 3260741) (lf 3260741))) (node (node (lf 47830836371475) (lf 7822320290746845429784) (lf 47830836371475) (lf 47830836371475)) (node (lf 4094009373) (lf 8265006135112823734324) (lf 4094009373) (lf 4094009373)) (node (lf 1990891) (lf 936845488912203788) (lf 1990891) (lf 1990891)) (lf 3473789))) (node (node (node (lf 10000375941) (lf 13423108168) (lf 10000375941) (lf 10000375941)) (node (lf 125906229502117) (lf 900806791724859422) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729259986953) (lf 9371954912317672259668) (lf 57729259986953) (lf 57729259986953)) (node (lf 16309182643) (lf 13288996934) (lf 16309182643) (lf 16309182643))) (node (node (lf 42333143965709) (lf 810727101253877776) (lf 42333143965709) (lf 42333143965709)) (node (lf 61026049777679) (lf 954862082686615592) (lf 61026049777679) (lf 61026049777679)) (node (lf 48933972254741) (lf 2056308) (lf 48933972254741) (lf 48933972254741)) (node (lf 3375389) (lf 891803991590617126) (lf 3375389) (lf 3375389))) (node (node (lf 1543675923) (lf 774702701744554008) (lf 1543675923) (lf 1543675923)) (node (lf 12282388647) (lf 139649520484396) (lf 12282388647) (lf 12282388647)) (node (lf 6510321749) (lf 108860778528776) (lf 6510321749) (lf 6510321749)) (lf 3211609)) (node (node (lf 118208171532423) (lf 6420178592157042720796) (lf 118208171532423) (lf 118208171532423)) (node (lf 8523341879) (lf 105565330604086) (lf 8523341879) (lf 8523341879)) (node (lf 1892455) (lf 882802293517877262) (lf 1892455) (lf 1892455)) (lf 13087408144))) (node (node (node (lf 4765048839) (lf 123156241842252) (lf 4765048839) (lf 4765048839)) (node (lf 819750800901554310) (lf 95668115193886) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 936859236700815496) (lf 1130533257969762312) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 2056435) (lf 114362497499206) (lf 2056435) (lf 2056435))) (node (node (lf 774704907479523466) (lf 810727102864588816) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 8781505959783715651750) (lf 963880277192015912) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 65426915254343) (lf 138001864065092) (lf 65426915254343) (lf 65426915254343)) (node (lf 3162407) (lf 1071965574777389126) (lf 3162407) (lf 3162407))) (node (node (lf 29139004465157) (lf 7822194189957278826520) (lf 29139004465157) (lf 29139004465157)) (node (lf 105565331554456) (lf 7822239238048180518958) (lf 105565331554456) (lf 105565331554456)) (node (lf 8523620447) (lf 882802293115224072) (lf 8523620447) (lf 8523620447)) (lf 3195235)) (node (node (lf 1261056275853262856) (lf 774704902915325980) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 175926223028284) (lf 8265096208204882935862) (lf 175926223028284) (lf 175926223028284)) (node (lf 1925227) (lf 130851816718356) (lf 1925227) (lf 1925227)) (lf 878296495806578716)))) (node (node (node (node (lf 1204357) (lf 11544059948) (lf 1204357) (lf 1204357)) (node (lf 990895282651873428) (lf 7084369465202851627036) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 125907571875973) (lf 954873077803089992) (lf 125907571875973) (lf 125907571875973)) (node (lf 15906717924) (lf 1062946279149895702) (lf 15906717924) (lf 15906717924))) (node (node (lf 79791760605869320014209030) (lf 6346364587667236257808) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 8633859947400709554314) (lf 9371810767442782191646) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1712209) (lf 137998642118676) (lf 1712209) (lf 1712209)) (node (lf 3195139) (lf 950376) (lf 3195139) (lf 3195139))) (node (node (lf 783705509597364358) (lf 954842291477512208) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 12282405043) (lf 9371729710346070769708) (lf 12282405043) (lf 12282405043)) (node (lf 48933972287513) (lf 1130534361642156102) (lf 48933972287513) (lf 48933972287513)) (node (lf 3506491) (lf 936857580050448454) (lf 3506491) (lf 3506491))) (node (node (lf 6641530511650192507012) (lf 7379517368183718068248) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1400987) (lf 7896161322331974303790) (lf 1400987) (lf 1400987)) (node (lf 15101305041) (lf 1071931485487693832) (lf 15101305041) (lf 15101305041)) (lf 3211639))) (node (node (node (lf 2483101701) (lf 105558217064483) (lf 2483101701) (lf 2483101701)) (node (lf 417827) (lf 1144000075715411996) (lf 417827) (lf 417827)) (node (lf 8486466154191170060422) (lf 1144030862041055308) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 139654017630382) (lf 11006804004) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 2885787659) (lf 7822122127965194256400) (lf 2885787659) (lf 2885787659)) (node (lf 103915728511117) (lf 9371954882630858309662) (lf 103915728511117) (lf 103915728511117)) (node (lf 1728595) (lf 16845930564) (lf 1728595) (lf 1728595)) (node (lf 3326217) (lf 891802892078989348) (lf 3326217) (lf 3326217))) (node (node (lf 114908697059465) (lf 85772107743256) (lf 114908697059465) (lf 114908697059465)) (node (lf 12685058213) (lf 7896071249239915102252) (lf 12685058213) (lf 12685058213)) (node (lf 2056413) (lf 76974940848136) (lf 2056413) (lf 2056413)) (node (lf 3227975) (lf 1071986461069115496) (lf 3227975) (lf 3227975))) (node (node (lf 84023517546404981246148614) (lf 1008889885857775640) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12953559197) (lf 963869282075770932) (lf 12953559197) (lf 12953559197)) (node (lf 1876069) (lf 82472901722126) (lf 1876069) (lf 1876069)) (lf 3383707))) (node (node (node (lf 13221666949) (lf 954873085252239432) (lf 13221666949) (lf 13221666949)) (node (lf 1026919682161262724) (lf 1008893184392364062) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 57730333745221) (lf 16845438984) (lf 57730333745221) (lf 57730333745221)) (node (lf 7852564533) (lf 15839133804) (lf 7852564533) (lf 7852564533))) (node (node (lf 42334217674757) (lf 7084324422609508073488) (lf 42334217674757) (lf 42334217674757)) (node (lf 11142328850567594852366) (lf 100060658843688) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 102762974726248130400632852) (lf 1130494776941264932) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3490077) (lf 91267384672294) (lf 3490077) (lf 3490077))) (node (node (lf 14161191059) (lf 83567984312344) (lf 14161191059) (lf 14161191059)) (node (lf 12282290327) (lf 8265105209906579554348) (lf 12282290327) (lf 12282290327)) (node (lf 6241820749) (lf 129751499767816) (lf 6241820749) (lf 6241820749)) (lf 3391835)) (node (node (lf 7895918115861830975622) (lf 711654508132024348) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12953575599) (lf 109963377180726) (lf 12953575599) (lf 12953575599)) (node (lf 7047274535) (lf 96766553554958) (lf 7047274535) (lf 7047274535)) (lf 774702703288090648))) (node (node (node (lf 13355786375) (lf 14227767363) (lf 13355786375) (lf 13355786375)) (node (lf 8486322024707295297670) (lf 9371729702649489375262) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7181279307) (lf 1130484879725854732) (lf 7181279307) (lf 7181279307)) (node (lf 208914457788476) (lf 130855172161606) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 17043571204107) (lf 9371756716550672252944) (lf 17043571204107) (lf 17043571204107)) (node (lf 8781505959233624260750) (lf 117653516156968) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 65426780905495) (lf 16845766760) (lf 65426780905495) (lf 65426780905495)) (node (lf 3457321) (lf 1071971072335528016) (lf 3457321) (lf 3457321))) (node (node (lf 86321931657363) (lf 6641611576436974796824) (lf 86321931657363) (lf 86321931657363)) (node (lf 516147) (lf 864786791067549742) (lf 516147) (lf 516147)) (node (lf 8523603999) (lf 96766150901768) (lf 8523603999) (lf 8523603999)) (lf 3342691)) (node (node (lf 10268876937) (lf 9371720694350722990108) (lf 10268876937) (lf 10268876937)) (node (lf 1581233) (lf 9371954895824997842998) (lf 1581233) (lf 1581233)) (node (lf 16040960235) (lf 936830093333495828) (lf 16040960235) (lf 16040960235)) (lf 10940022812)))) (node (node (node (node (lf 1204359) (lf 878307492533633076) (lf 1204359) (lf 1204359)) (node (lf 10551816850382935736334) (lf 8264961085922410414108) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1026930679425286276) (lf 123158724870216) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15906668716) (lf 936831191771381782) (lf 15906668716) (lf 15906668716))) (node (node (lf 110511187370119) (lf 7379382255796850196496) (lf 110511187370119) (lf 110511187370119)) (node (lf 11068316684945203691532) (lf 954849988058906654) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 5436448785) (lf 16845553686) (lf 5436448785) (lf 5436448785)) (node (lf 3285391) (lf 15838658668) (lf 3285391) (lf 3285391))) (node (node (lf 1187857) (lf 117657408552976) (lf 1187857) (lf 1187857)) (node (lf 16308953267) (lf 98967589650476) (lf 16308953267) (lf 16308953267)) (node (lf 12691792317210438467608) (lf 114359612014672) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3440961) (lf 108859436499014) (lf 3440961) (lf 3440961))) (node (node (lf 7822230220957683957892) (lf 9371765728147973521432) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1548349) (lf 9371954891426951331886) (lf 1548349) (lf 1548349)) (node (lf 1925349) (lf 7231790286609372577804) (lf 1925349) (lf 1925349)) (lf 3342711))) (node (node (node (lf 4630618117) (lf 12886237248) (lf 4630618117) (lf 4630618117)) (node (lf 1466531) (lf 139648446742556) (lf 1466531) (lf 1466531)) (node (lf 48933166964805) (lf 117661971955796) (lf 48933166964805) (lf 48933166964805)) (node (lf 7315726417) (lf 108862791794726) (lf 7315726417) (lf 7315726417))) (node (node (lf 11476787339) (lf 6420178585559972954128) (lf 11476787339) (lf 11476787339)) (node (lf 130303739076749) (lf 954857684640038952) (lf 130303739076749) (lf 130303739076749)) (node (lf 16309199059) (lf 16846028880) (lf 16309199059) (lf 16309199059)) (node (lf 3244303) (lf 90167738957860) (lf 3244303) (lf 3244303))) (node (node (lf 114910844559501) (lf 6420178589958019465240) (lf 114910844559501) (lf 114910844559501)) (node (lf 1499191) (lf 11543347244) (lf 1499191) (lf 1499191)) (node (lf 2056415) (lf 81372987424776) (lf 2056415) (lf 2056415)) (lf 3293515)) (node (node (lf 100615985504407) (lf 123155503644696) (lf 100615985504407) (lf 100615985504407)) (node (lf 864795044384964764) (lf 117659824472116) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 7852630117) (lf 107761669537806) (lf 7852630117) (lf 7852630117)) (lf 3506559))) (node (node (node (lf 1543577607) (lf 1335372) (lf 1543577607) (lf 1543577607)) (node (lf 30239321546759) (lf 94568603549726) (lf 30239321546759) (lf 30239321546759)) (node (lf 48933703852041) (lf 1130511267736879112) (lf 48933703852041) (lf 48933703852041)) (node (lf 65428660084791) (lf 108864805060676) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 95117487743115) (lf 9371720687753653223440) (lf 95117487743115) (lf 95117487743115)) (node (lf 105015240155303) (lf 105558217064488) (lf 105015240155303) (lf 105015240155303)) (node (lf 120960574963908) (lf 137999715860516) (lf 120960574963908) (lf 120960574963908)) (node (lf 3440927) (lf 891820490170613828) (lf 3440927) (lf 3440927))) (node (node (lf 7748434236364146507923) (lf 1008889885857480728) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1499317) (lf 7084360467899201519662) (lf 1499317) (lf 1499317)) (node (lf 6241755165) (lf 792723703497785352) (lf 6241755165) (lf 6241755165)) (lf 3375457)) (node (node (lf 7896026205551422750854) (lf 810733698323644444) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 17114325175) (lf 963870381587398710) (lf 17114325175) (lf 17114325175)) (node (lf 7986798663) (lf 91269397528596) (lf 7986798663) (lf 7986798663)) (lf 107212584878104))) (node (node (node (lf 11208417415) (lf 15033172035) (lf 11208417415) (lf 11208417415)) (node (lf 57727112224777) (lf 7896017198347805163550) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535388921925) (lf 138000521592844) (lf 44535388921925) (lf 44535388921925)) (node (lf 1720444884563509310) (lf 13959495760) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 25840603750407) (lf 7822239221555506102288) (lf 25840603750407) (lf 25840603750407)) (node (lf 106114751766673) (lf 14362001448) (lf 106114751766673) (lf 106114751766673)) (node (lf 999917328870719638) (lf 16845766774) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3391789) (lf 130853695766616) (lf 3391789) (lf 3391789))) (node (node (lf 117108525670547) (lf 95667712540696) (lf 117108525670547) (lf 117108525670547)) (node (lf 11584834534455200006170) (lf 9371810776238875213870) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 17114587351) (lf 882780300735184904) (lf 17114587351) (lf 17114587351)) (lf 3309929)) (node (node (lf 221203) (lf 783712102170083356) (lf 221203) (lf 221203)) (node (lf 680003) (lf 963875879145537600) (lf 680003) (lf 680003)) (node (lf 16040943787) (lf 107762206408726) (lf 16040943787) (lf 16040943787)) (lf 774706001822973982)))) (node (node (node (node (lf 1335435) (lf 1008905279020367907) (lf 1335435) (lf 1335435)) (node (lf 855771350710796430) (lf 7896071240443822080028) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12027736542807803314182) (lf 8265105225299742343240) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7449927727) (lf 91270471270436) (lf 7449927727) (lf 7449927727))) (node (node (lf 110511187435657) (lf 8264825971336519286800) (lf 110511187435657) (lf 110511187435657)) (node (lf 11068532865973856010252) (lf 116558836432926) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 6510223377) (lf 137998776582166) (lf 6510223377) (lf 6510223377)) (node (lf 3416479) (lf 792724804888477732) (lf 3416479) (lf 3416479))) (node (node (lf 44531361882121) (lf 9371954874934276915216) (lf 44531361882121) (lf 44531361882121)) (node (lf 64324987412517) (lf 819749695282135084) (lf 64324987412517) (lf 64324987412517)) (node (lf 778323) (lf 138004682096728) (lf 778323) (lf 778323)) (node (lf 3547567) (lf 114356189331536) (lf 3547567) (lf 3547567))) (node (node (lf 30238247673875) (lf 7896071238244798824472) (lf 30238247673875) (lf 30238247673875)) (node (lf 532541) (lf 9371765743541136310324) (lf 532541) (lf 532541)) (node (lf 1925351) (lf 114358605185036) (lf 1925351) (lf 1925351)) (lf 3375485))) (node (node (node (lf 9463472261) (lf 963875879145439267) (lf 9463472261) (lf 9463472261)) (node (lf 88255274378863047984037892) (lf 9371909845535072895004) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57729796874311) (lf 139652339056726) (lf 57729796874311) (lf 57729796874311)) (node (lf 202317388120144) (lf 129753513033766) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 1155085) (lf 711647911062257680) (lf 1155085) (lf 1155085)) (node (lf 8707709976289488486540) (lf 11677319208) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8929188018558074372242) (lf 2056296) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 3358995) (lf 96768164036646) (lf 3358995) (lf 3358995))) (node (node (lf 936845489248256140) (lf 86871619387416) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 11437512784544503578662) (lf 1144008871808434220) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1728667) (lf 90169080578056) (lf 1728667) (lf 1728667)) (lf 3424597)) (node (node (lf 100615985488019) (lf 9371909843336049639448) (lf 100615985488019) (lf 100615985488019)) (node (lf 4362592287) (lf 8265105214304626065460) (lf 4362592287) (lf 4362592287)) (node (lf 6778560549) (lf 9530310670) (lf 6778560549) (lf 6778560549)) (lf 79169937760272))) (node (node (node (lf 2617368583) (lf 116561319460940) (lf 2617368583) (lf 2617368583)) (node (lf 88859811084653856798556166) (lf 9371720695450234617886) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 110514274869385) (lf 85221278679048) (lf 110514274869385) (lf 110514274869385)) (node (lf 65427854778423) (lf 129755526299716) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 95118293082253) (lf 8264925050528321617936) (lf 95118293082253) (lf 95118293082253)) (node (lf 96218744414351) (lf 1008911876090232872) (lf 96218744414351) (lf 96218744414351)) (node (lf 990909030104334484) (lf 1130511269750145062) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3195173) (lf 1071964475265761348) (lf 3195173) (lf 3195173))) (node (node (lf 15944596496389) (lf 6715389545532692463640) (lf 15944596496389) (lf 15944596496389)) (node (lf 12953493657) (lf 9371756733043346669614) (lf 12953493657) (lf 12953493657)) (node (lf 14832803997) (lf 792724803009429512) (lf 14832803997) (lf 14832803997)) (lf 3490145)) (node (node (lf 48929945346057) (lf 954848888546983964) (lf 48929945346057) (lf 48929945346057)) (node (lf 9371810785588483047582) (lf 117659958689846) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 16040911015) (lf 114359142055956) (lf 16040911015) (lf 16040911015)) (lf 954870333587488792))) (node (node (node (lf 13745036271623) (lf 963886881576763476) (lf 13745036271623) (lf 13745036271623)) (node (lf 7181017131) (lf 819741998700740638) (lf 7181017131) (lf 7181017131)) (node (lf 44535388872717) (lf 1130533258238197772) (lf 44535388872717) (lf 44535388872717)) (node (lf 1148555359906676926) (lf 13959610448) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 96216999387275) (lf 105562780467216) (lf 96216999387275) (lf 96216999387275)) (node (lf 864788446912544912) (lf 1008922871206674472) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 999917328870719638) (lf 138001863344196) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3277107) (lf 129754184188012) (lf 3277107) (lf 3277107))) (node (node (lf 117108525703317) (lf 6715425574329711493144) (lf 117108525703317) (lf 117108525703317)) (node (lf 1548443) (lf 954858784151928878) (lf 1548443) (lf 1548443)) (node (lf 53332690018385) (lf 891787499989942280) (lf 53332690018385) (lf 53332690018385)) (lf 3375473)) (node (node (lf 1269899) (lf 6715425576528734748700) (lf 1269899) (lf 1269899)) (node (lf 1728707) (lf 117660629778496) (lf 1728707) (lf 1728707)) (node (lf 893035) (lf 10067181590) (lf 893035) (lf 893035)) (lf 10603749406))))))
set_option maxRecDepth 524288 in
private def p29032 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x63a7fac235050e009a7f9c5db083f0fcc20f46e18dc21e2e3be878a9fe3013c0c84fef8466177c2d64fed9eb21dc27f5c72b0f361aa27f4c017003a04327eac28505c93f1e3d2873f8f321cfa3d0c3bd07c91a7e3d0869f0eb216127e2c39d07cd101e1f884069b2f00d401e8d969f5b1e6c3954f9d9c4239341398e32847f08a411f4f5d874a19aa729c3f10b66112c2034e378c560a141ca42a5854a0e5271ac5b3089e17926f9c14b032103ae11183dd07b218b2073c0e7001a03aa6e0c3d51eb936e664a85849b6f07d41e281a104311d261de87489b670ea4306866e9b5f0e7c2a585651b5b161c64ac3e9091b1d7c3b0871a844707ec1114487850a0bc41754199890e147424641938aaa18147a540ab8326003c0cc40a98156002c054477580d602a2348c04f08291a3e00486910d1d1b1605a80e484cf161c089c67901033d043ab407f8f321b12002c00500023f5202bc3db0cfd000e02b805900b6015408b807f0102000c6dc8df91c8e38dc02982d90466044c13344318b6a08fa089c113036e2542215c23304d5000e08b805700b2015402983fb000632546d78df31bea0b642f0811308623ebc2bc83d50445020e1198dac80070fec08f811700b201540298003010639246dd8e391b6617847d68fae8107000c040807f0106045c02c805500a610ac6d98db71c8217743ba8fcf08ba38d26dbc0530bc23f146df8dc31b8a172c7e7862b08ba17bc6db8f9d1b8136ce7298db305ba3902729c2db05b2370a215cdb51c6639441718fc48007047c02c805500a6000c7248dbb1c720b6416bc2330bc209aa001c11700b201540298e53000638f416b8fc51b7d0b5e16c8dbe8007394c1fd8fc7010201fc041811700b2015402982d7000636cc3ba81131c6a117421581c90372263a001c11700a617840018fc59f5e17841fd8fad8226072421842d79ca6020403f8083022e016402a82d70eea3f126d6c34f04d90b5e16c85e100a6000e7e7823308ba36f46db80031f5a0b5c6d884831b5a370402682ad0b860932729c081010601640298e330bc23f3c7268e4b08ba17247228fd9098a394a7ecc00500023f627f3c31707293f9602781948e930e7c1f446978d2e1d2428a4fe385220bfa7f0c14b03a519fe332867e9f8f3f1c19b805900b601540298db91c8e38dc16c8fdf8466099a7e3c11f010201fc041811700b2015402983fb1fbe38e46d98e331fc2043c00687751c6a11747e78595082d1dd60298e3b1c7a0fec08b8fc71c82177421887750b96390a7f0cfdf00b2047c71c80551b6638ec719808100fe020c08b82dd1c823f1c7e2cfc508ba129a7e3c0531c7a17241fd81170eea10c42ca859f1c863f1c24180031c7e387c15686128eeb38f42d984e30eea17927efc33700a608cc7d44fdd8b82106a7edc5c500a2105a394c7550e511b7e3ce86de8eeb1dd434b84a90e9215f428b4fd7898e269a372c14d0729000e2e485b3000600047d685e501921de411f869d8d3a1b9205ec1ff01790b5e2638fd685a70b5c16983949faf001400085b30b923f5a7ecc5b31faf17947cd84089fab14547cf84089f3b120c7ce4fd38efa1d227e8c3fb08553f3e1fd842c9f9b17747e1c5e105cd3eee1fd8fc28d4f1b6c2c386a70ec51b4e7dd86d29f9718641754fc9803a07327e3c5cb1f393f166db8e4505b238d2137c66504de177c33f4fc38bc210b27e0c15103993efe0a581cc9e73157479c4fbd876a083a7ddc7af0ead3ee60c48177004d3ede0b98183004d083e2af820e9f6b0fec2184fb38e86161a7d8c3fb0bc210c27d7c2330bc209ba359c7910d653eb62e48f9c92b30d944ac4fa583f23e92360c77d0d813eae3ce87229f5317841364fa78d921d6237bc7a30ded1d0e7a387588e831d843a146a18d421d027d2c3af04213e8e39487550dc53e861d68f829f3f1c8c3ce87469f3b001400085b3080e17947cdc7230f3a1dca7ccc1fb03fe04327cbc0871aad3e562f786108f071e0c31e4f938e061e643d24f91850a0b9a7c7c5a10b4e189a7c6c5950b2e189a7c5cf370f511eb605f85fd1f051e0e3d687af0efd1a8e35187829eeb0e9c7ba4f899e821e7a7c3c35107160bba7c2c235046e0e527c1c285057d1b9e373879b0e413d861dd8f608de31c54364c7a30d911af67b483e482431c6c09086a58d4a1af2346c68d0de20a0a7c0c10904493dfe0a982228e031e8c3804f7d87fa0ffc2a14f7b896213c27a4cf490c7d3de60ac84da9eef181c14e4f758ab2181c3374f73861e3dc61428f6f87620e527b6c1f30ab2080a7b5c15903c93da67a387149ecf0ecc0be83ec9ecb0ec418082be9ec7084410683b303293d8618383409ebf15643364f5d83f606dc1114f5b8dba3d663cd86e68c5f3cec1f5462d8c5a167c3174111822200540894f5787ca1c76353871c8ecb1a343b285929eab1ed437ec7850df93d4e167877f0df71ebc37d4f518296009a7a7c1fb04493d3625a84da9e9718f43378f498f023d1e3d187a09e8b1c4c7a1c7af0da51b663db87610db13d063d787ac9e7f0ec415d4f3d87d23cee3d687af0e253ce61da82109e6f1a943674f3583e603141028f3382421ae636487a30d71083e0fc817f041d0fb60fc820e87d70fb41b483ea8b1707cc2a6839d040516260fa8569077e086228dc58b0a361622798c3bb07d5) (ReplayFast.packedGroup 6 0x55a82bcb8903562d92829c31502ad411635b8692a07714d42c84eab80da1e6a60ac57504411e4681b87911d56305481cce251c5213a46f8503780de3f4280ac57b044d1e46713901500de1e4280ace271fa21e42669ccd319aa150a7c3c3d31f0d3aae8088e27008a00fc7558e27181a388c23f8d989d5b36c408d8d989d5701ac7e88ead1d62112c755501180d607b40534ff79fe6411482b4e5388fe394a756c43f086a3ab27f6c5c1082d3e06019868e9eef03540134f639e8e3dd279ac3d51d5f15d47a747af8aba0ecc10847a38aba08323c8c7911d5e10fc759479b85b61e662ef842a8f271b04004479188aa10f475847858bc210ba3bec447206d1dee0fc90108edf07e47b1476d874e3cd22e9c5d320a51dae1d4901484df08cc137476987523dda3b0c03f1fd91d7e22190768eab019c831475387e640e23a8c14d1fed10c61148430840707cc101421783ea085a10dc1f5043508f6114823c848708a4121424184520902102c1f30409081e0f98206880b0fc4202421983ea0862131c22b04c510861f9842084bf08ac12f474f87b23e0238fc44f20751b6e38f86da8da31c7c36846ff8ec21bfa39ec7610ebd1c463b0873c8d371c4434d46f38eaa1bca34cc7550d311d2e3aa874a8e671d54399473b8f0a1cea377c7850ddd1aee3c286ba8e071e6438146f58f461bd235fc7a30d7d1ce63d187388bdb1ebc2f6470b8f5e1c2a0a4c7af02911c163d78704861b1df4186474d8efa1e4a238c79108e11a563c886948d171e6c34545ed8ef617b22c9c76f0b251cde3b685928e6b1dac2c9470d8ed2164a293c7530a4d1c2e3a685268dff1d4429346f58e9e149a238c73508e11bce39b847086ef1c341bb46bf8e160dda186c6ff06190a0e37a82828d2b1bcc14141498d7e0522004c69500111a4e34980088d171a2c00446998d32002234dc69b001141a60fc9068a0c3018483050918aba3ff282bc06720ad417e222905ea04f0fec81344b78cce12da7f9c0671fe5365e01c8d968d230fe43484fdd87f23f72041c07701053ce60fc8f3882af07f40ab46498cce1922147c235051d09a6119826888eb0ff423a420b83f2082a106c1f90419084e0fc821284a308c4128424f8462093a125c23104950936118824c882b0fe420a441b87f2106a2fdc6690bf510be1fd842e863308dc18c44bf87fe12fa124c231049108860fd8220844f07ec113421f83f6087a7afc3ab1ebd105e1fc841688270fe42094faf80f63eba7edc3f91fb5423e25a84f4a05306c40134fed826602827cdc0fd004d1dd62278f9a858707b43ba42618b9e08ac7f68260857b0af41be82c28dd701bc7da406380c608ac0d786eb205140ee01d903aa11b01bc845c5dd1f9d3dce2e0879c8e1f0f4c7b946cf8d9e0ddc3b0870ea1130d1c1ca50878aee015a7cdc03b1c6a3e6c81d4fed9fda179283fc0a1001a043a136c68f0e5909ae119826d04d60d1c169503b87e216cc81d46af80b21794357907ea0fb1bc41f1500b87e641f27d8c07b1f61135626a900a88130fc4204508584560982841c5cd083d414e1159061058e414a840c11901153ea61198fa8a0ff00b40f0808ca0fb13a42104fa9869e3ea283dc0b50a8541e603a8fb4a0ef16c480750758be2150a3bcc5ef0c1d1abe3bc86ae835f051c0ee81aea0d707bc835442d87f601bc21642678ace099a35ac79b0d691c263d7870906ed41ce0a381dd098e00ec0b65049a09204f2838c5a70c5541be1198fa8a0db07a405344e18082028226ec4dd0a561382835c041014d10661fc8418a0d3157c10650678b2e18aa3cec3f90096105a3cac7330f2a198a198c33106560e52391c723098e1e743a38518a0cb0d241ca506387e60cec81c9057208b411439950618ba6107a82fc05b20a10a9615882a48ecf1e743b385928f2b1d543ca478d8f361e32048c0b30252043a047c08f0002024282ec5ef0c553f860f58fe0a0b71b2436a428d851a0e5282cc03109f9415e11585db04c14156119826ca0a71ccc822825ea0a30fcc2eb84e70841413e1ee904d8af6088a825c6410cc5412615782a30729411e7d5872ca08b1d54376504385660392820c5e5207f3eb43b844fd87e216ec262840889f713ec29984fc9f7701ec7dd503d896a13e281dc4c7081140be19d902ea073175c2778420a06f403c02d90358eee0234356c7550d5940ce03580a6a06300fc0938eeea05f08ac81446b78f221ada816c00f00160732815c00b039d40a62e7806304c110a61fd84288dd71bac361c77d0d85409e03a842ca04b156c811c5710b213ea603d8fa8a04306e42bc84f8a03f05fc2af84da8f1f164c33087670f3a1e3a80ec39f07522c4a0eac03f0142005407241d183aa005c0e8501b846201241245019877e15a46dc50178296063a30bc55b0b21185630b85970c2940562aa80c91b66183414e90138f4e1be63c286f8a02308340a58f62a01f17342f2500d84fa0b3a805c4d30a8508961bf83790aea0892804c14b039d401e24f8497184d1de638887788e571dc43cd872b083d40160a581949ddf02cc0724eed9dda3bbc3188eea9eff07ec7bf85429fff05dc7ff4487879e121a801c3f90ab6106a1a0c34120031ecc383c7990e0d3ffe2af83ec842307e41084ffd8aea16427fdc0b301c512de25b86489ff302cc0864ff78656)) (q (ReplayFast.packedGroup 6 0x170c15b824ca34b119405251a3808644e28d0c5310a7e136c8405139855a44e27ccc1311f313d6e7ad823e883f10ec20f519f826a00fc052519d84e62b8a8cdc2dd02214666138808aa32f01dc1a78fdea32b093c8c9c33309b546462b7821aa31f002c08a518d8ab20eac337518b9e8a0f9a16bc07b05ad462638a83e28f271be438c416d8f2605b28c3c5c1008a118c20b4fc389c610823e5c7cb0a021f221c3c38f070e07fc0fd81151f86409a8c2c04f202d108602d8420a30717bc7f751818b9617928bfc605156945f61a7902c9d4715a4751517b877e0f9a34bc4e70d2e4142823c5e100f6411a8bcc0d1040945de2e084d6a2eb152c88751738af2072427c517187760cf48b7c3e70e0e1c5a8b6c55f017202cc2a18381042145ae2a690e2a2d3063426e51678382071c01351658ace07cc2a686f4a2c70f542bc81c9044545861ea81b7043d457e2bc81b9044145762bc81b90445456e1ea81c5043d45662a68d5b1f4e16128abc54d1ab645567d385869d6b14ec29a84f89d47086c14fc6d30b090a6e14f836d0535356e1d380c50409149605f80ed027d13366ad8eb504ea3a8a23bc52508ee1332176c4a302810ba6176838505d1454e0bf9068a2770ecc89d4db38a9243bc6d95115a22a19ba8a8c17f09b1453e2ae8f66a29b3cec33b514b84fa1daa8a4c16f228f12f40ab514580e63f7a8a1c27d0c12034414e514184fa095416544cf899e1e9289fc621227b0f342b78678a27705f410551398b86093289bc5550cdd44d61a780771f7d3f2e0768fcaa26701dc7ef513184aa0b22897c159041544b613e879f0f4e1bec37c86a305960a64139863aa25709f414e51298aaa36ca893c6511f25133e39f84cea24b1a6439b5123878219da890c3a50ca219b2278c74109e1447e3108192a23b0ed406f820b02de05ec867852d0126009c7fa90fb025a02f288bc0dd222d446e85084daa233188433c511781ae009a88ac6ff0f51444e35e866ca2231814887c3e5221b3da4337510b8e221212884c55d1e720fb402380d902de009a7c9c3a51f2619b2883c5df04d144162ae83eca1ff0ed487f51038972055a880c2711d8143fe2ae90cea1f7037c10590fb057d43f687c82b8a1f70ae40bd90f98b86093a87bc4b509ed43d612a833ea1e7037c10547838c421e0a864c599219143c624b8192a1df1ea439e8580a1db0ccc026824e8f071e0c33c50eb8aea3702874d013053143561ec90d4a1cf0f3433b90e58db2086a871c16104053e4e7c98326a1c30cd41c582baa1bf12d426b50dd83160fb23dbc6ff0f6d436e32e8676a1b30e842a780d121af05a410350d5820a3aba869c10505d51d063a087b68e231c443d450d188ea150a244c7a70e761222867c0df0421433615c82890c1d432e0278feca193169c30750c7809a0922862c55d0421430e03c8fd09fd70f4c84482ee8bb7016422285db011a3fac2104727898e14647e9803b0e4e427a860c1e920113d46021824c8d5701c47a846a9829a0c621bbc5b5005e1aac35486df1eb210c41208799074209f42e780590f32421418383c3059e1bf41bb50bf80ea422a3b0c0730ec142f62e785e4a0e3168483850b58b8a42d285dc5791e9d411e2e28051208d42e60258414a1031714028841a8bef17dc147402b8056015484050b782960ccc0ca50b580a21062859c2c70f3142c622e879c8bab175412f50afa15a09ac2ca824f049a0ca415082d3072a0d2c7ef50ad85520cbc12450ab85420e52854c68b0d62034a853c52909f142961d88f82a14706cc0ab50a18a66164284fc4c7081141ce03580a0a09707a40505047a0aa10ac127870f0499402e2e2824e9fe70e1415f4f9b808a118c0524f818b8a0932758c2ab04993ab60ee8e2f8e5e13a434bc6970e6109b60a380ad006609b2712c06b03da0282136c3f304da1cba711c0430491366603680a0994301a405047998b9e09d412f479182963e6c804476185c61e62395c5cd0e551cbe032900a8d871614360c6f50eb11ad6823906081f338ac07c806d1c4e18d435a46b78b3e183a35ace2d0f36388207cc0f91c4115fe03780a08a2f0c6c1b340f981f238a20d7c3ef060105161f7830281f303e46d840fba0a2139c28b40f99c3e03ec7588e270f2210cc0d780f90f2210cc71290391be23fcc398874d1c62412c71740f980d61d847568e2507e63fcc396872f0d6e017c1158d99015a03e410a81cf201205147c08dd489cb0df410841af8f2207b40f7805f086638946ea90391be23fcc39886c3035e0cec71840fb9c3e03ec6d8416b8692074a07dce2900de389c272816b0ec23ab4715805f1b3202b4729803708fe1c8439286b50d6603ec06982c5052210161f782fa82d71e440f681ef1c56017c11581d907e210cc7138405017e37c46508dd500761c7c26381470e421c9c34586c11fa602c40b544058866389c6f88d99080a3752272c79108be388a202c03b015a11fc202416ba0e605ac28c851507461534102857f09ca1c2c36347238e461c7a202c3f1028e131c3458721080942762ee8fb480c70cec2758062a083173420f85b32081426e1ee90998af63d3a84bcfab0ee638d20bcc17902ad394e01b8e52a0970cec8255045a08a03ea758c5cf0bb63ac284ac3d9043d424e1d783eca0ef0f4410f45178e623f4c28b50638622) (ReplayFast.packedGroup 6 0x2822fbc0b70bed34c66988d35023204746d352bf897a150a95ec6d700fe0792434c86710d2009a0c5c55f03154aee30a8e4ea5730ea414e9013a02619c28f9c30f23e5062e0c58f4ca56f15543028670a56b1b5c03f81e2a56701040c852b18d9a0a72291c3cb0df6148a892c3c107d1096612d825922494abe03881cc844f15e411352ab9ed23d7a167c3cb0c420b3a880c3d11e9d07262bc81c9044d3a9e29e852f09b11ae635c81249d3f154c9554d5f9abe3a9c8808d6e9abf357c13a82771d3d4ab62a9839d2557058c10152a980d201b417252a7892e4a962548e489abf355c1398d5ea5170ec4122928aa547177c31452a18a6a036405e529f8756405225dc3ab1ed90c4e25d8312a53b1a543495269879a15bc934913ca14b0eac8525279875649e294dc22300e23d3a94cc0a11b2a010410552978f3e4a567a090da9b9738cc6da82c71ca1365601f80a09a6b34d46ca811f1b9534c669a8d31023635aa949c56d079a436c0d592688db30f2436c52919d063a143188e80a0ff01a483f528f80d6074a946c70706854a2e01f82b8a51301b482a52879dee3bcc3188ef4a50b10cc2f246d98c42487436c913ca46b0f6c91a52838ad6439a940c3d91ee13dee2818f7aa40b157c902527f8ade36da93ec555090219ba93dcfaf1fbe01dc27d52799eda056419a42c985920dd419e46e18dc2194a93bc39f0cd918963128056a46b18943119234a4eb41f480a426f87ba15ec1375273818e3cca938c385058149be1ce9014a4db41bc27d526b837a109427d52698db2086211bc237246d499e1e086bc9f9744f47e59190a4c732ac93152659f1646f2852cf470d9215648de866f017e17f4852526399521c3a930c66905120e5290ec56f2439148e29182ca8d4b1a940915029836a40a292fc06901494976303827d0531496e83e8f6ca4b306c4881524d8e0a1bec12a924ca4af12d480f52558ab219ba929c3c9043549460fe83111ee1493e2ac83ab249e080a91fc109247d493e7c58f5e8d9b1be4366524da1ea0dd4164524b9e9e02cc90c52498af63702923c5610a8549160ba8187004d490e1de83bf14d942668b3822284df09bc0399098a0cf1654833524180ee10aa91fc107004d2fae1118f7f03a52a0e4ca8beb03462a0a324c5510cdd0c4e1898648a47b181c59e523b8aaa156451652399ed20faa91bc311004d48d61d88f711f0a0c4c2d652338662136a352c6a50e3548a6173922905d548c673b8e2704e638e2917c04b08d9489e1f69227042148b61df83bb15052dae1de8b6aa45701d4234522980e64152913c04701c9489610883ed008e3bba911c6f107d52dae1dd8b6aa443047c6cd521f86260e5290ec0f3043547ae8f58334a41b0ec4906521ba31636da90cc2231e9e01c4087521787620ca485552158096106a909c01d03a548462818dfca3fb47f460046eb88da1bac232520f80da3f7a906c2bb24170ca41ca52098af60f7433f52078c0e393a902c18b042547f61cf83eb0e2a3d1c8fe520387d61c54900cf4723ff0e7c89b51fda26e309a8fdc6250b5947e619482c0a3b7157c8ed51f787761af28fac15909b93d5e2b6821a8ed70e7c894876b0f560dc47ab51f387aa0e522fdc2890bf547c61ec82ee9d63012475850dd876643728f7c1ab0ada086289bc605226d356e2ac8d5aa3db3dd42ac8f8b1ab547ae1c582c0865b0cb416051c1857a0b041428300a2eb0ecc1f6516d87961e0a88ed1cd22393e6621a872a868b10e41a2489188a222421c3cf99070d14760fc916c88ef147423b5119873e45d2391c44f0e45410621c9040a1cf0f2c88c50e38aca470220fc05b083d42ce2b790e6a13f0e8c871504380b242ca01dc03b213d05ae0a8816a83ef012c821414983ee0522186c22f06190a0e11682828d1b08b43464695845a1a52238c3f508e11bce1fa86f2a3d30e9c8bc46778ade19da86dc3c721b546f61d591bca37301bc8dc51218aa2448282cc45120b144d60f59134a18301ac86050cf876a433a86ec55f21b91d4e0328752a3cf0f447574f5d8d7a3d723a7c1fb0e9d47961d7820e9f0301447c0478580f61e128f0c3cd1e8647828f1c3d122b947862b78219033613e28efc5490926161a8bcc55722f147767ed8f730571476e1f6821101663ee28ecc1890425475e38e87488cef0f3433b51d58aa2058c1d58202a1b715ac86d51d387360f8a8e8c5531ab540562ab9014a39f3ba40ef8e0ca2130ed488451cd81be44ea63dc1a10b1131e62b2854d0b0919d663d8c790a85148e7a086790cea148c19c8708a3970ecc107416d815a00cc0b651c98ada068c10c51c78ad2161c13387570c323d0c24380ed043547162c291c3810219da8e0c5011ef546fe2468586a37b15641025015818e0812210c3dd20290d1601885b30efa17342d9900f00621dcc3b88fab1f5a1024281842086870d141b78342a37700bc2da877c8f3301643cc51b988c2467a8dbc06b029607a40e94f9980ea3e628dac5dd0c4d46ce0058fcea36315f43444cbb80e20452658ccad197610dc6584fa38b7e00f47d145d380ce174a7ebc03d0b7e08fa7d1c4071f4608fa448c1e11fad2226444889102c62292444c16902ca22228d7c5b3080d46b622e8fda9f673ecc33751ab86ae0d8c0e842b780920ada8d4c59f0c21469e0289138856f))) (q (q (ReplayFast.packedGroup 6 0x470e2b391c2a74b126424f8906a5bf005c96f509987a242627aec3990c0e3d729d1c1a1078a0a7a8fcc55b1e9945de1d8838b23f141d68bb860f0cd241d282dc4bb20b60862980c30726014e861ec857b2136088c0d8923ea21b0e7c303910d23a54e7e2a688ac899f448432884cea73b0e8c101539b8796471282ac2490496002c2ca9054a2a3157c8a851bb84ee46ea1c3d0bf070d49660b99258a477152c91d516b874645aa1bbc27506ed471e1e691c6a22b0e7c88a50fb876a43ea136c06104d91e4603887909f67152c7d953998766491411b83349d7f3afc13a8ef282f310340bc8026a72f0f1c5b050a3873a428a089c567022616129cacae1159a4a4c522539395aa141456e4ef787820ef41dd8b6c9aeb35d42258d869b9b373477b8ebea7230e9c102538d94fa436c547484fa71a2144280884ea71f005400580e8a71b1414285887ea14741f4102417182e2428a6b5cd6b04e23af29c5c5670ad2159455653898ace15a446253879f1644a29b4c3bf23913f161df8fc4a4a703cc929442f80f210ba369c6d30b0d225e9b48896a70b13ac6155383a3d610529c0c39d1b594dfe29d852d09b5470e8e18586a6fb159c1e08daca6f7146c246c48d07d54de600e800f01c94dde2418d9ea6eb02dc1ca537387160c3c9145205876648120bcc4b902f147ce6a18e4d04ea38ca781c4531e05242e0fd91f2912f242c44b5371a48a0fb29b7c39d04094db62a4854717e94dae1cf9124a6d31444285889ca6cf016c82050a3897a428a9b2c5490a8e243a9b1ca2317f6031c48253618a1a2e4a4ced361133a141c60253618a1a14044cf535f8782444a514c54d0a92151c51451eb80a247aa580c50d1601222e445850d118547162b391c4a6bb0e7c8bd49c5818e27120bcc31102f1428e18890a2a42b1b248f44f0f9e1e3c7c2238d82a1c30ec48704d338b82104a697c5c1242904666998d2f1b3e04646a44d2f8236047469752e780de364e02180a48da71b4c10c4d339b76364c08f8d329b6b36d49738e48853f15a414f8218a417032406289ce9d670cbc9054ea18aca16126acceb31ab209cc13b8d609ab3356413a8ea09d673acc6c382711d9947ae1d8804b009e47aa9adc38b06fa0cd2910ce492442350a9acc3b303f248de7c2923707294d5e03781409def0b1c77b5113873e444a9aac5870da6086a9a9d18b04354d462958156a39f473c6b5490b8a1a242a352c6a507d5484e00a92129f973d047a1828505e60f4c7e5534f8abe433a9a6c0170016065a9a5d2d523d10c760688609063918ee31d87b4a63b0afc02690f8a28318848a0525587561b247a391bd24aa02fc98e5349a1ce3e2489b53479f1219ba555d01b218e082a541caab15054d162af8210a55f01c40e7410b82164aba9a1c0e102f6082a8b7c3bb22dd34d60348d350219369e0068da6a68307b411150f5801a002c08650d7a5d24a3a800c0430141042e00e8017021519ee1e3865d0cf6400487a45538746154c86b533f83e607d44e9533d9e7a436a99dc39f22424ce67b487a0a66f4a5c7ba533583560d02999c79f1ee942662bc9098a5fb068497e42d1875a0f3c17882d0a663448461c51d98abe0ed407091d88d73031c35c9014a65f0f1c33d521d87964872996c57920794ad695a8218a65708e4710432787320c9a994c39f0cdd4c9e6b68d6f088635a2992c3c5079a2fba991c27d07421afa338c3a50ce13e567a391368c533d1c335831f8dee1afc18f82988bdf3e542f78628a6433e343bc523d8c0a48f297ad223213d2aae55589b69edb4bd47b6531f803a005c087531d8bfa0af2975c3a302c24bac84f52ed87564bb298dc047031d4c6632384bd06314b4e1e692d2a62f0f4c7c852cb87824b2a8b8c30722e14c562d285ab0c4d4c4e00e800f01c54c4600e80e2a61f3d0c7a08fcaa61b19442a881651f2519ee2b5867aa4eb0e7493a530b874a44da984d2f31f164482983c3ab1e794c1683e909ea60731043108b8a8c5316543145301834a0d0297fc3bb07822fba8bccf431e82464489e80ed22f1048609083ea85270a4c38451798c320bba366c3d70cfd07261ea81c8863b44ac3669178852f0c7414b52fd878a1c147a1833d042e094c07682e4a5f70b7417f45f7872a0b8617085f686830f1c32e834121b51a6e0ae81670d354be6021824e85a30a143d687b10daa3f2a166c2d106e20b3297bc6330cdd45be8b78f60a5eb0c8c7af52f38746154c0b48202a5e315640b491268f5b0eac2ac86c91e8e1eb27e5c3cd1f954bbe020818ea5db4a7c7c59136a3df0f148f747ada37a1eb4337500b80a2402a975c6cb0e060c92974c00f002e0282973c11d1a854b961cd8298a3f7188c8fd41c5838a1082971c5df0c4d4b862da8240853b0e6c14e52df8016064296ec0150016039296dc56f079a08628c8c3cd232147f61b091fca5b30d8434452d787b24b5a24ec49d182d4b5e94c810900d6087a96ac6f123a51c460cc871122514b4e1f38f4524fd4b461dd83e2955706940d08aaaa59f186407682e8a59b01dc17452cb9e7a19e231dc6a30c75439689e83cd0ade4392308c5c30c2119ee32e867a851b19a414652c9838a06fc01352c7a5864b1603b82e4a43f199c90f52c385d60b942ef90549a8335346a082731a7d4b061ee924a9b4f002c0874d35801a) (ReplayFast.packedGroup 6 0x16e617893b6807716e401d45158a2a3a0473a843f1cd11d1e3a38df909d639ca3a3c4e909ce381a331c6631bb613146f446638992131c73146118926303228ac5151cee110c733451588aa10f473544fd8c6a3a1220ecc6d18c2139c62c434587561af48c6412788be40da032c5910d110006000908100021714028852f0a7a4652000c065197e18dc65f8001024e0d1467c93d31a090d160938cb7068a107220fc06b209510760008cb30cd2199420e91b518d11076230908d19890d160938001068a343c018800119d24a8c67093c704ea00043c38d110092342a1a2c12727a63312093c63100cb4f346554049a12e13f2002c46102724b9a000c065083e0d14000847d08fe19948d68d2318fe00147c68eb0800b00140244001800210743c3846518190126334839107121994313862d0bbe0b92002c76118ee337402480050002107413a8c5500d2049c8d2441f998a18cc8d686351a45101e0938d94868b34040008cfb19ce184431b8d02856f46e45bd4005995e00140ac8ea7000210743c3846515ca131c2658d20800b0014032c001196d00ee01b8406800b0014575847f08fa019401d82b718fa312402d8f99278500ee836803a80cb000420e846480770adc638806500750ade15b8cc28077410463e4005800232340028ea715da323c2628c92800b11f423f8c91056e31ba000ccbf0b9a000465e841d0f0e14bc29e84d7278a0d1468385e50ee23eb43978c9b000a1324644803b08d20ccc56140058a7a14bc26b878715ca11a40218004868b32fc0008cbd068a14f429784d70b9a1e1c20f84c5098e31ac649803b1c6a32743b88fad0e5d107e65f80010f0e17347ec90408003107c680800118ca32f469290590e423eb482f8d26883f000420f8c5704ea337c67392a30c2234143188d02883f32f4000841d08d214bc29e84d7083e17f42e1861121da31743328c87112207841b291b10e45107e65e853d0a5e135c000841d08d217341f98787083e33d467884c5109a31542d990590bfe1c843b2864119ed107e65e85cd000214546948c6720b2107c3904515997a14f429784d70002107423485150cc6339463546638f0e13143028c0e8a2b4a8c28a93d118d1145631892a31a5500060008cbe807701ac02183810a5e07a48008df3026a0842000ccbd0a7a14bc26b80430f0e17349e280011a0e00ec3978c9d1c4a04e467a403b8f0e1cb47d5803b192643b419993d50b861e2486340059c4a04e46554001800a32f429e852f09ae198c00084c50992326c64481ed216d000600286630a6e107465e853d09ea14bc26b80430f0e32642738c1b0002326c68a8e248003139c3c385150e8e1d147d58fad09fa000482845158a6e107429e84f50f0e1d3428a4c99993e389409c8cf68a2b010c3c38c1b27b214523a6c66500d6327c2738c990a2615f4398c3ef0d11198e29b841d197a14f427a85cd0a5e135c3c384e90e5e1cc47e9874d0cc6131460d851327ae15f404a84a88cc7342466f86410676198a002ccbd0b9a14f429784d70f0e01b4002872f0e621d349eb84c50992342464486410cc60cdc944859521d94f5e2748537083a14f427a80430f0e38bc9ec8c1a800b14dc20e8cbd0a7a14bc26b93c509ea01b4021878707220e249eb8c9f1936139c2628c1b000a4f660ec80a11a2b04e468a400589ce001434b4d158086199425081350d120d8468a53d780da38941a7812f02724b0c9074ac395ca194456153d580860ccc0f792e90329107e7d6841ea5c719a433292e2a54719a433282db2545317662e8c66a79b184466153c9827202a2672c27519c934ae3c38d051a3e34b4018905f0e5a3eac27e8d2aa373188460c51ad8c2232aa62ec61118a91e261c8838123591e1e3c38789201631749e58d0ca35b04d409c82be98bb1e1c3c4900b18ba464e21c8cbe98bb4f2c6804789997e1e1c219852f0a7a4f2c8c990b48f0f10cc3c38c5d25ce32fc3c481391fb64f323c4c4330f0e3174021806f014e4b9c1fd83910a8208c43c491b9025e02f40138d1502e240da68ac3910702092412785c3057d1e2668a8caf197e4f242ee8cf28f0f345421991ad1fb63402003c7870f121d94359800701a546b668a845b235a4f242ee8d1f0b8a18c49ea91a71a3946b69e98d050c62340c3088ce698bb345462b93c90bba31a46328635235a317268accbf08a610cc227844b18c24b9c68a813919d94f56334860f19e142de02690b6833f067c34744078906101a308c6690c214f4e334866523694f46334863118ce18461568610a07f40fc9e153cf9a36111c63053cda79a33fc2258d14a79b113c22a8cfaa7974f2c21c844319fd4f2e685844f19f133ce679863519d54f26334866704620fe42e285aca78f17342e78ce0a78b16cc2d88d0680c301848414d9380da364a7d9c4930c0a3eca9e1c5b30872403a9e0c3af0415198e27385d70cc5387e6a0827704ea387a9dfc62104cd4ee624f80f327714ef61df85691b594eee1d486071f6548d63329234a77315a42a59354a76f0eb43d653ad82c612ec7d393aca76b15d41e88222848700e42de82429ee30ec47b892610c5541b6035804120d946660179198a76700f412153b19e8e463292dc39f24b54ebe83e858aa75b140463c514d878215ac8a6936aa75704e405253a98ab6135a9d3c3af2689)) (q (ReplayFast.packedGroup 6 0x2bfc2838afc90db14342818b02909f254c4ab850112a9200600985c323051fd6007902a8c23126430847eb969a14344b647e789de39a227fc28509fd1f2e08291608f8f127c9bd45a9893e146a2d1c28505e60baa2cdc39907cd13fe1ec90d287fb0e7c80c410d8af21f8a009c84f09fe15f4009868880430e74892401b8c1e0af2009c7eb0b52166c307801300360bdc2cd80df278243b415e401b80361a1c43c84ff00421a1c660887880431a1c2d4859b021a183c0108c88821b0434400868707fa321a086c01305e20eb42d4859b0c1e168a010c60510d9006e1fe80130042006c08684870d0e21e466084a90f8e36ea309c56721cd0ffe1e593be87f7390c74d82c71b890fe606f82b88403068436940258ace3122009c20100261a1c43c802509fe1fd2012c68710f2004c3f38613091e339a009c6870c26128c34383ff0f96184c1fd802500260fe42548469026a4f041b0819487ff157c1fc83ff09ad31ae1e691c88ba73a147348dbd0ba638ea406c56722d9184e2d4859b0c2631ac4064ce98c1245b2635c68718d621e2673c567277520ae7a38786902b0e4441548018c4220523e3c801102a03cc3e34ce59ad6389a646c55109620594267487380020ae22d1c3d103f6166c00985a3050a0aec906824e90a30f1c133484b98aa45aa3f1c1050fc521169a3913c907711fc23e8da0906b0efc8e9480d901a39e2416ce5926ee39e2415c00105750c761d3831c8b4700041c8838105e20aea1fec5a90b460ff4313481785e221ca3e9ce671cea13a46fd43fd87fa21e427fc4ff0b52168c3e988170fe718ac90447d38fe6330442587cb0afa16a42cd860f095220ac3e988450c0a3c82415c3fb0036004c1fc80a108cd205e27f87dd820a426a3ebd3691e8a45ea27fc4ff0d061f2c3f988010fae0e7c1d288168faf32347d987d710691f4e42887d289ff1f2c341802500360d5c0e687dd07f60ffc2bb84fe904b152c9d147dd991a20043ee882b1e8a2092415c83b1e6220aa412cdb7105a0efc41248518a0e2142416cdb7239220b2660c49f0f8d32c62a6839d277932b62a5839f2779327e7ca8714993b0e7c64dc5651f65326624993a490cb0eec6d747d7877e152c43287d71927141c0d1829e992348543ac44df8a52137a647c2711c4d32362b488008bef0c642fb4c89895239e2643c4a91cf531f63318de098ef0f748ae4c73a26e18143d3873b033131c61d28c6f8d7a448262ec4ef1c311bc6378820298ab3e9c28d48818796044a43fc49f0b0d213e1fe88788f971f2c1b2883a90431d6440ecf4722411f2e1f5836307fa0fe41ff87151e8e1fac3e5882122a2448444047cb8fd61c6c39e87151e8e0d8c62a83ff0a96407c3e5856510fe448440e47cb909631741fd83f90b0a161c24784670f96213a62ec851109e3a8262ac7f307c20ff43444c49892a161a60dc2f11f4120363028607101913de2b884f695cb0f4485d4873879e3f52425c84b15ca110c43983f91cb92b961fc887307f6395a439c84b086e113c1fd8e6a90bf0f648ae485b8a520fb2425c3fb1cd20fe474084391cb51fce2bb8c488fdb396c734843b1a951b4e2b483c50da51fae10087f28fc70f647a743fd87fa1f8c42f884a87fb216c100885f0fd616a42cd860f0c0a330c1fe47eb8b52166c00983f9004207e465687eb10e6128407187ed0c1e31cc2418cc090e714e4298859090bf0fec1fc885f15ca32c44394ae587f6464c659487387fa0fec28a43fd87fa0ffc2c6858f0a85217e63883fb07f2217a100c20107f60fe44398e571cba110c72d4873840221cc21b84391d0121ce10083fb1cd6113c734485f9cae10f472d47c998aa12ea3ded38723d11eee116822f0d7d19d61e493b889871564885918c840321cc43c884b04020fec1fc84a108c9080660d84c318de080433a8ae50f9119d62c78e748403004c100802101c6130c637885f15ca19d442d93090986031c24187bd231a1ea479b91d506c61eea42fcc1b0f931f2442f467587fa0ffc33a858d1b551f2697687c8983721cc60d887898930fec1ff84f490e7312426188730eb21b247a391bd09064632439cc6f0ab2161c2b18872989331bc2ac8c490b0e158c63b4c4989860fe43ac8c4918ba217a63bc3fb07fe161c2b284f510c9130e6378c710ab20fe42618c7718ba1d64643887898ef31f46378c7118ee2202643c8730b0d31f626084c318de31c42ac820107f2158463e88730b0e1d643648f4709763d7c2648cff19fa3df2261cc6f0ab207cc2b18c7d0b0e1d5c3ac86c91e8e12ec8de8f5f231a321c261870b08f6216a643c3f90ac631bc2ac8c7d0b0e1d6462e8c7798ee217a63ecc6f18e221e2439c3fb07fe159427a887298ef0eac2ac8fb3226e1814290910a98e331c41fc858d0b1e32bc6568f7c98e30fe472c4c6f9096123c3f1c3f907f611923efc4811cbd1f2e3ef887f0a1a127c3e587e28fbf140428387df093e1f2e04f87ca98db0eac3648f4724fa46f2635c49310b5317636491f5097531567c5918c98931b247a384bb09963d7a60dc3f907fe4ea25bdc5fd017e2bb6932918c95cb1314263924e958f00fc9174ac3869642224efc5952351275e0b2816113bd252656389d702c62522426c06d20d5015602a811d08b2022a3c4c1ed251d1e1e1d486070a9619ba3a6c3af23b5) (ReplayFast.packedGroup 6 0xec1998da50556388a95ec4611cfe4a8c72182731c62468c955c6371d2d4a8e755929d8c6a3a6a944c5cd27861dd43b88deb1f5a107c3978e068e2318343884d158442087c2948d14a503003c00581d2a4e70d3c1a38156a4cb0ea491cd2390cdd49761df924d0b11494e389936aa49f3e34651524d873e462a922c71307d148fe1ce87130e2a3d0c364858903ba080a91bc3c3249943ee8e690fa854f00041534d078af6341a91ac3990fad411e0009046a45f07ec940441f8082107a731c5791cc5437e2ad90dea16f07ac85b4061887e0182846c5bf2765090e1918242870f01d41c34cdb88c2423266ac00119a933460008cd0990b00046424c518002314266bc00119ad0e860008cda863f0e8418f4259845609625f5d29b17d53db61d18f6ca42f34cc9c14cfd876633f290ac38326e545061e19140a2df0e648b75171873245c2906c001242d47ee1d4925ca15f00048574eb380023aca826c7130b353d6e8268f5b2135479e9259152a3b70f6c1ca43f9876a0fe26d0cda122f546e62b38fb2a35b387c34451a989423ff28d2c307266946762de82b4a333155c8515195846208cc7ce5193877e46268c591ee8c5f18bc89f4e19860e0c9a434c569211e127c35340238a9a386200fc39d275d00661cc89488023004400c8023003e127c24b8868a02b0e8c80a5185a4e649ba8c1c49f277d460624f8cb0a2f30954720459d8b561674307516d846608c46a0463b8c7644f28b3c64f0c96164a8a8c39d223b327c968425784aa095c94e4fef8d921c549b54d5b87764b546ad4da18e263d0c7a090ba9b370ec41604c5384e6314a14acfef1b420a546cd511798e20dbc9865109860e4c321f3d2ab07cd434e1ce907d255942ee8c892cf227942660ac91f89a1314346844499893221d284bc3a91f65423e2b492528d9f1b3c86c50898942185a634c6790c66161a14ec7a70f561be438e829d06e20f923f6cc690fd91b1636285429c3f1a1c41b908907d5350670f8d411c7a09c471550898e2a3d1c1cf913710ad421618392f0a0db0f4c8bc50519ed2166a825c5510ca24d7a696c56d034634b2821c7471cd23a242778dfca05f1afc8c4502b87464c12814c57720793fd62b4856f18813fbe7278295852a3882647cc8f1c7112de2bb84b719de015a7f1c6070c0a23427ecc49f11353f5624989a89fa715a47d940e3802a002c0714fb9a31608627bcc01500163de27dbc3bd26953e861df918b24a53e6e1ec8eae9f330efc9834f9587b2041410f4f7f8c1a38d27bec3d91ad5085e0cd82169ef315d4678810104413dde28385849eb703f40094e3b875e15748628e3b07d93c867a7929b19cd3a862b28d089cc712f40e084f89c774ed468f91e69c6b0e7c8874e19873a031483e93909bf3159c2a3869f8d3e4482400c28505ca3e0c40082b88de30e7437880209bb7136c8c284d69b7b0f046d5c3990ab24c126b5c5751d5e004c1114d2d877e4af410c4d2b8d923de425d4d29869e483a15ac02f04e201647ad9084854f0a9c15a83949a4715cc3164d21813a025c0134d1f8166011c0094d1d9e9e34561bc82109a1f01d47e84d0b9cfe371408e8d549a13151c2c2416d897605b48de4d078cca0f747bf47958ae2423a3a9c75309de1e52682c5df05b62b0c13446ab8be202d605a84748027004c355474d80261d32681c013274133fe009909882f3004c0bc4cfd80264dc267dc013273108de009823699f3004c91b4cf780264d6267ac013248933ce00992c899e3004c8144cef802647ea676c013247d33ae009923499cf004c8ed4ce380264422670c01322cd337e0098fb699b3004c7dc4ccf8026445a662c01322391e4600987909983004c7fa4ca380263fba2d6c0130b59009e009802686ef01641bb823e800f001c3294c81825e497a634cc691a8e10dc6a24c6988a2111472b4c678962133e2a884ce98b3011420a4c498b9617246964afd8002139c66d47998f523cdc8b547278e3a4b42374c6070c0a2c52031c063197d03ee02d844501f508fe02c919880cb172c3ba4063995601944eb8c8907de1c9c1398799047e2bf49e481ed03de333465e8c9700c6320a11fc27308b6111c0178d0b27a6347c11f9043190204c4253423f8dd21b7c11f86310522185468e4afd8cd23184221844f18b2315c9e98c690c62319c2e0860e8f3309cc2e785e50ee61dc43bb86df1eb21ab43cc8ccd189e40bc9e481ed192d1e661398059005e1e648cc8431058a045c7f1472787de199403286890afa275c1148c8915fa32946668cc7197a4a8c3208cc5189209dc627806d109a4f2409c8c8303b23e6c3938cae9893172c8c0880715d233043b94afd8a6e14f46518ce318924f3c57e8d0a994714dc29e8443089e116c6518c4915fa3162624c06d279204e40f68f9b18924f2a651cce119be314c03780452755321e000827504ee333a032ccbf00ca321c0008ca5233a328a161c12d0585330630d876680cb33040328cee99830194675845519d9322600085b50b623362643d2e300ca33cc67740658a6e14bc33283ef00c92bf67d48afc989314dc29e8afd89f21e1240ac00107220e0415c8f731029275e0008ca292af30fc3108b8892ab010403581e90145254e3a48f452439252624f8dac853708e414d48798026036c7bb486d93ae2522427c84f10da)))) (q (q (q (ReplayFast.packedGroup 6 0x460a0cfc49f2775047e2a590ef2241022e18386be80e714046dc401187de46b403983ef0f8600443f492ed1061004603987c30fde4bb470f87ef0022219c4048cb122da1fe403e909b01da1a92039c3ef060205141da81f907de387c344866507b63e12033c6050aaa01861e08e3480bf0ed4160405b873e4b4a02ac55f19b23d32018d06f09e900b61228236805701740569044800b3a440168e65000a113c7444005800a35540188e7300b600ac02f40319caa3a441368e891d2200ac0168e65000a355401880491d3900ee42d8222800b395474880551d2e087401580051d2200b401d8e6480ab468c71880551d363aac7218e910b9e00b4732803d00563a740248e8880ab3a440168e650056001431a8e7f007704e42308e89251239ca015c0051d2200b40158e97007635542638e54807700ec7218e911996333413b8e5500aa38c201dce9104ea09cc6aa80611c6100ae72a8005005a3a440158e4304ea131c6aa402b9d2200ac71882771aaa3aac0fb402b9d2200ac3cd81f6805700b47328ccb199a0054005807300f6371473990ad00560aac1508da51a0a047c01d402ba15a092412683290b2a165c1698269051e2b0a002c0051aaa00ac6668ccb1d22395413a8e4304ee38c402a8e970c623a6c13082db220e002c2028347069642b485540558b860ab489c824b001a002c197832904d60b4c2cf828f15863f7a015c067033e39cc0168e65000a35540188e910eee1ab401580551cfd00ae0158da51caa04dc253402b9d2200b473280051aaa00c43b98fab0eee1ab40cf8e731ca600ac73f8dc5204e178472180590116045c253419f805a39940028d5526ce3a4202ac0551b8a42fc94e4067805a399474885b3201e17947398e910b9e1a3a02fce91005a410473240059d1200147218e91109a37ac72a8eab1d36017c73985cd005a399438f87211f5a1cbc8308e070586371202fc68f000b017c71880051d2e01868d18e54800b017c71880431d2200b473286371caa39fc00281391ce602940308fab0076369415592dc80c3019c396908280bf3a44139805f0ee608fa02fc19f1ce601bc72a802d1cca00f474882731f561b7c2188291035e1dc47ac83f31d2e277c02f8e7f1ca6369401f81330149017e1298cdb204e371402f806087e73a44139802d1cca00f436f84311f5618248d741af847e3a420cfc02d1cca3a44139903f1d22019c841411f8d6a3a6a085c071035e042a030ce431d360fec2ea402d9d22047c6aa819f08c639fc72a802d2546390a016c19f005a1ccc3bb85171c6216d42198273217900b608f8d55033e118c73f8e8908660fcc73985cd005a1cbc0308e071b8a107c0968e548a2f067c08f8d5508c639fc31b8e97234e39521f9c11f1aaa117c0cf8e90823f3a44016819f0866047c72183f31ce6173474e8e890a2e38c413b91bb0ebe077c3b88e071f5a01dc1a78fc31fc1047e08f86ad0eee09d40cf8433047f3a742d890bc823f016413a819f086601f428b8e31047e047c22e8e891ce63a74395875e823f39fc08f8d0a8a2f0ddc01643f380f6067c22e8e7f253a09863cd8e54833f00b40cf83771c61067e1308e43033e355428b86af005a013c74483f31c0e3ea489a808300ee0d3c2ca8fe1083215e426984f48a2f07648dd835d20de39ca130c19f1aaa00bc3578e9d0b62016413081d91d12116c81a90bc84c339540cf8d5500b200bc3578e9d0b623a2422d90bd04c21dcc19b86df07de145c12043f388b6077c4a6419f84521abc016804f109a404483581ef1c86381c029806900de02a46e28e731caa0fcc9e481331cfe369421f8061015a00d44a6872d033e3fda357c02d06ee38c413b82731aaa213472143778b8a43b20fbc6311d3500b672a8e911bd6332c74481f71aaa116c0168e7304da0ddc71890471d3a390c2d882750d5d0dde7488e55005a39cc1368e8903ee355422d8deb0b6a09dc1bb86af1c850dde74881f71aaa09dc72a802d1ce637ac74481e108b63ea403d81f10f36253474d845d0c6a39fa136c5cf0b92390c74d807b0f3500b674885cd1bd63a240fb8d5503c2116c0168e55199609b471880511d3a16c4264877d1d5a09d47038e4300ee42ba136c1e1237507de74481f71c620ddc7398e910b9a09b42da8e55100e1ccc3bb85e504e6390c7558e9b0c6a18c473f91871d2d201e74885cd008a39543978e0720223894231812d1cfe01846e243779d1207dc7188deb1d223954022826d08be01bc05281331b4a04b46e280ad014e16d401c82292022381c0a3805d06ee09cc347cfbb1c850dde403835d0d1e41bc3b990bd1c8509b60228e551d2210cc22184551ce639fc03793aa83ef3a2472a8e9103ee110c22a8e73000a39fa0fbce8903ee39cc22f8fda83ef39548d18e971d2207dc10ec6371cfd07de74885cd0b8a39547588da5008a37ac23181391902364c0528dc51c8601ac115826d1c0d06be087821d26e9047e72a811f1b4a02cc09481f72555047e0768cc9035e355422c811f0c6a0dda0d7ce55025a18d474d82dd035e3952263ce890866399495e8e7308ca04e49648e431d563a6c2e684c7008237ac38f87211f5a1cbc8308e071b8a0b6469444c79b3238940ec81ef1c0e38bc2638deaa59317341398e310086468c7128e971d3a381c262872f1c5e1cb40ee8fab1bd6) (ReplayFast.packedGroup 6 0x211c442451fa1ba152c1fb83f50a3e2014421882303ea15a41df870b2099147e36d854b07ee0fd43e081f50ad21c2c28f87130daa1edc3e887e10b121f3627580048f831f3428388028f6f141c9ae88408db740a40cd854b10721ffc1df85690db51b061ee877c87e31b0465c810f07e21edc8f2820f24ae0e5c39d8c9b10811ede44186830e7620f2360ccb9021e0fc426087b70d820d8c42d88431046478c1d28fd310091ede65c810f0e760fc2268cfc709a10fc643583f110ba140443187b70a9631dc3e085690ffd1f061cf8ab90ff51ede435868310651b064248683110a140444143f1a3ca20cc10783970a960fdc1fa83f103ea15a442643f1a2a602fc10783791f7a152c360915d07e11b06360856510e11b06260854b0f82083c1cb83f707ea127c4a4858706e61b02087c54b1972159c08788710a0e140457787b710de219c3e087c5106521be2b3887115de21bc10783971f6521be438850110dd1f0642e87fb0f821fde107915306f60de406d80d50fed2bbe28387da8f6f0fdc1fa81f50f6e0f3466448499082140441e47c5873e0f042b381898a962522087c18924ae062443787c5037245748af826906f20f6427d8075021e02cc108881b8a5640823e2c3630ace152c3e2879f2242206a3e2c3f707ea1c2c0fa87fe82fb05f40b8913b0d1e06f404981f084d309a48af817b02de33c20c4ccb90fb61444286886f0abe159c2a583f707ea06240fa83cd15de1b6c385819b0eae161c41c83af1f4a13ec4248fff084a1a3c3e24189896a157c26d81890ffe12d42bc932d1a0a147424c48478abe3d342bc84b502ee0624682851d0932009c21288469a0b15e425a855f03f208847a78d1d09320e2483d4cb990b232e466c4d03876a43ca134c1b922ba457c134838306f204041f693510d1d32e62a5856707ee0fd465c47c5893e1f1267fc74d044533f61dd8db890b321f442d82c310ee216439dc4930e7533ee99c912899eb12f40e0817520c533ce1da820a8fef4964678859d043d122e6788d1487e30fc41fa87f709161fea678c10101fa009a677c3d9099a087a676cce707aa157c10f8f4f037e14d4347823719c5339e080915a997332e43614ce387f641a2670c3af07a21ad266fc3d1046a424a66cc2c310ed0d0e12a834290cf21748f287d485870b0c4334ccfa13642fc9044ccd8d92426425d4ccb8ae240f2664c6db198b13ac33b4c6980c6150a161c2c310b131562148fd10b2a002c20b4aef873e2ae61fa83f703ea213637a884c8e570ed479c80d907da038439549df894e42424a6c04500de028a39dc3f107ea2532242c5551c690b0e16183f107ea18142aa839f226e1e9c39d848509222122161c2c313be12847fe86811572219c1fb83f50a8a157443e856b10b21fc430281f322292ae64ef84a10aea185c3f1868110ce2ae4295855d10e2458c77b90210fb61fc4869886e957346a44efc9df0f8925361cf85551299277e4338859073e15541f883f5092e2536302910b226d0b0e16187fe891744a430687a70e76122a36dc1f507ee0fd429386db043121ee2ae859090f3155443ac6051c690b0e34382c31071216e3418838858707d4340885b0585213638a917a858721f442682c290cf1a1c41c485b8ade21f242bc60523190b0e1fb83f50586149a426c55510b1211e2bc90f690770cec15a4837878209f41cd902e90632bbc3048ab890570094414cfa72029147e1fa83f70de9133e2869121099e1ea428f873d1a1113961cf91f724ed08de34784e5017908c611b8230902705bc347480f808e4c440c8480b8aea16941114809a3aa143462a40258a920092403c1330ffb0a2c05e47f9804e063c0ca80d926891fbe1da82108fd30c1c89347df850a0bba3ecce6f09ce3a123e1c71b0e7a1c4c7a083c10ace152c63491188f3704141744791893e455a370c32300ab1b841204011802201523bec0111eb51d360088d1e8e6700447bc44b7802212da397c0111a411cae0088f7c8e3f00446b546b580223c82357c0111c751a3e00888788027004400945e580221d322eac0111a0517360088cfe82f300440bc45b3802233f22d6c01119f516ae0088cf48b4b0044679459d802233c228bc01119dd13360088cec898f0044673449980223382202c01119bd0fee0088cd887e70044667434b802233121a3c01119c50cbe008879084d700442d64027804e00464058011232909a6105820d06f208d6294822284671574811405f899a017c76882711b19017e13b82731ac500461f7883704d208cc34088750ffa0efc00882350fde446413585fd00bd0b3e6db8f451e6109a616782330a9609a440783298c0e4992135c54b221a203a134c0110b56169417987f2846b0e743fe85691f66215a119c87b106e0f041359315002208cc11a83290c421f6440982f304d2203c3fe839b23a64b4c389906d10510ca641b887b1c3e0f0443a85670cf21ee4161c71d26d509ae41b826b10f61fbc1ce82c3059f387c43a42c38ace387c1e080110fde15346d68499108e202c04f916c84d7387c43d83c1002209ac1cf887507d2203c136c82b0e2909ae2ce805e84d308cc11a810523e1098613e82ce84970e648c942319076367202fc2350462037c02f423f8776443211bc82d10761f7a10ec3a92252183487441f78796460a0d7c3cb0a96)) (q (ReplayFast.packedGroup 6 0x3aae06c8eaa9c7738ec5dd44cf82ca133a756c31924c1126e24d849518193aae07084989d3b14b405e4e9b9f7642fc7c84e91803a12f48684e8987324b426ccc1bd1b31345606c8d149cff0ed429584bd0fde0fb407081949ce721e45d64e65978e1c3c5b84e55892a30a2721cbf522422e8271dcbe3221230ea718c39f26f938be1c2929b1981387e2bc83d91e9e088c0e084cc9c0f12545f94deb8a8e152454b4dc58ca213926d2c2550679367693580269b3306cc0134d9381b202f429687ee9ad703642d94d5599b2457c0dc84fb1cc6408403a852b004e02cc3f745938d3a164a040c0810c25348600b800b0329347e4df850d18890c5618a8350852f1bdc1cc83bd04fa0a5c9914d1581c2009a011c3c1004507960b281e49a17021c0f34d0980ee2122353c5690d4e423a393c3990e4d33fe7c783188cef3e6433b4b95a53e3e9c012487d87b20a141da8cd9007633bc266859d25423d3a01dc1b102de00ea42dd28d0f651fce1d182048fa30bc414283ad18360ae42e190ed0fa1038e0718ff88f171fcc343878b0fe6216c3408bff122e21f45198b950aea0f647a78107044616741cf872b02f62a043d180bf184a2d0c14e913699f30de49254a778aa21554615485b90b618b44ab8a769573111c22d8e6890b71a043f9c7f3187a216c5ff89170a960e7c24f93bd1541216e55c8bff122e152c1cf849f10b52ae63c58bff15720eec9248bde99b30ed49a1433f84b20cfa406c605101933267c491208de71bcc39b4cb98d321cda3f9c3650f151d0e2a585870e8644a234ac56915410aa634a870c85430a8415483948b4316842d387f2950318143038b3a91070efc43c486b8aa24ca23c5ca81110621aa39ac3c107762fb2329c5b70ca61e2c39a4c918cce3f9a540c86b15020c5c3408b94977b055c0134b9595722bbe1e083bf15592ae61cf83e90e2a3d1c89b8c2490730efc41c4a81862e2a04395886b0d02245c55c887d90fa0f0493a8c248e5715743954ab99456019c51f4a8190d60c5c34089570c5a0f8453bc3011ca1043e8bb8f708057043c0154885821e459a12bc10f04ad05b6087816c8d37043c34d4259821e0962349c10f0d25002608780088d17043c345470d821e1c3239bc10f0e6d1d9e08787668b27043c2c94735821e1cd23b2c10f0ec91a6608786988f1f043c3c74883922e30943b58b4290ff1a0461f480b876a202a416c3cf075a0a148324231846220b243ed2ed186521de0b08163177919c62a886510ce121c6310836d8c0a125c0c9863d06da0da47a9486f9e6646f2435cbff0d0e0c5a433d0b90d221e8a431c3b3101521762ac909e862f0c5c61e485ba6fa30fa18bc917093e0c5a418c54b06510c5e41883170a4e30fc612884f873e064c426c619241120c64188bfe9093494438781d290834a0467c4831987a1a0c4da8917109a0c5c420849f075e20c496b82f1095236d44248109098d21266a48e75010e213a418c317109a245c42083af25ae127c48b84a90c2a352473c80871061210624f884905e20eb451987ad0eb22102424c84913da4bb459d4859892a36ca428c61910a12136341891706c2127c4268bc118660e944ab90f0909b159c4268b5d1702214e1d28fb2909b152c1ff4849833e159c8f68a3e90872d0c57b8239176d21062a585870ace30fa18bcc3d122e152c5508569062e0efc41ec39f129120e61dd8a80862f2ffc61e8683107215a448b8317107a26fc2a5849f033e471c4b4483d862e20e448b883d06b6152c4208bed093e0802420c54b093e471a41ec569122e067c5a14839922e1a0c41e8aac904f1eb43ac4317922e1a0c9c583171082210c41c87571e8648744138b811f660d4c1d28b5c862f29ac0d78aac854f3e0c15c8801062e0a9a421c67512f5210633a8b94907b20e43ac8f47107a0e941b08a76907b44dc54c48398a9620ce2b3887e904f487493f8b68904745147ef807720ed20661ec8f9b044606c426648119eea3da48e9480b8aba43141f68047100b0f5440580b31d5d200e0e88df48fff0f0479e90e68ff705443f247c38f861d223f8c3bd1b591f9603b81d28fc30eac9be47db80ba03d43eac6c91e8e043c1d585590976081489b8147006642a23e8d00b09b91f3e1e683990f860fa23e0c75723bd149e3e1936a87ef32448ef43f5873e064a164c7050df60eec12a82c8821f21643e083650fb63364087854d0a4e1b4484f87cf021e33642a685270da20da410287c10ace0fdc1fa91650eb2161c0f986ff0f521f441a9927d10311f460878cd90a9a149c3688369040a0f1c2b383f707ea45943ac858703e61bfc3d4927d104d1f3e1fb83f519b2043c8b287b10ace19e42a681f30eb2161c37f87a90c6646323e0c83919b2043c1fb83f522ca1c540104527821e33642a681f307ee0fd42b385268e7733c47a746db873a462228fc1b920510fc61e8857919fe2b92161c3b501be084a087c2c310ee043c3f84373841e0de48ae410f9972043c1f883730db6147c286868311051b6e1b986db0fa21cec3ea46db8a1a20f439d885c86e70dcc341887c8a3f1a0c3f243738a960fdc1fa851f0db61f943e8857b07ba1f0435a87e1076a15943e7910d0c0e0dcc88a46db8a96144428386db0af60f7435a83b50f82210419488108f8315ec42384b50f6f333c27a46db90a6) (ReplayFast.packedGroup 6 0x15f40c48313096a15dc814908709ea127c28b807919e6102c1ab83631f7e1372264c05702163c9c24f8cad138e273c1de8878821706240c8857d02161a24240c3d90af212d4332909b24a213343db840d22d1042e0c481910afa1a241ab857903f612d41d886650a3e40a484d83dd241213d42ee810b249641741c58f64832313242be8191090220cc3444b7b87820eec5424833a10e18648c0839d21e22a52264c191090246041ce818909921e841f48a690776127c5308355101224da264c4810e2a1b242c5854d0e361cf48c0819114ce127c54f83bd0a36132488947c5877625c22d4c3c1077a2e320c8c19109020e742a6818916f61f1441985a90eb21b24956849f06c64df44dc483386ae1f141ce854d1066127c1f4937d07762f8a419c50d0a9a1c543648f470b160d8c41947c58f8a30ea5bdc189076207ec142909b210e028c084810705ba00b479f8b7b05713da61dd83bd16c9367e24c904e90673da44d9419189020e740c4835703223bdc64a818906ae064477b84810a9a49d44198c28832312042be80572136127c2548da7263e3fec63b8d9f0322031c6ef8c2302c626a27b4c4c924ed120624684809ad7475c3b14481893e062402b851b146214341b1892e8313062447f818911d23da424084a5118246c41df83992052066c7dc448180ae062445688e91ed212d49cf821522e635ac47a83bb121a466424091189ed3015c0c488e9115a4c2448a41898312015c6f7ca1d107b4bb45f947538bae1d4a0c4c49f00ae37bc41e81891e4f460471bd2ed152906264e8856907320efc0c4483d9bde38dc2a68f270ace0f0441e4f278a9a3c9c25a91731ed22f8c1dd8f71a4ea30a27b4c51f25ea4bb44d44f27a6124bb46114e379bde015c2a583991e4e38dc51b4f278732482430c8193144d39fe9248a129bdf015c5028def07d538de2b383c1129137be38a86c924de2eb26b5c8c12612245425a917311ea0eec744902b0e36226c39e851f0b0e159c48d4cf3896a12ac3448577205213d403c8c999cee422c7e78e7b0b2a167c318860f1cf130260798b70837b13e427a81bd2115263e6048ba925e6288a4aac1690de123ae85a82bc917b18c473d48af8ec61c749ae489d881a11a244bc0451fd9224645492f311c9222e0fe92be9113011402781f0853f0c047244213911222bc44e816111d5015e1da91b1053e015c2af91d902fe084c06c8d992051142e249890c894b15a446041c385120afa051c665050a476a02bc29f06ba0a7c1b1829f236231dc2bb8665076a07e4051926b038606cc68a8cd9198236646c9811107b6015c311859905ba183c7c140a3853e46c463b80a3094a32642a588bd0a1615a42c387591e8e3e4424dc60526510a7e8d8849b053d20ee2ca841a853f0a7c05191b10aee35ac448467d857e0af40268cc0853f028c41d829f0afa12a44488f2702963f940ca804108d90a7e233852b10760ed410580a326ca46c40cd857703f213d403c8d1502a223fc4488423053e4974445429f8cfa19fc1dc829f118119f6332867d24c238da2ccc5950b3120ee8d89209038e07041ee85770cca07e42be883b112e3c942548f690bba3dc244bc0a31123225c252483b9d5633ca396c853121d16662cc8597063238da252c57d095a326473a40a3a3620ed4051855f23b240a424d817f1b320364109449ba05215dc25a84f500f2157c0c591d9076a119c0bb87f888cf0ed41f6433b8ad24d520f4c5771e49028e8d883b50afa028c19d81bd03d10cee8d880a309f6070c03a806f00160cec7dd8f790afa0a4425280050fde36d424d8415055637ec71c8d491cb2389c2ec85bf10750cee8d883b50afa49ac0e181e98366345410581b31a2a31dc2bb817b03d236646608d930222015c25482dd2441070e2bb8f7909f212f47be40a3a36215dc1da857d1bde070c24d84a51cea0cec233820b07da377c07090b90a56396427a889100f2028c6a444678aee25543488e5908ce01e484586cd1f7d119e6a48e75000a0a4427a8e670a5639fc82f87ef06361cb43a686df1b6a42347e3433b9cea00142bb8f7909f213ec6fd87ef097a39fc7dd90b91a2a0d5c71c8e5900de0cec6a481df08a2263a0e1d1b10aee0ed46b58fe708ce082c1f680d901c214ac27a80791a2a070c7fb90810b5a0d9a7fbd2e908d9019673a8e591bbe019473b44678aee35ac0a584671fca3c9e1ab8fbf084a01ac23544678aee35ac0a5866503f2119c03c81cd07ae3c9a233c41f08cd3f9e2be84a89ad713e46b58e7e9bdf46c42bb92091fee3f9c75581c7211637ba7f3cfe709f53fde8d883b5209e3aac7fb820a9d5b41c4756862a9fef46c4904857707ba15f48278f250bba12a40e38e630cca07e47b48f719fca0cac7b84f699cc60f743328f2788da0104660833103293c967558def9ed213d22ddcf271e4a37bc78284cb0b7619043704fe7a41242fc2104fc78556389a7e1c5f51f5b02e423a4fab8396070c0134fa98ad22a527a9c7611ea518f6302863c8a17243c2858906917b22f428588c2923b2284286891c9ad713ec7bc84251ad61fba7c8c901224223927c2c4fb1ef201d47becd150fdd3de629590a69ed314ac3f74f5b913623a42678914865b0e2c1964f53861e0d42799d00b08d13c86930860e9da30f041e593969d63071c24c8cc10179))) (q (q (ReplayFast.packedGroup 6 0x246a240ccc109011b6e1e286da9dd7153491f4eb19dd649ea6b9c3b51ae5142e24f850a865b0ec41964ea18a023a82646c50319192dee1df8b7a9d5b038c3c5494d88be2532203c069080d364e14283cf05e232a41d68d9284af08b412b429d87360a721f3c39d07cd367e1df8fb890db07644364049889e012263dc3bd07762d8a206c3bd07820efc537405780ae18447c2840d18f62df44d48a950a960ef41cf87c3249a406461485890a1a15dc0cd903d1845234607188d0851b152c146440d9f0a103402b849f121910367c28c7b00ae10345be87c3185110362bc81fb24120f747318fd516fa0ef42a58749221a1c5459b86c9081a289c3e8904f076a3c948b184231d5910362a5910d166e367c731801f23aa056461184dd26fe40a42068eb09cab395448d4f858926015a71dc16120b535ae8f48b2c98f7015c5acc49317e523861ff8aa480af238402b8569077e35ac2a585870eae1d643b18f431e8e1c7471d8c7b0b3647fc5b1835716b138ee2b4854b0b0e1d647a391ff12e935ae02b88e10a9615a46b585869c3f051c015405780ae2a5402b8a671b8a23826f9c50d153d37161de89938c0a4462144c287051211d24b8c8531301238602b88cb11c22fcc4298357174523862a580571196161c3ab8f4311c2266a48ec9cd213e29c2470cbc71b6e2a22465c5691511213e46588db13262382244c7432252183429084888efb26643a189608d9f247428d44c98a92151c4d541e984fa1b3a02bce1f0992015c7188c2880af13245be84c91c3e0ef402b810f966e152c886405787ba132470f81fb00ae26a408783b50fa2413c904916303823ab42ee81e8821f367c1de83dd0cca15e40fd854b144e40ac4048bad184612d490484f50bba417408744c99c3e213c3be897109922c245c689938ace1d0a264c549132635ac2c385670992246a4c9c3bd1f0a264a4b8c77d1c3e213c4b88b090ed644a446e87ab0fa21c748b18f691b8925c63be8e1f109e25c46f983bd07ba15e43e8904f21364a6c0e080fd0d1e338c71d851b0a1a3f1e67d8b409c771d643b18f470e3a44a42cd8b1692e30ef44b2860d22311df670f884f0a92015c9a787d122c61df477b899312e2371438d873d0b0e146c2b393609b8b166c7988b5492e325e44b78dc512e1264e8b187d10a92264c71d85670b0e1d8c38e859b1e622e6a3bec057219e14bc1da80df0416458c3e881fb07ba413c84d877d24120704026804f0b323ab4243859f0262183c118484f909e15247e385a9171a27e42b393809f8f3f1c7188a369f8f0ef47dfc60506893ebe1ff89b89efb0e749684e1f93363ebc5f98e1f1806159c3a18b2d00ae4d3c3e88cf49c3f3ebc4cd8f7d01c6387c47f4faf93362fcc50e83ab226e18147d988090f5214845fe8f371f27130c25d8f91880247d26cfc0dd01ae367a4c9cf8513253e3e24c822293271f448b18cfb132626144d989650ca20c1c1da80df225e3e4a682c39b0f4114762bc84b51a0a1474080812b19c533ee1cf8cfa9f0b341407e8101002134162af85791a0a036c68e4f7d8fa2458c2bc83dd2136413c94d80fd03821a3c6718bfd178e44245d14cf597fa2e8c286811e8fa315e467a87d101b60354678849904411f462bc8cf51d36122c24c8cf10fa11b3e1d381f3060e1b3a758ccf11d613a6e1d98187041538c62a58e309be73a6c2858df29eb7244c31088da9d3b2374310891a9d37127c6f94e1f90662dc26f9c0e30afa0bfc952483397e6452c59647d19e9e0e1474e8d1c89932d1c3b58c28851b0e7c6dc40e380ae0d9402b836100ae0d6c4198f5b00ae1a0c74d83cf05e20a1426483ad0afa12a42858cb7196a0e5414687d11be63fa47c280e290673d6c02b8e9b079e0bc41d6857d1c3e2b9441987d109522b1a7adc05706c213247ad4f6587563eca793c35d24f53bae16b834f09f501962a480649d37015c34184c91d35220631088809d7b3ebc27a4e9b8a96142c46e83ff12353a1e7ed91dd0575385e2498912991f323c6a440f19d7a09cc77540ef81e203bc34c4df380e23f026c9ceb30571070e82e81c29ae73ffc68a4cff850e02f2315c045008213620e1c1c30c5533ce24a8bac99470afc63ec5170c1d2c06580895898132a940798b8c8f2f14ac29484f489931e5c2be84c88d6f165435b44a58a7e1292419c28503f615e42528e9b09e9203e041926c899731f474384cb1cb51e5e1f780568dcb07f43724487a19a0af2146c3cf075a121c40b87971f1e3e341468ca28f2f0f3c14292c3090e005c67f469d9bda360c0ed8e168b8711a47998d2f0575145e15f85c30571132624f92a4894b14f498c83948903009c68a80bc862718845524247850e364a121cdb716c9062622d844f1ae5019624983fe80af015c47f91b100ca0f6c3328673050a062414884e30626421c28b8247000a15f424f84a91c4e32d473e8e77066219042e58ddf0cc2090c34e8796853f04446dd8c091511019602b806511fd042e232804508d5019624f857d09520a7a02bd1b10216015c03284a5273e142c171c48d0b0d01960c483130992421c28b8247000a0a1408583b100ae15f463b909b1c3e120416e82e325160aec15c85c10952203c2858d4100c91ede8168df28993042c2be84a90a160a7a0c8c4b509ea01e481e410b8afa042c0c884c90d12) (ReplayFast.packedGroup 6 0x2342048c31d0d060244071818b12262a7459f84998ad2067a18ec18b0122159c28593bb093102460c5831d00ae0bd40c58f6306c2024430a8b29240e2952594c2f506c202441ad8b290f3e1e1c59b4f6383162a542a5856700ae062c5138f6306b62f4c6db81a10daa49a41d58f4725ed3d8e2b38587238e1d647b18b369fcf2e648b58a109fcb273c84f8a729f73258c44c91571259224e39c889286e318241b84ef590ae28026c9c4af0e15062e0c5850b1dea062e0c585790fc6015a3bec6c91fcd0fc61cf8fb286e30e6c9a5837107e1062e3be818b127d25c611c8ea88efb1df42498ef48efb062c7dc86831faa25c42a485690b0e1d647a3849b0ef925c602b82f30a92062c7dc8fd50ad2161c3ac8f470d06421c3118a5312e20ec424d8d9292e33f5434185490ad2161c3ac8f47093625c27dcc18b0a923f947dc84930ad2161c3b1871d01c6259441a899a9f733f942b4818b0a923ee44d191df1fef1d647a3849a9f73062c7dc87630e3a0f347f28ff712ca474c4cd4ff783163ee43ab805705e63f2c5944fe58926062c7f28ef581c615f477a4fe593723ee43ab805705ea0d6c5944fb98ad215247ea85869b271eb4495418b8316038c2be8d93092a3bd625486150c0a39e26c9c18b0a16364a67ac0e30afa12a467a4df38782474a6c9c57d031612a40718cf58c2a2e7e7f18e7896533d047a192db2176066c93648b58e862ca2451c8a301a222d2529c3b501be0bcc7c1860f0a2f0ed414280df0a2d168e3a18a52839b40a40c88e910399062e0c58057173e168c77a90870c32124c1fa43f987a60ed414280df05e60d5c1fc82a70416000402681030dca1fe25cfc5490eb23d1c24d85a3831637ca0ccc0ff0206009a0c5c56923be1d8c38e83eb031606642b48b9f0ead062e2b491df091a062a153c3d303f20ed414280df05e60a9c2d140cf8536033c015418b9b2606640c5856916b20d5c67a418b8ad2062c7c24faf876a0a1406f82f323b20fe487c8f829f0b214c5d14f25943a3bae3ac8ebd9e8e215a6c9c19900ae364c75e8eeb1dea421c30c89d1073a124c0c94ef59fee477a775c8cb23bd3af66c987591e8e3e126f9c1991511364e0cc856923be15243ac8f470936215c50e491d8d922734852891c973f3d0c6db8bc68f330e74775917a8e730eec8e9419980ae0bd43cc835b06c2024430a8739033237cc3028ef4833312d42af93a71602064426b80bf0ac6066239cc56923be1d5c3ac8f431e8e36dc8948b2081230bd404841998802124c8ef87590e7218140cc4091850a0242542c2f5050a2a140484b01875e4e9c7ff868e950b037c6c947c18eae1d647a186c91b6e3f9a3ccc0570d060bd43cc87c113aa159c7d9836113911f062b48a850f823d0c6db835b212e2792542c5690d060f3c1428361150a214c5064a858ad24c3c3e04799950a1a0c1b08f650ace40643cc8a7a950b0eac7e949c58eae1d647a186c91b6e427c5cf48e1817e364a427c4931b6504fe09f8141007e03a2423c50d18451b3e9a7835b06c21b3a406c3ab26911fae11c821c8d9f2aa453d910915090fc68f480d1256102461d780df07f24c749e0405781222df42a583f10122015c28583ff063912660718b3687e30fc4048831d00ad0fc60488b7d0a96024431083cb0ce618b402b84990226099c24786111faa2a541e8857904462b940e08cf1013635440f08de707e20fbc0a144998122015c4d4862124d206841ad8bd289132aac7ce431d8d0630a2048c4930932024406485490911024618e809101c6015c341884e89330c7404880e316110c76048854900ae203418e86a722961a0c07186150c0a297c976857913de33843f58e82863b2034071868311ae126418e93bb0f52158c9c4873d19c21b3a288d0050415126689488d6848703244e24231a252297a048c51100ae23841d780910486299c1e8857915ca458c07e82230fa21ad424c81c10136036c10893c10a563f9475e884705ee04c430a823091c30244121805714ce2b9447081311e49238602b80910d0623847258b870a1a24944be83ab2371238628880570486024453383d10af2088c57280fd0932026c8b184b51d7a211e8f98abe8123090c288805716020bdc30a8faf11c20f442bc8ae52536211c11187d1026202440e093c11fca08c27d7c2f70d063ebc572862d02623ee473d4b018a22015c341854920560d6c47083d10af22b9442380fd04461264725809b228a47cc1ff8b0091c3015c34182430a922382815c0570d06090c2888faf07a215e4572916301fa088c24c809b228a15241ff91f315f53ebe2a48faf0b0e3fde2b38aa49f5f15243ac8f4707fe403a7c2c85713a12c3e8948b0e8487015c7c285490ad2161c3ab8f4306b6090c4bb4f858a9215a42c387571e86015c3418f851b6e0d6c1ff8be28a23015c2be86831f5e3fdc251862d1cf60adc28889769f5f015c3418ff70a923ebc4dc851118313fde2be8ff69097212c4a25019a61629ea80aca19274624ca4e4c3ab1391403e42b89d48bf317e423a49c9874a27227fbc4a31ce93ebe1e58267056e14447d7484b93aa212c53d4fe7943247a459448b1818e03244f4431d91620c7446b4fb98c4228dc18e8b468bf317e41ca4f858a923e125b6cb6d274629ba7c2cfaf12ed3c961f78e489c0f381c47f4c099812)) (q (ReplayFast.packedGroup 6 0x33c332854900ae0f5c3c588f10a0e4e8c45d81fb07ba15ec827929b2426212490c43d7819e152402b83d70a36159428385850eb21d6c7a3807f1012069482786b505e609bc42881e700fa0f740fd920d1ab11ad61ee81fb0cca1ad4142810511c11ad613785490a36159428385850eb21d6c7a3807f0d6a214475f81e690a3215c4ec480990ae283a35ac1a5178d146e4048a1e87af0ec42a4805707ae0bcc0ce8b590a0e146c3ac85070d6a4e8c48e46b58f5a283a1ebc549033a159428385850eb23d1c1eb419d8a92124c0ce41e5907e033c2a4805710e621441da8bff0aca141c2c2875b00fe28fc47888e5034a4e8c0f288bb12020f742bd86b4947f15242b285070b0a1d647a38511178e4e8c9858a7083172d840c58a7c8a23037c1da904f269e4a0428848518a922ffc2b285070b0a1d647a38850907f0d5c41f49c98d9249e21ebc54910ae2722122c6650762242c14383d7048a16949048f53084127264fa818b1399202624988570756202430287a91f66301479b85211f2520fe0678057107e15944398f84916b033c02b883e90e71a0c0674851a6163bd241fc68317fd1e6e1cd839916391cfe1ec903e8d9f0ec41428873245d13c632e8b20819f15f4067837587c21a22193c641064d0c961cc823925ca0dd419244778eb23d1c815431d8e7e11da102c6e50329033e8d880cf040a015c3c584f106b62bec2a485650a0e16143ad807f063a2f8a278c0570f1612dc1b088ee896f1594429431d834a342a102c0cf04090a9e32e84f0840b081402b878b0a0e12542be8231895239d2102c0570f1615242b385070b0a1d5c7a090db06b623d2100c0570f15033e10280cf1806015c100835b0b4630fc2b28507092636cc5a342018a92015c9c5835b0926080428385810eb23d1c1538a850462152428393a311690a9e9c5854906b6124c10085070b021d647a38b6d03161b3c1534201955a08045f642a78a9212dc11840cf8a92015c2b3831d019e124c5ff85070b021d5c7a09018833b2a2c1008bc8819f0c742b382050a92015c0678b5917fe141c2c087570eb23d047a3861316e20414153902a819f152458784930ace045c2a48a8b107e0f348ef83ff06761d5c3ac8b751e861bdc7e592db165e06743048add06ae033c5d245a387a2037c86793c10a524a6c7f08222863b08142b3854900ae0c741ad849323be0ffc3ab875b1e8201fc2d1850721b62d943f18f950a52066c7b590928b47124c2a483ff17120bd43f18f950a52424c7f080770f3621445ef43f785ea0414817431d8ace15241ad849323be0ffc3ab8f431e820c740e690db14c22a142d1431d892615241ff856700ae0c7454283f72776296a1fbc4930ace36dc9dd8b24863b2da46db8a6a840b0c7410283f691c34b1442443f787ee28da102c31d040a23842a485650a0e3c942c248e18a0e15942a480570b0a1d6c03f88e113920bd40828f950f82066c940921301d204ec03e81e6939315242b285850eae3d0430989c5a1b62d92470c56507ee0d4c4298a0490971d5c7a0882d8c2627e21fbc5490aca141c7758584863b015c61f820503f6152402b8567063a287c24983f70b0e0ffc597875916ea0bcc36483d9020a1f8c7ca8285213e14dc1728d0917490c7610280570ace152418e849323be0ffc3ac86c917121f045a191e914651f0617a83d1050a40fa18ec5670a92124c1ff8a3323be1d6436481fb0a920fdc84f831d0fc63e541a98537105a2c6218ec35316b908162a4805727160c744e485070b0a08143ac8ebd14450816283938b0a9216143ac8f471096403c2a485070b0a1d643648c93031640543e089c506d22db4470820490974e2c2838a3f09260d4c4254a3f8a92141c2c287591e8e324c1b4913693934e2c2a48c0b147e2ab48ef87570eb23d0c3648db7213e2fb41a98bc0863b015c2a48b292082015c9c584930a0e15242c087571e821d647a381cd1392215c18e49c98a9216043ac8f4706a6272489b504180ae4e2c7b28a32a05f0f547a7821f0a5240ba81fc105258e3e5281ad0db142540be6738ced037e1a3c3b7813b00820832815d1291659406686d8bc696532ffc587c1cd151112de0c58b0e863b073486d89ca839b0f3464941c78aca30fa0c5c3c91925043e38991d280af062c4d4818b165207340718057038e0eec08741c790622c7a02bc057063a2ca40e3818b22c612da423c3c107762f6a0e6cb29038e062c02b810d063a421c1cf86231f5212dc11381cd0a96211a0e6c5770cca07e42af81cc896f3ea41ab84b720320efc54b911714e540662a5839f108d12de8438577096a157c81484f50322135c845840b069212da423c8471b713ffe2b4921a99eb0f041df8a9c863b02448d8422787760efc53f41c98a964e8c5e241c78316289c0c581c701c62ca43cc8a9522c63ffa0e3c05703162ca467a83d9020a072411381c720320c7441889e6a033015c67a8b29031604140e490191fff3ffc1dd8bd2a0330f640828227038e072418e4fff8a9a3d8e8868b36863b0bcc18e4cf59652062c5138a950f330e742a68569077e1e646dc4b298122062c5f948d1a13e2e8218ec285258502460c589a90d06062c6148057012204340c5857d063a0ebc28584a919ea4b5c6a4808715d50c76086850b021a159c18e80e3166e455c513431da776) (ReplayFast.packedGroup 6 0x44a2368c6d122551b8631088448da31e4c68246b58af23e3a33dc3070cf5195e2ad84da8c7b48dc38987a0864b0564192460386fa0a2c9134583876645d40ba868f0421144683e92f28a1b0c1c41b44e59e7a448a210d08105810d0e7828f1f08a2361218bcfcf204e4d5a187cd6f1db61144779428d8bba3eec17442278c4226e2030c9b70d0e0182063c0c701da21ba045c3a50115018603089b682db051c0b640618d020182051c1f9076a028a030c061044e27044d189b1073e44dc3d5871d0e9225f443c83bf128a435439588a10ed625b2122cd151e71089e146899a80c326e40308227051a09144cc428d80ce26a2113c2271342266449588570f7a1e7c4b08f41051a24ec86a916312e64a0c4cf428d9e823f2c89f8972844f0f041cf8067135e24b42ac910d12c6089c49e90d522c625d44d6856b0ffd089e1cf856f0ffe25d47e5871326b901864d48061134624cc8a8899680c31554302822700c224aa113c2271335091644a92ed1255089e30283c10aae38d20afc0bf2145001e2be8057000e0c5c0678245068613942a5836b0ec61c747988bf2800f096c12281cd019e015c1a1800702be072633283dd0af60674827929b2136484c9408cf705c248220afc15f0aca141c0e482270519057e5eb8bf7153220e41cf8ffe800f14342a58343048a033c1b587570ec63d0c38e84210a2206941b587630e3a1d647a386c90eae1c1408b825b0636073406780571e62286c41793ad237a12ec8c68f5f02be16dc18786070bfe0a7c5b7800715ad1446067824506861434272c54b06d61d8c38e83eb1789108628381c90d9616247988a7e84b7015c12d878b0a0e159412280cf068610845cc8ba10a960e7c67e44218f16141c21081a509ca3a2438d873d0b0513963c585070a9623f41b5875b00fe342c56b4421978a1f1c479425b848a073402b86570af61084288904f0fc6066c12281cd0ce6033c02b868304b615942838bf318f60a3212dc86117ae2ebc5fb8b3b1702152c1e1911909ca45c430586030c96096c3c7916e8843152c0e68245019e18f41b587590ec61b2438e868308423cc47f346958b7a1b8231ec057019e09140e68bd714562ebc8b586c90e2a3cc431e4657848a015c0e680cf0cae141c35a86830392089c34a46cb834a068c53f46b59732209453946958a0e15941cc854b1b7107260e48a868caf2f5c54c8baf074a06842b48d9f0c7b1a0c5fb424586ae09122d2d04f19ce426c0df868f1d3633c228bc49f11b509161a18517048a033c02b85a50b061d8c38e83eb17e516963c58baf03ca133c615451786ae145a2c1c54b06d5146e9bc92dd039d145e2a58057019e07341228c250d060dac3ac87631e8e1c743c3851b14e62a1c52a8c8d0e92145c54b8faf14c9146e1b587571e86033c9b48bf2848b033c02b8343184a091450d848d8a9612341b542458a96015c06781cd068630941b5851b0b061d647a38245091a0c3e3c38b2a848b0c3c12283b11391160e2a58057019e30941b587590d92427c5d6451b8a96015c0678343184a0dac3ac86c9213e1d5c7a1835717424da47f243438d06073606781cd1851001e1a186570cbe001a28bc507246a1f1c45f450d819e08c2263c49f117d08c602b8c24839b152c2be8689098e015c06781cd184a0dac3ab8f4121b61d647a385070afa0d6c3c38b1f0b46142c11844c780ae033c0e68c2506d61d5c7a090db0eb2131c2868527178914367a386c903f6184c3c38527143610845b78b2b061e1c3c1d880011391131e02b80cf184a0dac3ab8f4121b61d647a386c906b628448de8f75231a184c05f8b1f0bfa306c5b141cd8a96033c26381cd0a1a149c543450d839a033c1b587571e82436c1ad8a7e898f033c02b84c70a4e2fda263c057019e131c54c878b06b62f5c0e893a303421b4c28692690c6630ac700934f0c29131e2a580cf098e07341b587570eb23d0436490db1fca0d5c53f44c78a96033c02b8a2b15320eac3cc8bf7098e427c1b08bae898f159c36386c90da23d043ac87ab227a4bdc2c342a7a1b6069415344778516009a210c8d114350f5e6b58a1c863b06940d18a7c8403069432e8f7a83cb339c67680fd098e338c1fd837b01b61a3c2d2910283171b1c365831d0e15033e02b80cf0316079464e857b0f161f8c10041e58316015c2a481e50aca141c7fb858486d715947bb436989264ef20cec3b501be067214fc3dd03f61994142925105e6041438784210fca0b92100cdc51711079634a83f08317015c0c5811710e61e2c0f280cf0316080408b85491d5a141c24a85650b061d7435192090c3218f2100c29f031621cc2a481170402141c24a856508ee160a14fc18b022e21cc10080cf0cca125408b857d09520a7c65a82c51512152428384950aca160c3ab8f4323de39947c2418b916a062c43981e58a92159428384770b09059643b8a0902ca28e20c5c54900ae20fc0f2887307ae062c3c588f10aca141c0d285850eae1d643ae875b0e0a3d1c351807f0926181489b836906d623240f3833d04ea18fa0c5c3b1019e015c06f818b033b413c84d9281065e082a0c5c05701be48144ce81f9019e15240ce85650b0a1d5c3ac87051e8e062c14283db05e6145c5298ceb0b3e48a20c5c549031606949d18a63226e0dac52283c31b490f5e41f81e510e6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x264a072c35706c2015c18d805d0afa12a44d3899700ae1e2c2b280071fb20a1414580e51a624d9444a888f237e224a4d3c3d92502087a491c9231dd1268e7e69078921727bc485444188823c4a4cbc3d9258e087a4c9c04f0669251e1dd89969283257c86d896c924b24944d149238a0214144d3447788ee4b0a490c3a70a9a080a485c0070a963f54420c58713ca1d6216ac57b07b207ec7a7874f209e041c16a890b10810b361668922911b3c2c2778e10859b22345ae8946819f01e45b1405d86c2033c5b481c9000e266c4a0892103ea0ef42b282cd0a02152c1cf8749249a264c38a8f5704321b243dd805d125924862b28921073a3ecc49e4941933643744a082cd165f14044d94941877a15942a58941073e01ca4c6c93b23de26324a1c9612776124c4cc435f93224a4c4d8417d800e26d2067cb6902fa250c1af88cf019e019434189be928705f41af805688df026423748cf800e26b243ac27d226105f60be8b690392233c43a8b2f06c6250a597c56917ee3d9450f4875879215a43c58b2f10ea4734540911890eb001c2a5887513592cbe3c58bf7133e152c24991cd2276472c3028b2f017e301413e83a91b6631cc26292b89287001c49889ad092632c2467ca8b1b8a2a62353c007128505f65b481c9119e2db40be86a691a73f8c95d46a78ad20ef42a588690d4e0a4465684931642215455646a78a960e7c9de84931ec505f602b817d01c62db41de850b0a961a9c46944c78b0e477c2634b6d877a2db25c8c4931529234e88688d2919f2da40e48a8900ae233c0be8569143a3d945f948cf8ad2038c2a58869119e425c47e46e18c0e0ea4370499f800e267a5c0ca6b15592db64c98a9496d32d6c5a3c36307f9145e24985168b4b3ecc532416d893e0bf202ec05d02da080a1fec00712ed0bf60d586d2859b152c1fe41c983920b3417e8b5b06be2dc217ec2cd16da2d1a166cb6d16d20d942d28bbb16d2169417e862d059a0bdc3108e50859b02440e689831faa27bc4c58ce912b9097612e82cc96eb07ec66c83b5007637049608e2f04160e5490490710d512d762a68b5c8c8f191c18c42fd85fa0d945b44b6d8d062da62d281c917450bf62d281c906d60bf21ffd159162d0dae3418ba285fb169417e8ead130a152c1b587571e822da424f83ff17752da630988ee85fb16940e48ba306b60bf45628b69104647ca5b4d07f25d241dc572878896c7427490445a586c616925aec49f0ed916962d281c90d0626f25aacfb312c52ca62808bfc964b14048ac45a586c61692419c83311fd27967a389a9225225924dec007133516960e481cd0b49249686d898c8b4b0d844cd426da2c62ffa12dc5070a0226f20e4c1c916b60724136825b0b4a249482781b107ba15ec94d8c77175a28145db848b0d1e124c2b28b1722a636cc2808bb4924b072412d85a518ee2eb42a683bd13ca2eda245cd03219e33640b7852d0915096e0e4825b130916960e487c31775071608081c4839316941368363164a2ca45a381c9000e24925a3c1cd12ed2ca6592839d000e25d464d897a964b060402b4b218926289a58fc567146d16961b18007077a264c4d441c98b4a072258cd10d168127be2b289b493cb124c2b29380908b015c4da4181908a060442281b9013207c23a0c65d21b61d0487145a18172150c2d084be92df19748e1495b93de436c4f2426d84da0d8c4ad8ead0aca25bc1cf8fb311cd25be24f8b190a4e36bc5af83bb24922d524adc26d06c62d6c1de854b221a2c5a3e2c3bb0a9a0e744a4426d800e226c003849f04da25bc418895b1d5a0d5c3e28dae84db09b47568b19877a127c6d7426d92ca09b46824b0fa02e011c020813a85272b7430a8ea8802315dc0c88010821f156408783450526428a56ec3af15552b5e04c81ef17790a66809829886df0dbc9754629874a18a2556c3bf0e921c4c38a8f4304361f6c10c4a6b877e2042164caff17220b245f348b58fba1a22138c2711aba3adc13a8ea48e6322d43984929831224a2522c00f0016075a51fc1312135286e1db8394939304b484d427184e209cc13b8d6484e33b4c1388d90916b1a0c45a4189939206241a149c98892115422b8d76938304b409c80f8935f3a0c6a781e11bc926762218d4692fb37846e881df1a6d25ce6c28f0f088635ea494cd751b0524760278416916b22d45dc47538c821d4a480c079039d22d645a8c2691e700348c748e18b2a10a2468c09b012a009a45acc0107d61c5443bcf47261521ce0a58ff0840308043a0932e90c30e743ff4851a502405a210cd3308410a261448542908b457c0b88cf0840315ac100483f851a3f3a41cc0f701ea32e241bd01b1c4604ea417d1411eaa44fa412c3a7228520265c5825515f11f9683886cc8f8f15b461e46d187361b423ccc23915a51e4e179828521f5187617982850c39122e06f8cf1091606d4240478f82f6083239fc39f2691155e1e0933c819b07d41ce83c100421c543dd80cc8a230e7428840cd8ade0e742ab83c10042428c6cf86f10e2603340a38f430056086a30ec7cb0e7d18061df8e348bdb1554887446f8126009a10bc0ed042e07c2140c3ab0ca24bcc7c592b684b30eac183815d0c96193c35f833d05020962117c46f0c3a180414085ec845b08b411787088ebb24840d589288eb73e24873473da52e) (ReplayFast.packedGroup 6 0x245c75087630e3a1d647a386c900460b5413092f3119a1ce492488e284c3448445240238de2478c136826107fe30ec0118bfc8de309b413083ff038e1e445a0402380462d021ffc26100e62452136ca3104c301cc2a382610de209b42b383ff25e61b243ac8ea10b0e1e2c8f18e0687ff09b41ff82d523c62e8a1ffc2d511d22edc2b382d50a020ffa39ac2d50f1623945928b1284db09b48f18c0284db0b5413686c90eb23a843c546f184c2151c03986f112aa0b544678023162d1bc616a922304d9143616a8bba84db4bcc47791d116390986286826d0392151c0398b1f143a478c130450d84da0724039835d0a191a7e1de83c113f914364568b1f0732151c77b894884db01cc16a8a050a8e217c0e3826191261a7a0c5ca2321b6283a039c073031609841f0892484c309840c5807317fa1f74924826d16823edc611426d96162d9c1368b7e84c328c40c5c0730fba07249848073213603b43ee81c9249221244fc415f85c241c418c8a1a80e70d740c5815f00e609848f18c3700e6062c61d8c2317ba15341e3865d21b6470c63687b084c314345fe8c3b22ba0e0c0dc915f0a9a1bc40ac914704c207c2286c1c917fa07cc23b8c4517ca2d242868b8e88ef30ec5ee8341a1b63cec744418b80e628c20afc07305aa217c23b8f95020a1f2c0e3819b031615340af82f5176a050409d848f017e161c7d387f282bf071c0af8c2b1692301439a934a82bf2ff42a6834107821d742c3848f02be04f23aec7570eb23d0436490db26de2c8c0688bd486832d345f48c2f04db0eec9a5418b940e28ec50a8a39060e0d02039c07303924c240c54261813233c20c5c0730a8e062c8f18a331642212a0c5c073031628cc8b1875c83d31944889418b80e60b5475087570eb21d8c7a086c90e3a062c8b080ed04c1062e2718801206a263c68289fc80e7151c42f8477020a071c485807303d20bd4416814125e6123c8aa40739216217c0e387cb0a8e0b540c5892b00e609b497986c90e2a3a245ef40739d4201cc3ac83c107761df2495c547108e01cc6198955175d01ce1ce854700e5242e1b2885f0f96242a492c68317f9248e7a090db17b920b68f1826d85aa2eda0f4c1e902d220b20f4c50123c6071c16a81c908ee3e5408287cb05ea066c0a0848f03d21d045cd41e985aa2c746d98bb28317062c601892504da0b544918bf3165a3b445e381e916e1249642f8bfe9247072442f8ba483170b545d18169096214042b281f312462fcc596818b21b1248e2c0875917e62cb436490d890972c7c51b850110961602485ca330a022c7c5148b210b021d5c3b18f410e3a200481a8a190e72288a467c2d511d1224e280878a90b73324873484993d244843cf86fb14260f0c43a89dc905b140463345f7a0e217da403c501023d1ed62b28bfe8dfb15945194261946e20b43da86fd13f209844f4475d943a07241cc8ef7146e3cf4416425b80ae001c3ac8f470eba096a400c95b13d91fee23a92468f9b216c86d475d8eae1d647a08f470f0e250214fc7570eb23d047a390db053d1c3628585868d87181459f46a7a3be2cda2d6cb7b07d100ae96d802b2321090e121920b14a913fe0d58d9e89bf41bc235449b80e24b3223bcf95036a06c43f185350f9604141ec80990b3a201c23b42d586c603720c6cbfb21b62f1206ec18d0636017424d82f324c60d840c6831b00ba126c17980070762037416a80570a963f544f785870eae1d647a184df14a6028c2cf86232429137e7a3854b00ae13fc26f84ed0b1247bc2d6875c8bbf06ac24986d28b5b215c4c844ff8f5a24c224dc357031a0d847568565000e03747ec854b0b0e1d5c3ac8f431e8e263427691ef09362642276c49b1279137e4c6892b0f5a1b5212dc9ad225225a2089c25b1a3d02c60fa85850eae3d0c3ac83cd022647148c892db0f7617a42e8865509da1c3436180b108e1063606e8361000e06342b2854b09be250c1df839f221a2d5226fc007127a425c49a44ad877e49349b4435f800e015c1af88ce859b3d1441a429f932244a44af418d800e015c35389ad12d215a484b410b9fd24aba06ec57d063601741ec80dd021607ec02b8007031a0bcc7ec829f021212a47568cb71cea21243e68dfa853f042c18d805d01ba0a141ec81fb1e9e14cc29485372465063602b857d031a0a7c96c418d80ae07ec1ab83b1050a0f64166810702123acc15c818d23b216b20c6cffb031a4a0402582230a66137a166c35705990b7e2a685491259042e085831b00ba1f7416ac57d25b1071e2b381c681bb037418d805d05aa0bcc25642d5800e3f6402b89ef01ba0c6c02e810b07620d5c1b08ead0a96161c3ab87631e821c7416f866505a90b7e492839f1c62251c1f440e5800e0392085c0071fb2015c4f7810a81cb0b7c4b640dd8636017407284ad07b207ec14283b1243e041427f880101ba0d5c02b829f05ca177c313866924c249443fd8cee895b001c02b890a85bf001c3a189b0859b0a144cb410b8a962102072c00700ae15f47ec878b01ca12b449140e580ae0d5c18d805d07b215f407284a9059a0424650900100824d6c4d1810a859b435c84a40e580ae0c6c02e83d90afa039408381090952224c4c9857d000e3f6425480ed050a0b7c23690810b5a339416648939126264e4d1846a912711b41be838b2102)) (q (ReplayFast.packedGroup 6 0x161c2b28b88905b07a41d18759192a3d1c9858c7a90531604282cb2917fd0ade3168e7b056e255c2828e7490433b445bb83c31799206e80591f490030e8c64a47eb96b2099c3f4c62116e11f860dc81f08dfb167465d448b82760af404c824e86d30e643d041e986ca008c37e848b239a07a41b4856917461f0e4298bf286d329c454388cb10a507a637e8023219e15147de91cd0f861f841cc8369077e07a461147e18ad21f361f88bac8f871bf401180df076a082c0ac8fbd0f26473424587c30f9a37140118fbd0fc11f0e5b48dc514e51bf650e87e90dfa152c1cc8b2127791bf62a587e907321fac3e189d118ee1bf459087f11f6627da3e1c7c313f11fae011861d13a11fa63f587e88f871f0c51b47eb877e15a42a5839f164236b23f4c0230e7227423f0ca69224219443d2870306ba386453047cd94ca4cec54b47c7a3fe1eac38e8e8914251f1632e87cc8f37015c4cf4421a1721082153c56b054d1e462a887e887f31e4c1fc419d891606721fbc3c310e90a8600082a080e701cc1fb478f9fb201823c3cfd500c1155e1df85568993132403042df800e0b7a3bec5690f8d1d762a580608c8f0a44011405d863601720aac1550c8d07360ec81cc800f0764003433f87860cfa34ac1fd1d2101562de8054807300e434a47398c3a07220a3c7870e72051a3a1cf8d05cd1d0624a91548e7306dc3cf43b782d21fa2149c2390525008e1b28023076e2cb228fc5650ad22a2a011c51f076e008c24988cb0e851cd61e68ea309d642ca28fcbf3076f20c428f839f076d1bc61cf8fd28d4f3a8461146779e8e2c5c8908b408bef208475045d594d244845b4458594f631c455443138626299a19dc5690a9a0cec2c383c90eb21b242a34557879a0f245bb454796d24bcc5b9453594f6184c5b4451f804620c452b43ff892a0ffa087c3bb021d0e9e6c98d2a828f15a42a6858511021d5c7a192db0eb21b242a683a712424e4406581471e8607d4015c3cd045a00aa286cb7d0ffe30a2136c39d04d90ede1df8569192a1a9a136cd9f09d619da0dbcf431e82331496d410f873a0c1c08740e79bda0c8c7914023836a1a0c0da83dd0af609b401180e723ce06d4011851f04da142c136878b05aa0edc13680e7036a0f7433281fb0afa12a430a82ff1dd2426c98f8eed0bee3bc40db84eb1c19039e0da802301ce05fc2ea915300961372073c26d0a1615f4254850d0212008c0838405036a039c2ea804509b9039e0da826d24124bec30a80e724422e7a1ebc3d717e5143684d81b487ff20a42c342e1893e15343f0426d836a1f7401187f705aa413c0d883dd2492426c33281fb0d0608fe1db85f7241106d62be83650d1100ee25a9020804708fc01d8c77004606d4924878b0aca152c341850b04da2f745fe83a507761d0c4a488d484db2f544328bf4847f06d416a8bb48047008c01d83dd0af64a6c82781b1213633c40bd868f278206d411f826d1f8e2ff2136c1b5184508fe0118073170e06d60da803b249231dc341823f0f1609b428085650a8e0b84419839f1ed236e2170c5010aca2df442c8b0884db00ec11f8683036a072447f933b11b908fe01d8683036a072463b823f17124cec5ff423f804600ec82781b1213633c404c83dd0af64a6c3478683036a07242b28501023e123c17d8142836b00ec63b87dd0f1614042b285470a1616043ac8f47036a047c01d868318ee1f743c5856505aa2e8c80e878707fd06d628585010aca047c467403b836a00ec1b28bfd0a960f0458c41b5987600ee01d81b5047e09b43c5802322be45741bc881b244909b62808df9039108fe0da803b10be1e2c28085670a8e08fc136850b023d09b62b382d519e616043ac8f4706ca0b5480e826d1c8644a4589426d8ace0f046dc423f919e44843cf8f4121b60d7447a41b5807608fc0da91e310be2fec4828b3322962dda0dac03b036a1e2a11fc03b05aa1e6c11f878b22ba217c1dc8c6f039108fe01d81b58a02159472a811f0a1900ee011826900762d0461b803b06ba30ec3c389230f3d00ee011807304d2071c01d8b430392140459b8493023d00ee0118073039209a40e3803b047e216c61f403b80460d7403981c9007609f40da8ad10fd62f4a0dac5010a8e09a40e381b50cba4e6a0dac84f185100ee011835d00e62d940da802300e62dc41d783d100762e343a0819b19be41dc0bd8cf0836b008c0da8b4100e609a41368b8f19f630aa136c35d00e607241308bdd0732155c67d8c2e84c30e645c9855716cd06d60118073039206d499d823f80e609a45c441b580e6072499d835d00e606d40e442379c322d920dac399171a155c5b240738fc63e5408285290a6a06d40d8868f046e1e3c013402380460984492802305aa01cc136909a80e701cc3c5856504c2008c0399249047e0b843c887c516450b860cf89ea847f4e7c46a823f11ed0986130802321360b54136d1e307ba48241db902105c249242524261804601cc130826d0f16159475087590d924bcc341873484db008c3418a1d04c309842a3802300e61e2c2b285011d421d64364826d25e60e748ac83ff85aa492458883bb129109b6039878b1d421d8c38e826d1d1239fc011426d80e61e2c75087630e3a008c16a89e323a60eec92489fe84c3008c03982d5122e3a843ac86c904c21a0c448426180e6) (ReplayFast.packedGroup 6 0xefc4a4854b221a008c44784cf11a90cee3c5856504a20e642a585f70a420efc1cc89490e59094603980570d061e2c2b2825106320b7e1ee857b06361994011887d16e9094602b86830a3e0c64341851f04a20c6c011854b056e0b7c051c0a306ba055480f4319800e214c4cc42df90a62a1c4348b6e856f214c47e42518d060c6c2a580570a3e09443ac8f4710a6390a128c05704a10a7e011893480af015c071802284b30f0c12c429b804624fa149c29b15b1096e2b28567137d09467038828844f01ac0e74193a036431c106417d9b324524013416b8b3a08820a3d0371fa2044e03a813a81d31a0c4cd40e581ce266a039c05d0d06039202ec0e702fa039c06e80070eba039402e80731306177c1ad897e80e701742b4800701ce044c072816b05ea039c06e807306b62a14074407381ca017400380e7022e01cc496814705a2258a0b5c0e701ba001c0b58983131601945b4416b80ba15a400380e70226039c02e80e502d60d6c1af416b81ce001c02e856900ca064a074c05d000e039c07489b1234a2642074c0e515ba017400380e701d225b44ac8605052503a630a8007234a18144a5897112bd039607380071336039c07280dd000e260c378805c81cb039c003875d00ba0e643c393bc80e715a4429405d81ce001c49f80e501ce037402b800713de017417a80e90f0e1324039858702d61d644938ebd13050176072868301ce001c3c3805d00ae27bc3ae81930b0e1d5c7a086130227214c4d840e581ce001c49f80e701ba001c4c2822704a21f8c29490cf0ac61f7407380070f0e1d7442280e50b0e0a7c0f2811284a3001c073805d04a2039c003805d00ae0e643ae89ef0f0e1fc40c9422781ce037402b8007044e26044938983130e0e7464d422781ce001c1138251933212dc3cd423190a624b2113c0e705be015c00389ef0f0e0b8a0c9c85312e9047e1cc87f08227001c3c380570226001c3c38057136626d4280811e822709444d6407381ce015c08987e31f2a01cc294928121260b54802411381ce001c02e868301ce001c3c3805713de13241ad85a304b6160408983a5032625ec9a4823083270e9400382510a024d244bc416b81ce001c3c3805713de132418d816b0fba04141ad81e904b605f430a858104a214044b38837044d05ae0738057000e0f442be81932136413c07e810106320adc1e881fb075a05ac93043198ac215ec33281fb08ea1fec5f58d070fca12fa15bc9b5000e1e1c02b89ef04a22cbc08f4251800e201c4d5413f8af61b3208fc11f1b66259a074c0e7000e1f743f18f950a6614a43c380e9269e43749d38b01017e036c24d807700d63e3412884d708020adc09f895c856f357c388894e827f258c1d28c7281d3039c00380e906c22612074c7e30a5214cc7ca810501ce015c2be831b161e07a41ad9281242603a409f813b0946118c26c42278c0a25c44a841e986b61f020c9c0e703d2064c30982b70f6221dc1184193800e1e1c4d88933044e0eac0c942b781ce001c30987b11e8e0d6c113930b132219ec4a741e981ce0ff20bec05702f9017602e81c91271039e1b2801f81ce15a40f4854d003e2d642c387591e8e0c6401182b705e61eb41d888571c850c6601182b705e6007c073856903d215345ac85870eb21b243d6925509760ec440d42b7803e0adc5ac81e90756007c07385690a9a07cc32381170b0e0cec3ab87591e861b242a383c901ea03dc10c822d0fa90ade00f82b716b207a400f80e70ad215342c387571e86300c1ae8bc70da647bc0cd902917fd0ade00f80e703d215341e687ea838f300c3f4913c803f46c40738023003e0bcc0e3856903d215342c387630e3a3f1200fc3bf03d20e743238117003e0fa43898f4306ba16240cd8493056e40a418c4493877e0e741f487130ad207cc1168aac86330efc1ce83e90e263d0c82b8588838f123c0e342b796d205a45c341c7877e07a41ce85690a9a4d4c29290a281cf071c54480230986071c5ac82f30e72039c04f91b12136413c63b80fd019e1bf43da880081cf008c39c8b5901ce46c463b87b50a0909be3108c0281cf15f401184a30e720c6c0fd8b5905e600ec1ae91b12136413c1ee826f139203f408081b1080a482483883190542389c0738c8f2725071e01184c305e620b415b809f038e413c63b8a3f019e11aa0e3c35d004607a41ce82f30a9a3bdc00f81590fc2071c9c084930a190ade011873903d20bcc2a6857d094618442c582b718ee492431e42b780460bcc0f4835d056e3bdc8af801f025a05643f0458b80460bcc0ec84c100760d7473a82b704de27246678e391a92399c02c84450d2e0012261c0230bb6187454481e90046176c30e84c3152a2a7c140836314e914867d98a9689870e7454a84930c0a47fc7d987a90a423cdc2618f910b15176e8d885db151220b64168fa91b8a299a416c1e9073a15345338b910fe1176e01187392136413c63b924904de03b407e8101019e06c42ce83f30132050c2ed87b5091e413c2ce80cf0afa128c400c89d0a0b141408f8bfc8bb702640a180290bb518f631e83bd1002161c2b29309186d18f62a688330eb2200436483bb25e62d9a2edc1e9091e008c39c83a30a9a07642be84a3086620b43f883bd003e392c7198e471a8615940b480590d2e176c31e8bde905b07a42a6882d1067))) (q (q (ReplayFast.packedGroup 6 0x2362012c56d01ba1a1c06e83a5004a4d2447e40e7a24215ac3ad40dd86ca015a058c56d1f4102460038b8a81031e645934073800e2462032c00718810176601868100af001c60040258d022412011c077102d007e1bc822280330a141d886cf005a0ae2003c2d500e6007c02e801900ae2e5400391ed1629007e02e801900ae2e5403280f5000e008c4c1401980ca001c00c801f0049017603280f5000e006400f88ef141a262c8f68b1d00473ab4283802280af001c4744025839a249a003c07300ae019402e80811056001c3ae8567003200943c78fb90b0e0b843ac85b9063102060328057000e159c429889880bb001c2b380190461015e0328019000e096a015cf430055008e0128ead05e20eb44138c788033007c0e680b100ae008c00c80dd0122045c756849f00ba25fc2a583c712dd017604881171d5a008c00c849f0ace1d742c387571e82436c429899080af008c2b3801901ba024408b875d0f1e161c3ac8f470102017402b40b180321d7401185670122045c3c788408103006406e808106b62602040c0190046159c1ad831880af47fc4c140238536006604880190162039c012802310fa020402b854b0782159424f91c30b0e19743ac920114fd015e02b80e701020094011856506aa03a202bc0e7010215942a5805681cf0094011887d02da127c073811e82db15246f591e5150d047e0408565004a008c43e801f0b0e1d5c7a083652719039e012802310fa0d6454440b1803e0064012802310fa2a9200cc0910a9600640118025003e15f424f91c70d11006605880810aca00640b6801f07e22f6a00cc0b1077e007c00c835501c721e45d94019877e02042b280188163007c0588359180502c60408365003e2fec5e6849505f90246039889b010202c4012802310fa0d94048852711ca22ec1ab929311e102c6012802306ca0244040887d003e23bc46283570a9623ec0d58e550da502460488025004621f404080b106820d7445c80b10f9e0242058c091004a008c43e808104a222ea048c31b010215940cf4025803e073401240818046039c756406586ca03d2012c0f5004a0d944bb405d8ace015e1e08018804b007c0e6805d035e0094039889a804b009402e83cb003e039c9cf850b1d3a099a012c1b500ae017401280651351009608b80b101221e2c02e91e50102009202bc05d036a045c2b380b10392015c4de878f1352152408f4057822e015c3c5805d0162072407180250ec61c741b481f6804b009435341f7a6da07da0dac073036902468f18090836b007c0da889a80bb007c0e680b103920e942a5829f003e017402b825b0f1615941b282b7077a252400f805d12350ade00f805d056e241212dc2df003e017402b89331362228412d83fe85bf007c2a68549145d0ade00f805d14464d8c5fd854d0e821fca14fc29f01c60a6a14fc0b10392007c02e80570f1615942fb8853185d02c603980b08537007c4dc415f9e8e1b241d591bd1ebe46343dd815e84a34a4c1ae88f082bf03042db86f281630a6c00f80572716001c0af80b104a22a74537894523be1d8c38e92ed0e9227548f28a8e84a306bc0038b69126e29942a4882b04a2271c8f28a628537007c02b938b02be02c46f584c70eae1d647a08f4705362d1c0fb8aa48537007c29a829b21ce175214dc01f10a62a72128c01f081a00620afc0b1003e231445b8065117d02c616a80b081eb007c8d840e58d920e8c9ce87bb0d3502c62b4805701ca19d45b485170a960e943c585870eae1d647a3866d0cde193c07a81b710a602c207acb69003e214c5c240e58ad203945b4885311b503962b4819f0a96015c48b801f02be191c072825111ce3d6c3df85f721ce49a448787b10e6a06a48f280f50faa22aa128c56900ca067e00f891310a623ba072c54b0ad203941cf87ff003e23bc70b811e82bf001c00f88a100ca2262072c01f120a23f403288d881470ed468a8f82803f0b5403980a3003e03944188b1681d3001c074887d07e2260a074c3f114e5039675680a30aca007c3e640a386d6007e003801f01461f74072401f833e007c0728fd9213603b42a580e905361db412885651d5a2592051c07301d203941ee81fb01460c6c3418665209e426c14d829f0f163ab490491630382057a14fc56504a10a6e00f889a833f007c0cf40e981d2007e072829b053e1534341801f00463ab42b2850b05c50a7e9248683003e008c756854b073215940518853115a25241dd8a1085371a0c00f80231d5a15943e140e580e603920cfc0a3125d0396072819f1d5a008c14f829a833f03942b282b704a2067a15bc5650a9622bc38642518a96127c171419f8aca0d7a072c683033e0394756802312c2225424c893a833f1a0c07286830aca067c1ae8318833f15944298a870a96159415b8853093e0bf45e240a380e6001c05180570f15028e2b280a305be094419d8853033e258a19dc0a305be001c44d425181460b7c1288ead091a152c2b2878f05c5038e7de80228147094405180e2853f3f6465640e38046001c02b878f0f1632b42b2829f06be1dac49e40a3867609441cc831b01c61e2c00385650a16152c2c387590ec63d1c38e83c309da1e8405185a48787142c2a585870ec61c741cc917a86bf214c45f433b8676038c128854b06be0a6c267832914b10d7e2a583990ad2) (ReplayFast.packedGroup 6 0x8fe82787dd213606c492483dd03f6199411f425183ee1a2211bc007146908c60038af883ef1a04118823705260a747ba87ab0e3a1e9c37c8607056e07dc7448250856f29ec5d990d5104a2d7a14ec23114d608da149c231046e0f04408426d96fa435454a4237946e0f041cd8a270c0e17b2118c237046230fc1ce8c2524ce47fa133d0c31fa240dc9a681f0846308dc1188267073a156486a835d1dee44446144267954a1b6c125825186ba2f6a125c3bf1f7d08c611b824b04a20d7486a823104c34a0c4e24231878208c43dc425184960e7486a856b16b64d245d6424b8496295c2b5839d0ffe045c0668b368497092c53a825107824142128d1ff1529092e2b5824705e609b47254247873a1ffc08b80cd0a1908de11b835d048e28243e38a2a848f0d7486a8247141a1f1c51742478ad6091c1cc824b23fe4d243cf929513e5092e1a08a10848f280c39f89f0846f27445028a27077e41448ff42318e3a166a0fbc0d1053906ae3a387e7000903a60b484b122421e7c3d4870b1e6e03a42a940c9804a1e2c92b80e303562e8c11b87a70df22fcc59680c90c1a0a4a0dec025037a1e2a0d5c0250f1605ac2ae80e3035606f68af823122b906ae07181f7035606f20fbc02524ae1e2a0deca570ed62a520d5c39f077e06ac1f486770e2906ae1df91d30e2a3d1c739876b2242308a0b5c0e3004a1e2c0d58c7724ae05ac07a41ab804a1e2c0de885f06e606aa0dec0e3004a1e2c92b800702d62abc53c904b154d05ae0b581b7800e4cc45dc41af9aa63a3c2238e70831324a40c481af0686113478341af88b23c0a088c007182d038e1b280a3804a1e2c66c81110d1200943c580e306ba21f41428cd9076a15dc1ed9087094a06f427c926b1b32028c12341ab800e2e2c5dc933b187104462ae9023068e005400b8d9d094d038e012878b1aaa0444012878b19b20ed41238d9909f63ad47bc83ed01c649ac03780250f16129c18090231b6a06aa051c285076a00943c590871fd23fe4311919b18fa028a0d5c00711da237c0d7890281c705ec0b78480804b001c012914f23f900960d5868703ee092c12881ab0aba0094301868101c629d418182b681c71ba430a83bf01c63a0c0db925284a306ac012872b03ee29d434083bf01c64a4c1ae88791731092e5d181f783561a1c0fb420f8aa244320fbc35d0356157401282510c060c0c0fb817f041e454c26e837925ba012c77792c283ef06ac2ae802504a2180c18182b703260d7434081f704c206ac340835d04cd07de181824b03ed0ade01284e30aea0f647cd8223053e277c9a089a303d611a402587a284972dec15b824b0b0907de30a81f715c109460d5835d0d0200943958fbd0572098412842b9835615741da83ed02b23ef4012872b06ba1a046018b7b056e1e4443c8c2e856f31c45f4429f8aea206214dc3bb052f19447ae426798060946128901884c30d045bd83990b5a21e438a881d17a909463d88f47046f4c2c72141f796662fec30289708357001c0d58bb8839b001c5698b070e7a2bc20d5c36506ba015c0e68007004a06ac43e81f70ed6309a0fbc007247a0e945938b3d077617b20d5c007074a48b40fb81ab153507de00383a50ada13fc43c8bd8839b0d7402b800711f20e9488e891082d7001c3d5871d106a2d12012c025039a453c5ad81cd0d0e07348a78025046e15ac0fb816b2122123c1e586e90f0507de0fb8237039a453c012825112a629d2128d14f174508de0e68681229e00945dd41f7839a453c01288e8839b001c01291fd01b9047e00391fc81bb001c5dc4025804a037487586af023e073434081f702fe09845b941cd823e037401286af21d6194434091210f3e1e947a0870303ee056411b8b6121b62dda08fc0dd004a43ac271811f039a09440fb817f08ed096e30386051671094699d81cd81ba00940e684e3023e1abc596862d05fe18545f9914b0c1a3a7477e423186f248920fbc55d0aea1e8c67c83ec839b009406e831b02d5037600380dd171507260038c38836b001c5a240dd804a03741f08689077a492484d80ed035e05b499d8e890e261bec9048619201a0db40038c2d1f7a2cf20d7c007077a0e9448881ab8aaa44420cfc0070d0630020b6c00717c105ae84886af0aea0ed41a38f391f7a336406c84a7002e05ac3978e2f00ea0c042e1411fa09e06c41ee909b0cca15742ba81f9249648648a985a0811b10cc04640f5800e2a8a012c0f5004a0f8408f816d0d023ef417f819f14de0d041ae8a60833f05fc3d180bf0d023ef43a48ca71bb21c4c38a8f41052e4a0c52f416d800e29b47de915314ba02fc30386d0823f03d4533802501ea047c34083690e261c547a08f4722424a0c554411f800e490c6388aa681eb03d401283e1074a047c3408fbd05fe392c1df83e90e263d0c0db8c091ead047e0038b8b01ea009408f8fbd07c20bfc0bf87a3017e0e940588681077e07d47258dd907d21c4c38a81b7052e235a08fc56d074a3e8403940f5874a009407a80b1077e0fa438a8f4722422e1a07ac915004a0efc6384081800e0202074c5510ca211e423d84d10ce1009606e868716e20374343802501ba0e943408a8f0ad64d24543402581ba1a1c01280dd0d021b6460140e78c0e1814595402581ba009445d88b723ca1a1446180e71189009606e80250d0e)) (q (ReplayFast.packedGroup 6 0x21e460642359a6623aa0f2c6870043435411a8b8704d21a0414790d5042a0a9c5c4826d23fe1e7c3d58f410e3a09840f2802113f10a9e86a8b8c851f43545b8823521aa458c5b290d5051e0a9c5c390d50a3a27e2153d0d51efa1c546668b86851f40945c34235846a018416a82690d020a9c16490d522c63bdc14742d5854e0b248b190d50fa22d948848b5a859343545c442a78d0209a4258823521aa25dc5c685a90a0632341538b5b16ca218c147d0d313f109a686a8b70846b1a0486a8b8d046a43ac86a8b6521aa0a3c1648b8904d206044fc908516b50b2686a868716e243ac13092010f610a3e86a828f00761fdc343836303ee2dc2147d0d5170d08d610a826c841707cc302860c84030efc8c58f5683a70d5c5a184f1229907363028b3682a3004c11b412b9e924632084c4970d7102de30386c28103181c4f340238c0a181c52a40138102004c1e885790446070494d8ae5075e008c678868f008e04ac108402380460422040c0230d5e01cc040801322c61abc08682f7104647cc1184081875e0f4400985790446070494d8ae523c6011c678929880471a0c3578081075e0f44009857904463aac108852f0416008c8f1806119c24a6c57291630a42140488480b70925020635781cc8047004c57286af0046020402381510b9902063578081039b162c30a81170952401c73c4151820e0242095c52b025502de0fc85ab016e0cc2095c01323c601842bc8ce122c61abc1d7858b0c2a0d84555803100be04161f983c322120d62040c11700260f442bc82230d5e3aac04084a92441020601186af05e20242023c041007e4f02011c01315ca03b435788710a99004e35780130f16009418c810507a2008c009878b004a0d6c02392132432158c0cd86af010205b2082c0130f1600941ad80472426008c1e886af243215ec03240818cba4c0486d87b30d423dec0e490dd01b9008e1ad83d1075e0204142810501c203640a88cef1a2a1334011408187de0202084c6af00e502061ad80130f1600941e883af020a4b5c0404105842208d4294929a81030d841ad80130f16009435786832036041418c808105aa124c1af80870472355a040c0810a8e0fcc0d287c504a6357a040d301078602047cb41058686159c24e930105c1011e83b83d1044614a47d280b319be011c00983af244a0414266828502a1041635783d104460ebc83b8529244a3e9498f810900e5004e1ad8013025641dc66f810110260412095c01301aa036c2d186af0b3a0414880909b0a52424c0a591b703a601dc095813706c220dc2c5861500be0ff40e683f08257050417a862d0baa162c30a8ed50b8605b2082c0610026035406d85a30d5e0414080812b0bca40c46788151051e165c20d868308da06242ea84d90592149c100851e80270f441d7820b042214a4880822301fa004c0bd9280846b082c1088fe1046905461e883af03f2191c880822302a2004c1ca852f2125191e1e883af0a5214dc372909282130f4468a81170952036407086b507c2042407683ef20ee36d48ad87888213401c08b84a900ae0f4494d8dbb0af6042431685d51cf518f607b83668c3b14d479884c28c2711dc79884808c23013c20d460d8756215c3e48aed0f3e00cc7a1822d0432387c10d46038c0a0d0200dc24f003517de0f68ad68bbf15cc80185908bb7156c6ed4007800e490a2eac0072605170e00388088b73001c3984061800e018207dc00701f516b60038a828b4b001c99f45a1800e4c922c5c0072479162600392fe8b0f001c9164581800e2daa2bec0070e4515a6003896a8acf001c47c4565800e2c322b0c00714d9154e00388868a9b001c6134513800e144a28cc0070a31152e0038c428a93001c50b4547800e2e7229ac00717b1149e0038bd08a4b001c5e54521800e2fba28fc0071839145e0038c2c8a1b001c553450b800e26ea283c00717cd14160038c068a03001c62344ff800e2d3a276c007187913660038c1e89a3001c61844cf800e2a6a264c0071519131e00389a08987001c5fc44b7800e207a252c0071635127e0038bb0893b001c476449b800e262224cc007177d12560038ba68927001c5e1448d800e2652240c007164d11ee0038a5c88f3001c59e4477800e2cc21ffc00716950ff60038b0287e7001c56543f1800e2aea1e3c007149d0f0e0038ad286e7001c56f436d800e28821b5c00714590da60038a0a86bf001c5834359800e2bfa1a3c00715e10d0e003889e8683001c5c1433b800e27ea18cc007136d0bf60038aae85c7001c61a42e1800e247a16fc007172d0b560038b528593001c61042b980d248aa15bc55d1ece032214ecbcd141e2f1453e856f10190a4e1bc8ff284bb001c24e42518aba45d2074c55903e603a211fc05701ef001c06781f706ba03dc5058bbf14f21b6c5ce40f786ba07dc06780f7000e0e7c51e89d32326285a07bc0cf03ee0d740038117267e48b407b8007022e4cfc14880af154503de003922d000e204452e80af8ab20e7c7e290a307ce0d1438987150c96193c2ff86050df608b436484bb02ba059c1908709015e034c358868b0d1a1d9407b861f04b9033e0038251209e033c0fb8bb9000e0e7c82787dd213603f437e809901da06c40cd857b07ba4a6c9248b6b0e6208fc1f9814307ca31c43898293113a128a149c0070591) (ReplayFast.packedGroup 6 0x1e47e041af82aa402c1b38681066e0d3c3168d41035e21b42ad911a835f379c6f48dd71bc634dc6ea85c9233900e62508fdb026e04e414090ff019e00e40aa804f0d22432c26984170ab6165c2c6806305120b041bf83b10a86063c00e84748073128409b813902520a0487f80cf05e60bdc0dd841720ce165c2ca84150ab63fb47ed858d00c6088401c91f903a100e603192410982091c0ff842f0cfe3504002817f035e190401c8ab9133a352a01cce2b0072378a110c4d3202e0a246cd41ff8ab61a547d584b523f2072c66081ff1bb60cb47b741bb9fb6002c02787f51d6247e420992170b2a3f3c6a0886d0376377469b84471bc504a606781fb0aea04a409b813109423abc11082251fb60e1412383d508423fb42ad9281030312d483a41298aea43fc067828f0c2e060402788731fba3054094822283030bcc340862d0aea185c1478281052206041d88357242e0cd41c1831104463abc6789133025a00a48f5840f0c1e179c6a08005053a0a840f08de71bbe18d46f142a19d0213f473a429d9a9a34fc6a985b50862172c11486410b2506062ba82f30d0218b430b828f03f60a0487f80cf05ee0d9c1ea82231d5e0d3c1a4812d053a0ac40c0429d8b820602094c129048d0a3e2e2805120063ff2140c0cf00c109867638ecf09de3822125ce8104963c6c2758e128497139c2748e1a848f0de493842178c6e22f2101c56f2691076e84083350b8218420ebc9e1095a270a0e3c6cb03422a620ddc9db148e2b540c6c3bf24b506066a089af10da379c3198dde805b00b4150415592fa05540ed81e11bf905566a581dd1a75033e1b180ce825717f471a40e9943a2fcc42b879f1e82071c54440cf819e0b0c09584a121fe055417982f70d0203a4793835d204615140c08ef7031a299c0dd8b8513fa2e4c1408b5e837715bc12389f8831b15141cf8f3d031a31c48878a9f0c0a44fc617418d873e443c3028bac830318b456c8173030245e414e418193ea2dcc5ab83b716c103a60c082f7058643fc07b80cf02aa2a245d18bfd143a03a45f9418185ee0b0c87f80f717fd033e161812b21fe055417982f721d646a4295868106c640840678bff0302390c7c4818c8303287442b879f1e82098460140e98ada03a2095c2c300760bdc1018a89040600ec87f89d10076075c179820304960e7409581810bc61a04528911f14910606179803b03ae060410182170d0206ea125c491152906ee3168f2b1b1e115c0dd42178d020c4a095ca4102562992101c1d70406085c1478217040643fc17a86810c42092c51b42f5842e0bcc0eb90ff157e27e4095c5e302550b5e614862116f9085e10182f321fe085a137c44f08a2363a10bc11716fa21545138b810ade1a04614420385ee2b640eb82f70bc62fcc0aa81d721fe0bdc5fe8a1d08060a045d192171cb9075e01d82f715262fc41cf8c0d193e4d720c2c3bf26de080c05f8159042e04f20bfcae715aa2ba452389db157a15b4430412b8922181409541738fd209bc5bb415582aa06140bf85b903d6060c0b9834303ae0bdc07b8a8902aa06140bf85b903d6060c0b9834303ae0bd41d383c305ee0bcc07b868107a209bc316818106ba0a7412a860507ea178c5f884a108d604f416b82b31da90fd631d8c0287a30bdc07b8bf287870bdc0aa817f030a075c07b82f305ee2dc21d3c2f702aa05fc0c281d701ee16e42ad82f302622dc417b85b901ee16442b1857317e62e8c50e8c0307464d221a1ccf118290bd60aa818502fe0bdc0eb80f715b1075e0aa81eb030a332c2dc41bb86260fd454a415585ea055416181bb2111055617a8155001e002c161818103e200ec0eb42b185623c820ebc35d23f2075a144c38f05110bd62ad82c282ab0554161c3630b7105560aa81bb8a66136a0aac4db06c606040f881530c2e04dc098853b19fe009c03b81bb0b3a12d429f82c305e60bdc07b81550d020f7c5f984dd05423fb456c860500bd060609c818106960bdc17a43318a5a40ea17ac09f06c607b418780f7206e0bd2187cf7920450bd628a8bf08303027c0888139030239dc2f18230850f0a1c06b80bd08e6328a178c55903e61c4c1d38714854f453c030426d878213920fbc4b5097a06520d8c04d0d8100ee01d826903ee333c82781b1213603f423783630b72062a0fbc36500761a220c0c4910a9900ee0c0803b04da0bc411282a7026e43140fb42a784da0a9a178c131054f42440fb426da2be4084098852b1ff900ee0c0803b04da026420a90d521d6483c13481e50d0218b415382f505e240dc8af8e6319e10bc61788ee31b9a10d40978ee885eb3b7c75c862104aa2f8a178c449086e3b8475d8ee7025e0b1c6e4403b8fee00ec0fbc36303ed09b613481810d0209b439990eb21aa0c3c1538fdf1fb6357a0c5d32703163b8c22d8ee4831711142238ef283031a040c0868703ca4354137862d04da18540738f2e83031a04134826d0d0e079413790ff21d60bc43bf87811e823d1c5f9818b2616215c0c08a0085e309a4136868703ca09bc17886390c0a1a1c5f942f189222fca0c5cbf30922181431c87811e8e215c0c58a1e85c31a0408842d58aaa0ca2134c26902210b2639985750aba204c0bd8cf11a3909b613485e304da0a9e0f28afb15d61884147c49107e909b63438ad884d31a1c5f881e5077a)))) (q (q (q (ReplayFast.packedGroup 6 0xf040938b78842f09a454941ff8222289487f826915262cd40ff8c0c83af0f041cf8dab03ad082e38a86c9144a081e9378c0c83f707640fd41ff877e15547bf41a98486228c45f41a782aa0182058c1a102d902b643c8a90806729ac59a40098ab215b41df81f5073e080443c83e924b638d488987130e2a17fc7a1822d0d9208648de81a9034e02b401980090faa1a6434980b1050611c435f86f50c8a0c8418640a3a1fe453c05141fb873e0efc4d283e90e261c547a18f4726d247fc60841e98e263f120f3d0d501a1028605080a900de11920f1d0fd0525075e1f390d3259609b41a286410bd2196c32941c7847619343058298838b0db426187bd08ed07061cf83a908ed01c68278071213506ee0dd8495073a0da20ddc39907460db205dc0bb0729034e1e281f50e1209ec97e40cf851a10b2036c0930bed00de01b80cf00da034c6be41b1838e1b2c5eb41af894a44a424f419d8c0e45fa0bfc6150b16393a09fc11f01b904ae24a850522121492068c1af027e0ef4095881101a206d2095c237025643740bf85510aaa145a0bfc0d1027e0ef4194839f0b1617b423c413f81a205fc2b282d5068104ae06886150b1616e472740d182560344344412b805a07ec33283dd027e04ac827819d076a037c0d881c10fa2121c2cc920882570344095806118ee05461b1823e825748ec0d7817f027e1604095817f035e054491d813f0b0206ec05f923b073e0f9488787150c0a1b249b7836a83770ec40bf813f035e16041cf802d057e09ec88783e50c0618143898535068e1bec12a884d059504fe0d7817f2492018409f81bb06ae05420ddc1c5005a413c68183b501be06fc33e4151a476075c0dd860502a106c60d88d0283af0e7c91d833b06d60ef4888413f827e1adc0bf905c837715641cf9238835f034402b417f81a222d20a8d2f5093d04362c5923b26521eac38e8f310c3a184c1b8854881a30344341835b021a07a40da40d18026034411b410d82a2034431685d5036a05b401688230b863b12068c10d01a205b2086c10d012205fc84d80ed26661bec1fb823082ff024413e83ab0baa01942919332821b04343ee84ed266e0192068cf750f523cdc2ac83ab02fe02441a987cb01ba0c640b0820701a215320bfd16309da3dd43cf8f4125061a0c0324165813e12840a140cd8c5e0332096c9cf26d228aa094c621227e49a487287db0f61049e2b7820a81a7033c21f8d86819f00dc0368455087a35fa036c45908ae110201bc9731e1e116c2228f10805b0bdc01b868900da07ec01b85b905e6426c1ee80fd020200b4118904f1392465c6a0406d806e0bcc17b8057000f001c1cf83e30e2a3d1c8ff854c806f1a04179803705ae0bcc17b920302e500e63108afa806f1a0417982f70c5a01b42ba8039006e033c0938e7b0942034c5f88b79182618bc5484127819e00e401b82f30c5a3544148848f024e38b41568e93042e3a32093c44d1f4609dc74640cf80720bcc31680cf1cf611f423f8e930566368a067c28100da15c42ba8037007214e429b82f30c5a033c09b8da30356120c0e883491d260d34152403780720bcc3168291027200dc73d403985e618b401c8e6081a709bc6c584531e5500de08b803680db01b401c82f30c5a398414090ff019e0a4408b81271cf604a401bc133025a368c6e1803708fe02b406986b30e4a394c746412985e618b406790ff050200e403681271cc239ec6a8844d025211b413441278c5a398409c8d51024e04a674281e11bce04a480b80ab21be1fd2094d1ab06ae437c3db41279aa21284742845104d101b6179862d050201b409c81aa80db0bcc31680391cc20a0473d8e0300fe185c0d58e85026613e46d18e99000a11fc262938480730a0487f80cf05e60bdc094803900fe01b40ac804f024e164430b900310e6420420a92df0b2a419c219842b0d0205fc27c80051f6a0594716417f80fe05cc18984f91f6a255c3a38d2c824f01b4027803902520a0487f80cf05e60bdc29b85390ae615c469181270ea205fc0d5831312ae155c8e48f430e260fac0b941ab9d0a35440ef8e0282ff033c0e8832f069a4122093c571024e04a403690c100fa0bcc69185730ac6013c0ac828121fe033c17b81ab031e0d9c00b833720d610cc002817f1c0639bc3a98e98835704b401c857100da0ddc07c81270252430403e82f31a4615cc2b1815905020bdc1ab920f000a14540b2817f8626255c2ab81ab256905967018e6f1d1a3904139875481d318145f9407f8a564282036c2f300721a040dd900b035e04cc198812d19fe011403e8129050243fc06782f706ce01b40bf90111a523eac22f88d102a6066c3168005246203a46ed807e81d318b42ad807f82ca01fc38b83eb01d105960f181e702ca139c3ec86351cd505fe02281d70a56156c0bf41d7808a164429984db02ff414c468841480db1a043168367008a2b6420683eb0e2e01fc0ff830f024e14540eb817f00da10ac468859524e6400c85041d78a2a174c27d874703ae36ac56441ff80fa066c80881e311a221b40a985da837706bc0998039066204b467f812905e60bdc340835707be06ec8d0920c83770ec4022935b066a0b0418885c111a2105a0d7c03902520a0487f80cf05e60bdc1488155035e0ec434091ab06ae408c2b883df0a5614c490684f5066a) (ReplayFast.packedGroup 6 0x71205ec2b718ba3cb2052c365012f05ac0f681ef012e029460a815703c6497a052c097017a02940f6835d06c603ac02281090832165421684fb044904261b1835d017a02940b581ed03de47e481b822481d707bc26e80bd03de2a7c04ec6630995025e04f81ed02d60b4c3c58097013a410c23080eb053e3ed413786b7047d03ae0b5868103de07b40b580a5017a0d741b182d3013e1e2c03e809d01d60fac3898f4116f6410c161845f21b613742c240eb86c603ac45d89cd14e20e8c0848a8681d715d4827829f01d609bc15f42c39172272c9768a7e844b410c3c5863d151502f611282fb03de05ac05e807f059502f6188822505f60114640918705e602940b581ef012604d409c8c59082e3f6c15e82950cae165429d84b908de0b0c05e842b26b63e7407b8ab286230894179903703da0c36821878a86030ec48e042fb85e6089481b82ec85ef3e7455842ed85da39ac740825d1cb90a5e17b8297053239d217bce5b0392396207fc0ff1ced0bce1ae81ed02d613ec837806f06c60894187908b085a467c17942f5853a18fa179c595094e1adc04c8139025e122c12782e91b963e7414a8ab085db0bb414482991cad0bb673482731cb50b5674084eb1bfd089604f82d50f16029417682251156220c4544225844a23fa176c0a500fa0bb41798bf307560422179c0a5013e0b543c582ed044b0e741df83e30e263d0c8f7822485db28741df82e190f2289a16ac16b03da0b4e2b884fb09f2118403f42cb808a195c20a42c9853a2b620b4c16915822b343c88ada858706643fe42bf82e6394215bc4e909ce3872158cedb1dca097477942799db20a2476b4257911a3c02052c16b014a01b60f7855d07da0dec3d1813501aa01fc03640a582d607bc3d1803f014607b401292dd0f16029427d84610465078e0f781ed02d6055c2ba822307b2369c60a41578aea088c1c18c15013204bc678807f02ad06be1c2837903c505ae1ae8365035e05ac039834b00ae0d8c07b81bb800e1a220d7c05706c607b412b839f03760f9438a8f47035d06ee11883630b72388c99581b482d70d9408b805702d606ec0b642578b0e413c2c4416b823e05aa0ddc3e1023e06ec11b81f301ba08c4039807d060e0fac38c86ef0e2a3d1c364871307760d146ad84bb237a3db438485eb02ce0574060825704f10ab62198408854b10cc28942a188661462047c433011d00ce2288032853b178c019429b88a600ca14cc44f00650a5e22580328527115c019428f8a1200ca146c44700650a2e22280328513110c0194287887a00ca140c43b006509ce21c803284bb10dc019423588b600ca0f2c4590065072622a8032836f0e44144419fa17208d20b7c16f059103de1f080f6804300840684191822e0ada064c1170191062e77b882082ff0794068417b8aba1e8c020876e825740dc0c441278fea405a087c18b0065001e340800681ff112401940af827e48ec97a4007815e12d4003857709ea064400280730ce603fc255825d193103fe260807309c610cc80384a91cfa39d473b86410a26172c3a2878d0cc102be0cf8273036e0faa008c58b0c2a0bfc727400784e61a0c00380af092a0db400884c702c21f2430284c280230d7400840af81a203d41398117000e03741df82371022049a008c68304e6001c068811700ae03742c385a5002214d41b584cf021e02ba008d1ff0f561c9c0b64007800e421c30c862301a209cc2dc868302fe004409587930382162c07f80db013205ec0a1820d091e15147a5417d8382161c35e828081ff09cc2dc800707b605fc34180d1210e188c008812b0aee19940e4817d01fe3f0c0cc8d991ef2222a0bec2e507160a2c0be809324d60bb20e4c5770c4a203a095c12b14a60a1c06e85870392120414b8506839344240e44287893615a4285829b091904ae09584c6802315dc92b903d03223f24008417f84e616e400383f902fd06de38a8f47036d001e003819e850347fc2c5886b0a2d09ce340811e800f0344003426f85f600b418042698a1e00ca12acd4d1cee04746df42479e3a3c5c70a84fb09d61e2a121c5f90a8503ce52580f3157d07ee8019022839f178403d85711f6905a656d89d902d22b020a9c06b251e3cd40e7414f829e054c05c41a7a5be069a05cc1f1034d029e3558475017204ea00bc00f002e029a0efc1fb1c99077634e81df03ba078469e41df9bda374c0ef8d38831306242368032847f393c726823b8c6e39220b8c04300de40dc11d83b1014a029c0b88287004d08ee216859525f108964088008844307442d68e0e81130224019403788d600dc019421780f24272105c7ed0065081e201803283f7392431a8e5082234c4c98d403382221a1c0198bf0824f07cc057403385c200cc60c40cd9e8a4b6a056c2d31f0d00ce1e08127006628941ce820b07d100ce09380cd00660f0408883e1056e01841f587131e8602b4548856f03f6016c10c8bcf0336332c607835720962eaa056c0cd0782220c05640cd80660f040668879120d0336571803302220f8410380cd1449081e15b80610152021c6a181ff86021cac181412780662422066cfef040d00ce0ff82170066049c10b856f03fe0e7408b802d04422f3c9498da1019a367c8378c11033613ea110c127042e07fc1ce83c11f964912093c1ff073a085c2b787ff022e)) (q (ReplayFast.packedGroup 6 0xa92073c1c9046a39e409c8d4e802f02b407586810042020461b808106120084577802d002e00c41cf83e90e2a1b2474f820f13d102b6010811d01022ffa00bc081004204745ff80eb004200b40408681186e005c250887b0ac6043409987af073e02b430c80e6821b00b41848021010203ac2ae86811542047400b826f094221ec2b18031021a064c1cf80ad0c320b6c9658d4116090436167835717bd02b60758017094221ec08e826f021a158c29b808106121574340802115de07e401881d9005a064c1cf83eb0e263d0c09b813d01b62a846cf819b02aa0d9c0ca8209029a02b209bc0ed05b2086c6a08a4c821b03ac0408021005a04cc04d87af0492210c4e040e7a59605dc5a840178042020461b803104d2005c6a5808915ed020607581850a8a15742ad808101d615742a2811d005a039c086866f0f523cdc1eb40e781d6156c2ae854500620c241cf80e7153e19bc3d48f371d3e2742073c5450c0102060188309005a008c04080e7026e058a0c2c02d039a03ac2b88591027212840168615030900562ca82fb002a3f3a0c2ce831a9e08d474541778aa20ca20b4cc2923c22a520b1c309005a2a7c12d8600826f058c0c641319a26079468c4017806207640758133002e05ea047c55d0b050086098808f005a185401880210346138c18491ab1c0104c604b808f0042138c018802d01ce02dc9b481d31e861c4c6f9408f8062008425681a3011e04c40738137005a185209bc0eb09c600c41848e831c020a3c2508137026643043d1413783b226bc0bb890108d504c6098811d174504c60988c8d0061023e0168031004204343eb8097005a04740188021034615b40478031034615b408e802d079a31ac36a8f4705ea38ec7ba8b12811f023c5708b33144608e42ac836f1c7504c608e8bfc811f047404b8ba8804304c418489d1061200b40478023026e19cc1e08485004104de1848097154904c61848131011e025c1ab8b7b061200b42ac80231c6904c604b8031061204745448a751b7a2a9204bc68101d5023e184811d151100c6030835d006101b61058fed049900c607580610062023c2508137026203ac3d190c506fa0e5c1bc91530d2201b408e826f0d0200b430a83090622082c18580e7004602dc7dd83bb05de18641f28f3b2279023e03080eb006201b4153855d061204740168117204601fc2c8857303260c841378615031200dc80f82c5082a106c0e785af0b2a3ed4029808f0616008c37480b7234a2a02047ce9700be3a2c2e592850ee21ddc7ac86ad04be023c6b1403181d6018410e80970d0203ac25090230a8a01fc2b89089013e0c2408e802d0c2a0614018836308da3e0402f816916f638d204bc21d00c203ac179800706c6025a179c57123f212d40f584f8812f047404b802d0c2a0c24179831101ce02043748b7b0a22096a179c11d012e00b430a8f810d22105420981f1001616540418fcf059309346a0819c830b03ac81185450612047401680e7004602041cf83eb0e261c547a186c905e60612126c325049a0a241468d88849b360411a8f14806315c4018421d80c20874126832d18aa00b430a8139023a0d8c31e80e705920c92196c02d049a185408e813906c618f40738310864b3634794828b1e31093618480a50642062401b88e1082d0876030824d0b2a03ac250809f005a087401b424d823a0c2407584a1013e0c84016824d06c6185431e846b01ce41bc02f8ad8864329144448188843b3ed483c821c86230c446c48d7905323632188c3111e1208d47864311853600cc79441cd8c0e0732185c60517a502ee05d85428613079c08e826e85f7165c23a42f5823a2872040c9e90c120202073c11d005a039a169cd4b0512351a117cd4d045e352a14bd0b918b2050a07fc58f052e03fa157c35d046e015c1f587150d9212ec15782cb82c204fa161c29d1c9902c606880b101e90ade2d386a924c1081614283d30e1e0812158c9b9055f1a0418c42819ada0a0476c425d851609746b342a3856209e613c827305323b8a150c087189e350c62682ab055e0a8c5618d40848f047c064423f87a60a14954422f85323512012c0250f15089602284170b2a10b20e3c4c520b23e7c15040ff9cba03fc7404055a06e343c0a0402180aa00b459b811d004233d41128aeb01d6474c71a87150e32154437b87010d46071c611855d00fe136c1928bac844b03ac2ae83b321ba0a9c862813720460e7c71a855114ee1f5c54f4055823a0b14137403ba35200ea01ac27d0c4244f43d88f470dee07d41e583a90dc218a48fd87690d7e19ac2a880350c86015210ed38f0279047634380ea817b02f412340a18142062207cce2701f234fc08e8db083df021c11841c7891e128417a40eb8b720d5c075417d800e0192075c3ef02fa03ac06884c881d700b40be80eb0aa2034401185871c6905f61f7805707de00b40758215098205f20e2c3a904fa0f240fa854f03da1b84894821d0ed20d7c2a98521038e1e7c89680350df608bc384861f038907b637c87a7225107161fb8309061620e2075c5b906c203aa086c3ab075227a2075c1bb07de16e401681c106c60fbc0e280d1021a16e401690dd01d5078e06883ff0a1a14041d482030a2d07161ab85b8821b0434285415784ea34ea086c5050a1a1f5c2a5410989da1f5c07a40eb821a) (ReplayFast.packedGroup 6 0x1a4084406b800e1a0c08f801b092a12b424c405f8bba011e7e7801700de044a01ad13f05c500ae01a835b0d06023c015800900e6006c05882370b163fd42d0821927621b52015c069001201cc01a835b003607642c58615002e08840048073006a185400b83af06b60d8456e802b0102017c023848900360764837926d0f2e4014849405f8102162c034806b00be44d49364081820a006a035c58b135e006a015c02b001201cc01a801706c22b7430a858b00d22c042af93a7096a3d3408180bf09ae10040328141091e128c22e84fb226a017c1f88711068d0196037806b09f500d606a80568057035402b81b500d201942b0868305be00ac01a823680570ea430381f5003600247ba8aed0f921e7c065815b0055019601a8683046e06d404085590dc20192040c1b500d20024039801705fa181c3108e4f0bde394201ac09106b6162c0da8683011e020429a82e3105e00d2040c08f036a1a0c1ad80c901021482064c00900e6005c2c58615036a1a0c1ad801b03b201a40f681a11c1e40b406490dd038a078a064c27d0036076406480bf0ed103561ba83e1003601a400380d508f613fc0e087d681ab01a407a839b06ea001c00d83bf0efa474c06d871503463d1c89b84d080370c64004807302d6035430a858b0036037400b8ef91ae203949438eff053a09dc0e38e211f023b7206ac01b01aa03740048073239a037c8678cd90a5200240398017035e19fc344401b81aa0024039801701ce1e4c8e683b501be070c66c90670b3e006a073c00900e6005c2c5861504623be414e809f06c635c413b82751c423b0c1ae905481cb01a41b983c711060d1a06ec36500c1035606a8319001201cc1b2815081ab001c34483650631034607380d104ba3b5a069c3ab060e034c42e40d181ce09740198d68815f005c725408f80d203d2022c017008a0352034c00900d1022e006800b007e338a009d06f1a810026009831906ca015c08f80dd07c2045c3448009011e05b41f081bb022e004c34486730562009411b878b073a4b4438a8f470d921c4c38283bb060e07cc7af918d23da156425d91bd045a1afc325864f0bfe059c0ae80c1011606b40728699110a0a0c32f833e8117059c327864b060e0e741dd81f30d7e3d8412c865f0551004e0098057011602bc11b408b822e004c34480110011004e08b808b002603441f7878b01ea047c0ec81331bb2023c4288df5034a05b2068c11f002604cc08b808b0f16076410a81a307de37d40938dd88027022c0ec801307de0d6c2d68802811706ec0458013046e4bb42a6408b81ea022c1ad81ba811705f408f81f5079a15bc36c816d01a2024406e81a1060e1b5436b8f4324d21c1c3898619067a166c129805707de0f3c173827b011503269e093a72009002603980070f16032411b82af0262161c93a8009099d0326039811f01920c6402b839f000e0422004c6db23da0022098d2ed0985040625e84f681fb03f40808d17046a316a080c2930392318a07ec13118bd038e1748dcb1f3a2afa06dc3bf059a086206ac04b028503164588b37018a289a069c0d30d8d03466db816c817716d411e40a3a29e038a047c08f0d06023c00882ae811f0d6c34440898ad609b200fc0bb0485004600980110112028c2ba855d037a05bc3d183ed01b603542ce801e81130044009824700d3034403940118022047c008806104a21a040ba818700d2005c04787d119e20d0c01881530282128414781e70c5a01dc00b8dcd02fd01a6008801321220224034806101fa01c6038810081fb0944199832b030e05d486e83b3218a15d468a8e2f1e7e076c2538469057201e460a4011802600441b34089802607fa008c0610112004408b80690026202c038401180260d9c1ea8089022e0044030813701fa08c4009811702720a8480d937905f233bc1a78d408273045c00980e1060504de203803f1c4a087a07ec0610112045c00880fd076a04dc0f78d4281fb01840448117002207546a18087254e0d1a044c011011203f406840898022004c04480e1020102260398089002103f606d8089802620141b3401181fa004479c80890026040618188d281fb004479c808900d201840098071860618546a18e4f010e0672008c08900c2004c0398689213601c400380ed0f1603f464681010abe338c3f78107002103f61f9849501fa127a080c3590a0a145c07ec087092e1a92044c0d1002e018487f85750aba43143d18d1d03260de408080fd0e3e0fec020804f0286128430a82951a8639140448ab5040e2ada034c06900d6107c6ca87a280d315d460a822300d20de494c4137a532101c8ad4133859608da096c2891c99047672f8e8b04e639b2086c42d0b2a005c0b88f5081d7005c0a140e785023b8a056c58f18d1025e2ec85d10bae3b22018c687006102061d4820280632ffc612887f078215748678a81090900b67258e49050e391a010ca8b03422f2200bc097061200c40108081002e02b41cf8aef07d21c547a387131e8600b48ff812d14d62a62016c02d010200845a14017815a02040108309005a005c52d83bf10f22cea00bc01721ba02040108bb7015a0fac38a8f470102008418480e723fe2a62073c0ad07d61c541df81f50e2600b400b839f0982008430a81cd1d0608b40028e8b1d2a190418f827f01ce172c2d887370e96))) (q (q (ReplayFast.packedGroup 6 0xc412680230dd20c2c04791a5016d00b600b81390126027c03280c51fa200b209cc08d00c9007614c801c826f373c14c8dc68077006c56c400980760022051c0a3001102b60568008806300c400440ff81fe0022099c2f3001104c60e78008825305ec00441278cae002208fc2330011045e1878008822707ec004407f80fe0022086c5df001104260b28008820b09440044103853e0022080c191001103ee433800881f3333400440f58f2a0022073cf9b0011039686f800881bf453c00440dda046002206dd0eb0011036687f800881ab1e8c00440d3a1220022065d0250011032630b8008818b15c400440bd8ab6002205dc5730011029e2ba80088133128400440918b220022046c58d001101ee2ae800880cb02bc03280171c8e027c00b812c80cb002404f80990126005c03286170b220a5c07f4065802e320409a8cdb1f7610b441f86b7021a372c14a82bd05ed016605281f0806b00d476c829b1ad900d611a82991acd00be2f880a6803b005c66d82251dba18c476f4001801214dc2978541072614f405684a1003a0004912802f0d0e0bfc655402f80120e242a083930a7a14dc05684a10cd20e443338665028a0b9492782ea803b14bc00083ed0422036400e802b0b56002429b83930a8214f405684a100f6118420f80650619007600d826f1955000600e80090a6e0e4c2a0853d015a02941ae81d909420d941b180bd03d600d4562802f09ea1e2c05d841d000246ec02c8cd6800300042a085370a5e14f46698c8b0646344202cd1bb01f60e82017c00903b21284334866508ba46d4837802f18c2319462b857d189500be0ec80911912312494287730eee1b7c356802f190a33443ba8cd6805f00bc218808d052201641818cdc8123346c68081c71a4900d600485370726150429e80ad09420004048845d20de35641388035038e321c68040918a6e14f427a878b0176107413b809119a902f629b853d014a076427c80090a6e0e4c2a0853d015a12843c5904308ba32f46278caf038e331a05dcd1b1a1a139c693409195fa335a00ec0090a6e0e4c2a0853d0a5e02b40488463003a1284000838d25d20cd426b92b28123007403dc009063614dc1c985410a7a02b465e8c4f13ae331c03d8277197d01ee4eb85bd005e090437186df0e521dcc82c8caf08ba32fc3af8cb2803b00242a083930a7a14dc2978061015a128400083910122007403d8c83022202ac83a82c1018a31d203dccbd03c2313a00ec0090a820e4c29e8537015a12842308463003a3a9c65e89d71906331c33183231769007600480610a6e14bc000839107260e2429e811101564bbc0209075003a052c08082c10e3e1e2c03d81a9004631fa048c0090a820e4c29e85370a5e02b425080911906136c109409180020e441c985370a5e14f408880ab20ea0b047f18cc280f7068c64b402b801215741da83ed012201ec01580090e5643fc05190090f163ec482140b19a2a015a048c00921fe028c00d802b04ca0d9a03dc009076a15741f68009005643fc0518091001601ec03b81f709ed02460048245097a052c004857109f100ae00490ff0146006c0158366811f1a04004408180de4272039c009076a4412015c009076a157401583ec80d323244599235118d00f6234820a80570024015803c80af3ce4004403d80121a041e9833721fe028c1da82850aba07e4162806100ae01a410283950dca13041a48ccb0f1608443fc8053012201cc14782b91fd60204147800508d201ac27591b50bce37c46fb8229007a16fc15687211eb21d9413186411c1501ce029833705220b1403980051cb601ac0474091850a0aac3a1824e811f3564714803d0b7e3f5c36e86e31eb21ca413182ad1ac20a6c766407380a60cdc16280a9047e01bc1559039017a092c12b82610b7a01ca040c06f208501ce01e85cf04c61b9c156406b8b960b52034c00900ae0f4c87f80a30aba14f426b806880af00241e990ff01460ed40fc8057040a01a6802838d06a1015e80583d3050a015c00481f9076a32443348537071a134c87f8337052215741a8841f00c641d420582c104d603646b985c71f56109c3c5841d13ae329415a85bd1912349202bc009201607e414283d3076a006c1ca834900ae01a42e08779262e0acc79c406980120a141da81f907a60e541a48ccb060a056464890ff014601a4054806b18aa00da035c00921fe129a034c40b04d60024205900b076a0a1416082bb003643fc665878b01461cac03490b1208501a600485e719961e2c805806105220cc42fd82dd20862534002806904aa03e411485cb0b6a350456c928507d61dcc38a86df0ece1c0419380ba80d323fc25688c080af002487f8ccb0f160ed42ca84170d6e47046b98427208500d66288c5318c900ae0708f3880371a1c004c00900e600ac08f8081075a00d41e7835b003607e406f806b2781006e11b806901ea02040048073006a0d6c1e78057023e00ac00d801705a2124c0698520806b024404080570056006c0048073011e00d411b835b269e04fc1d280b10406148488485008163006c29a91090a2d00d60478057023e00ac1488009006a12dc0948492806b023c00d805702c221743e486c70c0a3d0401a408180ae1a22035c2b714a5015e3418007003601a402b84c9073e042202bc68300ae01ac1d280070036) (ReplayFast.packedGroup 6 0xc4015826e8047001c0c781111fd20462005c007022e006c02f835d06c602943c58189006e402c837800b0176029c02a8c8f016d002e0648007014a0d7401b906f06c606248058055191e017c00540178b7601b42da86df0ee64a142e585cf1d950056003802306cd00260578008801702b45624009800e00ec00a4007800e009c0058009002e350c04a802d213a077a016c0170016009c6a1809b001200e423285c1021a4c840164007807200b40039320805b002400b81de804f011401f8017001201f40a18141016600e4017800b005a00dc0c48ac700ea34bc0138115003605e41b383d30629011603e8039002e00240a1800b006e06245638fb10b82044a01fc07d0072002403f80170282050c3a6800b08da049c6974039802e393400b8e4f001208ea017c009011e0114017801b03ce062c00b8039007e39247288633068900fe047801b002e0afa01cc03f011e01140f3801700723942022c08f013100be0058009005e026c022403f8012034a007c00f007e04a2017c0a7005d008618e802080770294054402d8036005c004802d001604240a0804b031200dc5638075004e0134033836306ba00ec31e81b3022d00ee004802d03120d8c805800b002e0d7426f8d5f007501360058017001200b40258141006e01d403f8405024d008e1808302802702d405281f1009a008c14e837700261e2c6a087850495004e052835d002613ea026c04d014604cc052835d0f16350483790428147023c05281f103060d8c80590ed21f23ccc0728f8d1f621e2c948809f000a0b542758156809b02941ae836303e202e406284fb20de3504863804d0146065c25e84f8817302941b181f10f1600949a690431f6a3ec42ca90ed1a81008e0528022816b023c00d835d016902de9ca89dd14961b6c56840b595b22dec43c8aea815f002425340018702000200ac189002a00da056caf52612277204cc1e70c59019e004807b01ba019a041c0a701e601a2036cd9725c10116022846c80cf20ec83c4065878249d4611405580aa006c032405580aa006c0414055921a0f841cf8055020201840338a95077e45ec38987151e863d047a391c90f1603140478c2902d244f425a86330c92308a02ac90d073e289c0338a9500aa45ec38a86c9237a046c10080070f15019e1f0808f01060e7c2478c2907824dac38987151e82034c7a386c9144e463431986790ad61e2c07c8c231d3e4c24030836317590196041849700c7023c033891a80bf047c0124055892e33d45138a95185215642b78e351f3218cc33c4047834a0c740d189cb16f6434c54f403585b2039a017c3d5006a088a00ec3030fbe09ba005c00b003a40dc017401d8016007462c80090195002e00e800901d6011c0058036808f02f485c401d85da03fc005c009002e024406280548013007405e800b0132005c00480af028e029406284b5207a18ac81940098016026400b813b0012034400e800b0132005c0238147070e167c7d6806c8013017c04c8017001216542e0804700c5002600e8099123a4dfc04c801d002e32a40368c5500be026400b800900c70194031824c80bf002c00b813b0132017c3b080b51fb602b43bc82bd1fb60b22056cfc3003a02642088f8d20ce066405d81fd015902d602f8099041502be04c802f802e391c09680ae803b026405c8fbb016a007405b84130016005c77c8da91db6011c0178ec11de6120c2ee812f014a04dc77d80cf00c20b1c1348b7e8173026405b841305d9007604c80b70826002400e8099002e017c13c401d8132005c00e86311dbe0a64943401d8132005c08e8311003a4a1a05bc5950132005c02382a318b2043a02fc00b0132017a05ac099001102b625c80ac808f002c04c804680db031425a80ac8017002c09a80990045002e04c801700da04d400581350132005c0368d4d1d020a2c735406d8f3a165c05a85951ee63f6c85c8fcf18aa031425a80ad03f20dfc1c782bb271d018e30c92870c623b941458d6e807302dc51b403587aa06fc39d402f806a3b6c77980331add002600486b7085a002444b82ec8013002425380370312035c6994023845e008c11a829b1cb5008e74080331cb9002e1698235051a39a2004c08f0bfa4c840058023005e018c004803d00da3f6c3fa9281069e35040bf803900cb3a3474282351aa1018e00b8ca9005e002c0328d33007900be031800b005d008e031800b004600be8c382ec8047018c005808d002e32a4864802f015a053c01184bf0172134c01e402389f6002e00b8ca90c2a036435b842d08523f3c032800b00f2069c0f883630045018e00b86b7062e0bb40228fec802b037c62a8063096a031405e80fd0a86005448e812681bf104c62c84150b2a46cc01b40d78196315409540b78c4227e204fce3f1c7a18c47204093959e290c4418acc81072fcc24b88fe80cb031405e81808097042405981408063005c181402384ce065c062814f09f10026011802d007a3f6c01b80170062067c05e808d00360194036824d1112104402587790d6e020c307813b090e17cc1bc82e7001223ca032c017033e02f440a8fdb0bfa0af43ce804b01ae0bec032805909a613540db837f1d0d019600b85fd057a035c0f58d9921c203dc0744031805a1854126819d002e0b0a011c02d007a036400880df01f6454c92b835d1ee6)) (q (ReplayFast.packedGroup 5 0x1c4c1168f4124ea458c1ea878b1e9e15ac8a6865501da19e42e881230c3600b439b80030dea12cc34c40318d92018401b839d1d3e2f4c0188064802f005c1e082e0803b001c02a401780362872009c01b003a2874003803b003a274400b8013073e066c0669124803b00dc01d80171c6e001c00e92db1e861c4c7e28037003620f201fc08f146d005e01d801b00c2005c4e88a1d079a0b8200bc03700364bb45f98a9500b636f400b8357175900ee01b808f18524bb451b4039801200dc43c83b90d3e031c7a74037800e006c47f800700c62432015c70f005500ce2fa86268063001c7be81d70e2a15ac07c878a805f001c28d402d83e6057a014c07b0ef5009e0e38032804b01ec0c9400f8116003a011c07b0b6500060008cb68043006c0804015817a0bc2004c01b000e00540628009004a029c4e88007002a029c4608015014e2a2400380c50f16158c1ce80210782449404492750e261c5438d86590caa3d0433c861b000e07cc00a80c50f16029c2b185290a6615640af8d2b0dfe12c454f40218176029c55280158176005401083bf1805008605d80151806001c00a80bb1236008405d80151ee1008600380c50012009405d8a37002b001c0628009004a1e2c1e6801511fe4a4c01087130046229c1aa859b1149008e003801511fe07a4010c00700120f340538563004100560038015079a0024053856326d61c4c010cf43043200760cd8012802b001c0628009004a37ba004c0c5014e14a42998023002a002403c900909b5002604680a7001100560118061018a029c00a801d0fea01040144015800e029c00a8021004604c403080c50f1602ec8d5835700520ccc6a08af5008e4842010c08d014e0314011810502ea2404004401d800e15fa00ac0c5014e005400e8d2120120234004401d8046018406280a70a52119c1068021004d0056003802302620184062878b014e02ac01487f503a2042c03c82171f6a00542ca824f069a3504046801d1b6a01a2014c0c5014e009e0aa903708c20022011c007004603143c5808d000e01543e94023811a00dc06280a70029008600380c5014e146a00bc3c124ea2f4a00ac00725d2089a005c02103622dec43c4009800e01540058061022e008c00a8009129a1f4c3c54009800e002c69a81170012119405080810262010c00d878b06ce3e1c91880831b750056003800900aa002c08b831b06ae0d843c587d30262117c03786eb014240046ca84e10d6e00a4713801501e2005a011c00700aa002c0308117031200dc0ee813106ee1e2c647802306ae0d8404981a51bf5008e003818900c201540ee878b009e006c0348023239e) (q (ReplayFast.packedGroup 4 0x4c0e580f509ea42dc20d8d2f095e35047c6809315b2025c79881210e261c64079809f0d760b14115825f067204943768149010a03bc5254013801207448d5834d06923484269801e801b01e40068073029602c2006c037001201e403d8091015e11740088021003a00040068013201200bc06a4013806e0024003802103f201ec07284f30d8a00a2006c0370012001c03c807b012202bc047802103f20074000800d0fea43d48be8023084613cc2a18025028a00cc07140038036000c02e8003007e000c0098015003a006c00b826f006e039c0769185011e2bcc04386a4802f002401b801d011e005c073874f01da041c8c2855923da21bc97a8b3f017e00645d94015806e004c001839d003a0ac406d80a5002a392c6a1808f002e039c08180ed230a211c2ac91ed22260fa459f80270e2a49540288e44802f18b401c82d71ca1005600d826f006e029406d839d01ce040c01a80ed230a023c42383e90e2a1b2457984bb1a820564028809d09ba30ba001c037002e004c00d883d000e00dc1ce91250e2a1b241e081f30e2608b47a09275003a156425d8159000600c402c81b90f1615ac8a690db0caa19e42e8861b005a005437a84b117b9000e0038009006e0e7489287151e8e46347af85b70d9246f406080c30ab21c6435d83c103e6) (ReplayFast.packedGroup 3 0x1800f001200dc0108061001a01ec04880af08c211740008011011e006c0028007084a13e425e80b10025001e00380370f16002c16a8d3b1bfa38146fb806b010a021c024400f800e000c006800e8003001c006800f001200dc03d808f003a00040488011015e0084030800d002e0054316801b08c206ac18982d702e6155c43c40178036005c2308012802f001c007c4fb061900360038037004200340079072801b00dc010806100360034009c00700e1003601b800d004201ec00881f9076a015c03980e10296004c058401583f200aa009c009006e01dc0298159017e066c030808f003a000400d803d000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29032 : (runProg 6 (evenMask 217) (s29032,get4 s29032 0) p29032).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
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
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [12] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h24 h39 h56 h62 h80 h84 h92 h102 h103 h108 h124 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u28 := (R u92 Z1413 92)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u123 := (R u128 (R u124 (R u92 Z3085 92) 124) 128)
  have u122 := (R u128 (R u124 (R u92 Z3091 92) 124) 128)
  have u116 := (R u128 (R u124 (R u92 Z3096 92) 124) 128)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u64 := (R u128 Z3264 128)
  have good : Claims4 f s29032 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4224 u39 39) u103 103),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z671,Z5116,Z671,Z671⟩,⟨Z1712,(R (R Z5727 u39 39) u103 103),Z1712,Z1712⟩,⟨(R u56 Z2737 56),(R (R Z7302 u16 16) u80 80),(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨Z147,Z4656,Z147,Z147⟩,⟨(R u29 Z1057 29),Z5252,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1940,(R Z6144 u108 108),Z1940,Z1940⟩,⟨(R u128 (R u124 Z3296 124) 128),(R (R (R (R Z7468 u16 16) u80 80) u108 108) u116 116),(R u128 (R u124 Z3296 124) 128),(R u128 (R u124 Z3296 124) 128)⟩⟩,⟨⟨Z331,Z4852,Z331,Z331⟩,⟨(R (R Z1252 u84 84) u120 120),(R Z5402 u84 84),(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,⟨Z2243,(R Z6548 u116 116),Z2243,Z2243⟩,⟨Z3564,(R Z7734 u108 108),Z3564,Z3564⟩⟩,⟨⟨Z499,Z4980,Z499,Z499⟩,⟨(R u93 Z1488 93),(R Z5553 u102 102),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R Z2456 u64 64),Z6851,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4452,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z772 u80 80),Z5143,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1789,Z5782,Z1789,Z1789⟩,⟨(R u56 Z2796 56),(R (R (R Z7399 u16 16) u24 24) u80 80),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R Z188 u84 84),Z4750,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1122,(R (R Z5286 u39 39) u103 103),Z1122,Z1122⟩,⟨Z2074,(R (R Z6293 u16 16) u80 80),Z2074,Z2074⟩,⟨Z3333,(R Z7494 u108 108),Z3333,Z3333⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4904,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1317,(R (R Z5446 u39 39) u103 103),Z1317,Z1317⟩,⟨(R u45 Z2303 45),(R (R Z6644 u108 108) u122 122),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3632,(R Z7798 u108 108),Z3632,Z3632⟩⟩,⟨⟨Z518,Z5007,Z518,Z518⟩,⟨(R u29 Z1505 29),(R Z5599 u102 102),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2512 113),(R (R Z6941 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4531,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z907,(R Z5194 u84 84),Z907,Z907⟩,⟨Z1825,(R (R Z5831 u39 39) u103 103),Z1825,Z1825⟩,⟨(R u49 Z2895 49),(R (R Z7419 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z249,(R (R Z4776 u39 39) u103 103),Z249,Z249⟩,⟨Z1146,(R Z5341 u84 84),Z1146,Z1146⟩,⟨Z2136,(R (R Z6330 u16 16) u80 80),Z2136,Z2136⟩,⟨Z3417,(R (R Z7572 u24 24) u116 116),Z3417,Z3417⟩⟩,⟨⟨(R Z404 u80 80),Z4930,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R Z1383 u28 28),(R (R Z5481 u39 39) u103 103),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u109 Z2325 109),(R (R Z6780 u16 16) u80 80),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3719⟩,⟨⟨Z551,Z5050,Z551,Z551⟩,⟨(R u29 Z1557 29),Z5642,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2554 113),(R (R Z7077 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩,(R Z4015 u102 102)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4597 u102 102),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z960,Z5223,Z960,Z960⟩,⟨Z1851,(R Z6004 u108 108),Z1851,Z1851⟩,⟨(R Z3020 u60 60),(R (R Z7449 u16 16) u80 80),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z290,Z4825,Z290,Z290⟩,⟨Z1190,(R Z5372 u84 84),Z1190,Z1190⟩,⟨(R (R Z2188 u108 108) u122 122),Z6416,(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨Z3493,(R Z7652 u24 24),Z3493,Z3493⟩⟩,⟨⟨Z471,Z4955,Z471,Z471⟩,⟨(R u124 (R u92 Z1452 92) 124),Z5521,(R u124 (R u92 Z1452 92) 124),(R u124 (R u92 Z1452 92) 124)⟩,⟨(R (R Z2381 u102 102) u126 126),(R Z6811 u108 108),(R (R Z2381 u102 102) u126 126),(R (R Z2381 u102 102) u126 126)⟩,Z3763⟩,⟨⟨Z580,(R Z5082 u84 84),Z580,Z580⟩,⟨Z1606,(R (R Z5682 u39 39) u103 103),Z1606,Z1606⟩,⟨(R u113 Z2617 113),(R (R (R Z7195 u16 16) u80 80) u108 108),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z4099⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4278 u84 84) u102 102),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z714,Z5121,Z714,Z714⟩,⟨Z1736,Z5737,Z1736,Z1736⟩,⟨(R u56 Z2750 56),(R Z7325 u108 108),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z161,Z4733,Z161,Z161⟩,⟨(R u93 Z1077 93),(R (R Z5260 u39 39) u103 103),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1948,Z6196,Z1948,Z1948⟩,⟨(R u128 (R (R Z3314 u120 120) u126 126) 128),(R (R (R (R Z7472 u16 16) u80 80) u108 108) u123 123),(R u128 (R (R Z3314 u120 120) u126 126) 128),(R u128 (R (R Z3314 u120 120) u126 126) 128)⟩⟩,⟨⟨Z343,(R (R Z4860 u39 39) u103 103),Z343,Z343⟩,⟨(R u29 Z1266 29),(R (R Z5423 u39 39) u103 103),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2251,(R Z6564 u123 123),Z2251,Z2251⟩,⟨Z3589,(R Z7749 u108 108),Z3589,Z3589⟩⟩,⟨⟨Z503,Z4986,Z503,Z503⟩,⟨(R u93 Z1492 93),(R (R Z5560 u39 39) u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6864 u108 108),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3845⟩⟩,⟨⟨⟨Z35,(R (R Z4482 u39 39) u103 103),Z35,Z35⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z5158 u102 102),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1812 u103 103),(R (R (R Z5795 u39 39) u102 102) u103 103),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R Z2835 u120 120),(R (R (R Z7404 u16 16) u80 80) u108 108),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R Z192 u84 84),Z4757,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1132,Z5297,Z1132,Z1132⟩,⟨(R (R (R Z2080 u102 102) u103 103) u120 120),(R (R (R Z6302 u16 16) u24 24) u80 80),(R (R (R Z2080 u102 102) u103 103) u120 120),(R (R (R Z2080 u102 102) u103 103) u120 120)⟩,⟨Z3351,(R Z7507 u24 24),Z3351,Z3351⟩⟩,⟨⟨Z382,Z4909,Z382,Z382⟩,⟨(R u92 Z1335 92),Z5453,(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u109 Z2313 109),(R Z6680 u122 122),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3639,(R (R Z7818 u108 108) u116 116),Z3639,Z3639⟩⟩,⟨⟨Z530,(R (R (R Z5021 u39 39) u102 102) u103 103),Z530,Z530⟩,⟨(R u62 (R u29 Z1509 29) 62),Z5607,(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u113 Z2516 113),(R (R Z6976 u24 24) u116 116),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4559 u39 39) u103 103),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z930 u84 84),(R (R Z5199 u84 84) u102 102),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1829,Z5956,Z1829,Z1829⟩,⟨(R (R Z2942 u122 122) u123 123),(R (R (R Z7426 u16 16) u24 24) u80 80),(R (R Z2942 u122 122) u123 123),(R (R Z2942 u122 122) u123 123)⟩⟩,⟨⟨Z263,(R Z4788 u84 84),Z263,Z263⟩,⟨(R Z1169 u24 24),(R Z5346 u84 84),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2152,(R (R (R Z6341 u16 16) u80 80) u123 123),Z2152,Z2152⟩,⟨Z3452,Z7601,Z3452,Z3452⟩⟩,⟨⟨Z429,(R Z4939 u84 84),Z429,Z429⟩,⟨(R u92 Z1389 92),Z5488,(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u45 Z2331 45),(R (R Z6785 u16 16) u80 80),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3729⟩,⟨⟨Z557,Z5060,Z557,Z557⟩,⟨(R u29 Z1567 29),Z5657,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2576 49),(R Z7109 u24 24),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z4024⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4604 u102 102),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z984 u84 84),Z5228,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R (R Z1868 u108 108) u116 116),Z6016,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R (R Z7454 u16 16) u80 80) u108 108),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z298 u102 102),(R (R Z4830 u39 39) u103 103),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1197,(R Z5381 u84 84),Z1197,Z1197⟩,⟨Z2198,(R Z6460 u24 24),Z2198,Z2198⟩,⟨Z3500,(R (R Z7660 u24 24) u108 108),Z3500,Z3500⟩⟩,⟨⟨Z478,Z4960,Z478,Z478⟩,⟨(R u29 Z1468 29),Z5526,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2386 45),(R Z6820 u24 24),(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3769⟩,⟨⟨Z593,(R (R Z5094 u39 39) u103 103),Z593,Z593⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5692,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2682 49),(R (R (R Z7199 u16 16) u80 80) u122 122),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z4146⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4347,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z721 u80 80),(R Z5129 u102 102),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1758,(R Z5755 u102 102),Z1758,Z1758⟩,⟨(R (R Z2782 u120 120) u126 126),(R Z7355 u108 108),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩⟩,⟨⟨Z167,Z4738,Z167,Z167⟩,⟨Z1095,(R Z5268 u102 102),Z1095,Z1095⟩,⟨(R u56 Z2042 56),Z6216,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z3320,(R (R (R (R Z7477 u16 16) u80 80) u116 116) u123 123),Z3320,Z3320⟩⟩,⟨⟨(R Z350 u103 103),(R Z4871 u102 102),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u93 Z1286 93),Z5431,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2260,(R Z6592 u122 122),Z2260,Z2260⟩,⟨Z3613,(R Z7770 u116 116),Z3613,Z3613⟩⟩,⟨⟨Z507,(R Z4993 u102 102),Z507,Z507⟩,⟨(R u93 Z1497 93),Z5567,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R Z2483 u80 80) u108 108),(R (R Z6871 u116 116) u122 122),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4518 u102 102),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z5165 u39 39) u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1817 u103 103),(R Z5802 u102 102),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u56 Z2841 56),(R (R (R Z7409 u16 16) u80 80) u123 123),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u1 Z207 1),Z4767,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1136,(R Z5313 u84 84),Z1136,Z1136⟩,⟨(R u45 Z2084 45),(R (R Z6314 u16 16) u80 80),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z3372,(R Z7533 u116 116),Z3372,Z3372⟩⟩,⟨⟨Z389,Z4915,Z389,Z389⟩,⟨(R u92 Z1345 92),Z5459,(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨(R u109 Z2317 109),(R Z6719 u24 24),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3647⟩,⟨⟨Z539,(R Z5028 u102 102),Z539,Z539⟩,⟨(R u93 Z1531 93),(R Z5620 u102 102),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2524 49),(R (R Z7068 u16 16) u80 80),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4568,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z934,(R Z5207 u84 84),Z934,Z934⟩,⟨Z1833,Z5976,Z1833,Z1833⟩,⟨(R u62 Z2965 62),(R (R (R Z7430 u16 16) u24 24) u80 80),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z267,(R Z4804 u102 102),Z267,Z267⟩,⟨(R Z1173 u24 24),(R (R (R Z5355 u39 39) u84 84) u103 103),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2161,Z6364,Z2161,Z2161⟩,⟨Z3458,(R Z7618 u116 116),Z3458,Z3458⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4944 u39 39) u84 84) u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1412 u123 123),Z5498,(R Z1412 u123 123),(R Z1412 u123 123)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R Z6789 u16 16) u80 80),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z3739⟩,⟨⟨Z561,(R (R Z5065 u39 39) u103 103),Z561,Z561⟩,⟨(R u93 Z1582 93),Z5667,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2586 49),(R (R Z7173 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z4079⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4627 u39 39) u103 103),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z992,Z5236,Z992,Z992⟩,⟨(R Z1894 u39 39),Z6040,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R u62 (R Z3183 u61 61) 62),(R (R (R Z7458 u16 16) u80 80) u122 122),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩,⟨⟨Z305,Z4838,Z305,Z305⟩,⟨Z1229,(R (R Z5385 u84 84) u102 102),Z1229,Z1229⟩,⟨Z2212,(R Z6476 u24 24),Z2212,Z2212⟩,⟨Z3517,(R (R Z7665 u24 24) u123 123),Z3517,Z3517⟩⟩,⟨⟨Z488,Z4967,Z488,Z488⟩,⟨(R u29 Z1474 29),(R (R Z5534 u39 39) u103 103),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2409 109),(R Z6824 u24 24),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3793⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z5102,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5709 u39 39) u103 103),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2713 113),(R (R Z7293 u16 16) u80 80),(R u113 Z2713 113),(R u113 Z2713 113)⟩,(R (R Z4159 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4435 u102 102),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z747 u16 16),Z5137,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1762,(R (R Z5767 u39 39) u103 103),Z1762,Z1762⟩,⟨Z2787,(R (R Z7380 u108 108) u122 122),Z2787,Z2787⟩⟩,⟨⟨Z178,(R Z4742 u102 102),Z178,Z178⟩,⟨(R Z1117 u24 24),(R Z5279 u102 102),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u56 Z2047 56),(R Z6248 u24 24),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3325,(R (R (R Z7483 u16 16) u80 80) u122 122),Z3325,Z3325⟩⟩,⟨⟨Z354,(R (R Z4878 u39 39) u103 103),Z354,Z354⟩,⟨Z1304,Z5437,Z1304,Z1304⟩,⟨(R Z2268 u60 60),(R (R Z6630 u108 108) u116 116),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3617,(R Z7782 u116 116),Z3617,Z3617⟩⟩,⟨⟨Z511,(R Z5003 u102 102),Z511,Z511⟩,⟨(R u29 Z1501 29),(R Z5589 u102 102),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2508 113),(R (R Z6932 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4523 u39 39) u103 103),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z894,Z5172,Z894,Z894⟩,⟨Z1821,(R (R Z5818 u39 39) u103 103),Z1821,Z1821⟩,⟨(R (R u56 Z2861 56) u64 64),(R (R Z7415 u16 16) u80 80),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R u65 Z233 65),Z4772,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1142,(R Z5321 u84 84),Z1142,Z1142⟩,⟨(R u109 Z2116 109),(R (R (R Z6321 u16 16) u80 80) u108 108),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z3393,(R Z7568 u24 24),Z3393,Z3393⟩⟩,⟨⟨Z398,Z4924,Z398,Z398⟩,⟨Z1375,(R Z5474 u102 102),Z1375,Z1375⟩,⟨(R u109 Z2321 109),Z6756,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3672⟩,⟨⟨Z545,(R (R Z5035 u39 39) u103 103),Z545,Z545⟩,⟨Z1553,(R (R Z5627 u39 39) u103 103),Z1553,Z1553⟩,⟨(R u49 Z2528 49),(R (R Z7073 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z4591 u39 39) u102 102) u103 103),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z953,Z5215,Z953,Z953⟩,⟨Z1837,Z5996,Z1837,Z1837⟩,⟨Z3016,(R (R Z7445 u16 16) u80 80),Z3016,Z3016⟩⟩,⟨⟨Z281,Z4815,Z281,Z281⟩,⟨Z1180,(R (R (R Z5365 u39 39) u84 84) u103 103),Z1180,Z1180⟩,⟨(R Z2184 u108 108),(R Z6392 u122 122),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3465,(R (R Z7645 u24 24) u108 108),Z3465,Z3465⟩⟩,⟨⟨Z459,(R Z4951 u84 84),Z459,Z459⟩,⟨(R u92 Z1445 92),(R Z5512 u102 102),(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨(R u62 (R u45 Z2339 45) 62),(R Z6799 u108 108),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,Z3759⟩,⟨⟨Z565,(R Z5077 u84 84),Z565,Z565⟩,⟨(R u93 Z1593 93),(R Z5675 u102 102),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2590 49),(R (R (R Z7190 u16 16) u24 24) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩,(R (R Z4090 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4632 u39 39) u103 103),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1010 u24 24) u28 28),Z5242,(R (R Z1010 u24 24) u28 28),(R (R Z1010 u24 24) u28 28)⟩,⟨Z1931,(R Z6074 u108 108),Z1931,Z1931⟩,⟨(R (R Z3235 u61 61) u64 64),(R (R Z7463 u16 16) u80 80),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R Z322 u39 39),Z4844,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨(R Z1248 u84 84),(R (R (R Z5392 u39 39) u84 84) u103 103),(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨(R (R Z2238 u108 108) u123 123),Z6536,(R (R Z2238 u108 108) u123 123),(R (R Z2238 u108 108) u123 123)⟩,⟨Z3531,(R (R Z7673 u24 24) u116 116),Z3531,Z3531⟩⟩,⟨⟨Z495,Z4972,Z495,Z495⟩,⟨(R u93 Z1484 93),(R Z5542 u102 102),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2421 109),Z6843,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3800⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5107 u39 39) u103 103),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5720 u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2726 113),(R (R Z7298 u16 16) u80 80),(R u113 Z2726 113),(R u113 Z2726 113)⟩,(R Z4218 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4231,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z694 u16 16),(R Z5118 u102 102),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1723,(R (R Z5731 u39 39) u103 103),Z1723,Z1723⟩,⟨(R u62 Z2743 62),(R (R Z7303 u16 16) u80 80),(R u62 Z2743 62),(R u62 Z2743 62)⟩⟩,⟨⟨Z148,Z4671,Z148,Z148⟩,⟨Z1065,Z5253,Z1065,Z1065⟩,⟨Z1943,(R (R Z6176 u16 16) u80 80),Z1943,Z1943⟩,⟨(R u128 (R u124 Z3297 124) 128),(R (R (R Z7469 u16 16) u80 80) u108 108),(R u128 (R u124 Z3297 124) 128),(R u128 (R u124 Z3297 124) 128)⟩⟩,⟨⟨Z332,Z4854,Z332,Z332⟩,⟨(R (R Z1253 u84 84) u120 120),(R Z5403 u84 84),(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨Z2246,Z6552,Z2246,Z2246⟩,⟨Z3566,(R Z7741 u108 108),Z3566,Z3566⟩⟩,⟨⟨Z500,(R Z4982 u102 102),Z500,Z500⟩,⟨(R u93 Z1489 93),(R Z5554 u102 102),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R Z2457 u16 16),(R Z6856 u108 108),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4467,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z773 u80 80),Z5147,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1799,(R (R (R Z5789 u39 39) u102 102) u103 103),Z1799,Z1799⟩,⟨Z2828,(R (R Z7401 u16 16) u80 80),Z2828,Z2828⟩⟩,⟨⟨Z189,Z4751,Z189,Z189⟩,⟨Z1124,(R (R Z5287 u39 39) u103 103),Z1124,Z1124⟩,⟨(R (R (R Z2077 u102 102) u103 103) u120 120),(R (R Z6296 u16 16) u80 80),(R (R (R Z2077 u102 102) u103 103) u120 120),(R (R (R Z2077 u102 102) u103 103) u120 120)⟩,⟨Z3335,Z7496,Z3335,Z3335⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R Z4905 u84 84),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1327,Z5447,Z1327,Z1327⟩,⟨(R u45 Z2305 45),(R Z6656 u116 116),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3633,(R (R Z7800 u108 108) u122 122),Z3633,Z3633⟩⟩,⟨⟨Z519,Z5011,Z519,Z519⟩,⟨(R u29 Z1506 29),(R (R Z5600 u39 39) u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2513 113),(R (R Z6942 u16 16) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4551,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z908,(R Z5196 u84 84),Z908,Z908⟩,⟨Z1826,Z5838,Z1826,Z1826⟩,⟨(R u49 Z2902 49),(R (R (R Z7421 u16 16) u80 80) u123 123),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z258,Z4777,Z258,Z258⟩,⟨Z1147,(R Z5342 u84 84),Z1147,Z1147⟩,⟨Z2146,(R (R Z6332 u16 16) u80 80),Z2146,Z2146⟩,⟨Z3427,(R Z7573 u24 24),Z3427,Z3427⟩⟩,⟨⟨(R Z405 u80 80),Z4931,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R Z1384 u28 28),(R (R Z5482 u39 39) u103 103),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u109 Z2328 109),(R (R (R Z6781 u16 16) u24 24) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3722⟩,⟨⟨Z554,(R Z5057 u84 84),Z554,Z554⟩,⟨(R u29 Z1564 29),Z5646,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2555 113),(R (R Z7078 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩,(R (R Z4018 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4599 u102 102),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z962,Z5224,Z962,Z962⟩,⟨Z1857,(R Z6006 u116 116),Z1857,Z1857⟩,⟨(R Z3023 u60 60),(R (R (R Z7450 u16 16) u80 80) u122 122),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R Z295 u102 102),Z4826,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1193,(R (R (R Z5374 u39 39) u84 84) u103 103),Z1193,Z1193⟩,⟨Z2189,(R Z6424 u108 108),Z2189,Z2189⟩,⟨Z3495,(R (R Z7653 u24 24) u108 108),Z3495,Z3495⟩⟩,⟨⟨Z472,(R Z4957 u102 102),Z472,Z472⟩,⟨(R u124 (R u92 Z1455 92) 124),(R Z5523 u102 102),(R u124 (R u92 Z1455 92) 124),(R u124 (R u92 Z1455 92) 124)⟩,⟨Z2382,Z6813,Z2382,Z2382⟩,Z3764⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z5089,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R (R (R Z1627 u16 16) u24 24) u28 28),(R (R Z5686 u39 39) u103 103),(R (R (R Z1627 u16 16) u24 24) u28 28),(R (R (R Z1627 u16 16) u24 24) u28 28)⟩,⟨(R u56 Z2647 56),(R (R (R Z7196 u16 16) u80 80) u116 116),(R u56 Z2647 56),(R u56 Z2647 56)⟩,Z4100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4282 u39 39) u84 84) u103 103),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z718 u80 80),Z5122,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨Z1752,Z5742,Z1752,Z1752⟩,⟨(R u62 Z2752 62),(R Z7329 u122 122),(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨Z164,Z4734,Z164,Z164⟩,⟨(R u93 Z1082 93),Z5262,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1949,Z6200,Z1949,Z1949⟩,⟨Z3317,(R (R (R Z7474 u16 16) u80 80) u116 116),Z3317,Z3317⟩⟩,⟨⟨Z347,Z4861,Z347,Z347⟩,⟨(R u29 Z1267 29),Z5424,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2253,(R Z6576 u108 108),Z2253,Z2253⟩,⟨Z3591,(R (R Z7752 u108 108) u123 123),Z3591,Z3591⟩⟩,⟨⟨Z504,Z4990,Z504,Z504⟩,⟨(R u93 Z1493 93),(R (R Z5561 u39 39) u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z6865 u108 108),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,Z3847⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4484 u39 39) u103 103),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z5159 u102 102),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1813 u103 103),(R Z5796 u102 102),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R (R Z2836 u103 103) u120 120),(R (R (R Z7405 u16 16) u80 80) u116 116),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R Z193 u84 84),(R Z4759 u102 102),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1133,Z5298,Z1133,Z1133⟩,⟨(R (R Z2081 u103 103) u120 120),(R (R (R Z6304 u16 16) u24 24) u80 80),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨Z3352,Z7522,Z3352,Z3352⟩⟩,⟨⟨Z383,Z4910,Z383,Z383⟩,⟨(R u92 Z1336 92),(R Z5455 u102 102),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R u109 Z2314 109),(R Z6692 u122 122),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3642,(R (R Z7819 u108 108) u116 116),Z3642,Z3642⟩⟩,⟨⟨Z531,(R Z5022 u102 102),Z531,Z531⟩,⟨(R u62 (R u29 Z1510 29) 62),(R Z5608 u102 102),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u113 Z2517 113),(R Z7009 u108 108),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4560 u39 39) u103 103),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z931 u84 84),(R (R (R Z5200 u39 39) u84 84) u103 103),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1830,Z5964,Z1830,Z1830⟩,⟨(R u62 Z2953 62),(R (R (R (R Z7427 u16 16) u24 24) u80 80) u108 108),(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z264,Z4799,Z264,Z264⟩,⟨(R Z1170 u24 24),(R Z5347 u84 84),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2156,(R (R (R Z6342 u16 16) u80 80) u123 123),Z2156,Z2156⟩,⟨Z3454,(R Z7610 u123 123),Z3454,Z3454⟩⟩,⟨⟨(R u65 Z434 65),(R Z4940 u84 84),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u92 Z1391 92),Z5489,(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u62 (R u45 Z2332 45) 62),(R (R (R Z6786 u16 16) u80 80) u108 108),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,Z3730⟩,⟨⟨Z558,Z5061,Z558,Z558⟩,⟨(R u29 Z1568 29),Z5658,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2577 49),(R Z7110 u24 24),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z4028⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4619 u102 102),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z985 u84 84),Z5229,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R (R Z1869 u108 108) u116 116),(R Z6020 u122 122),(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R (R Z7455 u16 16) u80 80) u116 116),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z299 u102 102),Z4831,(R Z299 u102 102),(R Z299 u102 102)⟩,⟨Z1198,(R (R (R (R Z5382 u39 39) u84 84) u102 102) u103 103),Z1198,Z1198⟩,⟨Z2199,(R Z6464 u24 24),Z2199,Z2199⟩,⟨Z3503,(R (R Z7661 u24 24) u116 116),Z3503,Z3503⟩⟩,⟨⟨Z481,Z4961,Z481,Z481⟩,⟨(R u29 Z1469 29),Z5527,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2394 45),(R Z6821 u24 24),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3771⟩,⟨⟨(R u92 Z594 92),Z5095,(R u92 Z594 92),(R u92 Z594 92)⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),Z5693,(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R u49 Z2688 49),(R (R (R Z7200 u16 16) u80 80) u123 123),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z4152⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4390 u39 39) u103 103),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z722,(R (R Z5130 u39 39) u103 103),Z722,Z722⟩,⟨(R Z1759 u102 102),(R Z5760 u102 102),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R (R Z2783 u102 102) u120 120),(R Z7364 u116 116),(R (R Z2783 u102 102) u120 120),(R (R Z2783 u102 102) u120 120)⟩⟩,⟨⟨Z172,Z4739,Z172,Z172⟩,⟨Z1105,(R (R Z5269 u39 39) u103 103),Z1105,Z1105⟩,⟨(R u56 Z2044 56),(R Z6224 u122 122),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3321,(R (R Z7479 u16 16) u80 80),Z3321,Z3321⟩⟩,⟨⟨(R Z351 u103 103),(R Z4875 u102 102),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u93 Z1287 93),Z5432,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2263 u60 60),(R Z6602 u108 108),(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨Z3614,(R (R Z7776 u108 108) u116 116),Z3614,Z3614⟩⟩,⟨⟨Z508,(R (R Z4994 u39 39) u103 103),Z508,Z508⟩,⟨(R u93 Z1498 93),Z5571,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2505 49),(R (R Z6886 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3855⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4519 u102 102),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z5166 u39 39) u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1818,(R Z5806 u102 102),Z1818,Z1818⟩,⟨(R u56 Z2843 56),(R (R (R Z7411 u16 16) u24 24) u80 80),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4768 u84 84),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1137,(R Z5316 u84 84),Z1137,Z1137⟩,⟨(R u45 Z2096 45),(R (R Z6316 u16 16) u80 80),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z3375,(R (R Z7546 u108 108) u116 116),Z3375,Z3375⟩⟩,⟨⟨Z391,Z4920,Z391,Z391⟩,⟨(R u92 Z1347 92),Z5463,(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u109 Z2318 109),(R (R Z6733 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3649⟩,⟨⟨Z542,(R (R Z5029 u39 39) u103 103),Z542,Z542⟩,⟨(R u93 Z1532 93),(R Z5624 u102 102),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2525 49),(R (R Z7069 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3883⟩⟩,⟨⟨⟨Z88,Z4587,Z88,Z88⟩,⟨Z936,Z5210,Z936,Z936⟩,⟨Z1834,Z5980,Z1834,Z1834⟩,⟨(R Z2970 u60 60),(R (R (R (R Z7431 u16 16) u24 24) u80 80) u122 122),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z270,(R (R Z4805 u39 39) u103 103),Z270,Z270⟩,⟨Z1175,(R Z5358 u84 84),Z1175,Z1175⟩,⟨Z2171,Z6366,Z2171,Z2171⟩,⟨Z3460,(R (R Z7620 u116 116) u122 122),Z3460,Z3460⟩⟩,⟨⟨(R u65 Z447 65),(R Z4945 u84 84),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u92 Z1440 92),Z5502,(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨(R u45 Z2336 45),(R (R (R Z6790 u16 16) u80 80) u122 122),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3741⟩,⟨⟨Z562,Z5068,Z562,Z562⟩,⟨(R u93 Z1590 93),(R (R (R Z5672 u39 39) u102 102) u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2587 49),Z7180,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z4084⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4628 u39 39) u103 103),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z993,(R Z5238 u102 102),Z993,Z993⟩,⟨(R u109 Z1917 109),(R (R Z6042 u16 16) u80 80),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z3211,(R (R (R Z7459 u16 16) u80 80) u123 123),Z3211,Z3211⟩⟩,⟨⟨Z308,(R Z4840 u102 102),Z308,Z308⟩,⟨Z1230,(R (R Z5389 u84 84) u102 102),Z1230,Z1230⟩,⟨Z2230,(R Z6480 u24 24),Z2230,Z2230⟩,⟨Z3521,(R (R (R Z7667 u24 24) u108 108) u116 116),Z3521,Z3521⟩⟩,⟨⟨Z489,Z4968,Z489,Z489⟩,⟨(R u29 Z1475 29),Z5535,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2411 109),Z6840,(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3794⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5103,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5717 u39 39) u102 102) u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2714 113),(R (R Z7294 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩,(R (R Z4160 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4439 u39 39) u103 103),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z748 u16 16),(R Z5139 u102 102),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1763 u102 102),Z5768,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u56 Z2789 56),(R (R Z7386 u116 116) u123 123),(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨Z180,(R (R Z4743 u39 39) u103 103),Z180,Z180⟩,⟨(R Z1118 u24 24),(R Z5280 u102 102),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z2048,Z6256,Z2048,Z2048⟩,⟨Z3327,(R (R (R Z7484 u16 16) u80 80) u123 123),Z3327,Z3327⟩⟩,⟨⟨Z357,(R (R Z4882 u39 39) u103 103),Z357,Z357⟩,⟨Z1307,Z5438,Z1307,Z1307⟩,⟨(R u45 Z2297 45),(R (R Z6632 u108 108) u116 116),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3618,(R (R Z7785 u116 116) u123 123),Z3618,Z3618⟩⟩,⟨⟨Z512,(R (R Z5004 u39 39) u103 103),Z512,Z512⟩,⟨(R u29 Z1502 29),(R (R Z5590 u39 39) u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2509 113),(R (R (R Z6934 u16 16) u24 24) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4524 u39 39) u103 103),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z896,Z5177,Z896,Z896⟩,⟨Z1822,(R (R Z5822 u39 39) u103 103),Z1822,Z1822⟩,⟨(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R (R Z7416 u16 16) u80 80) u108 108),(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R u56 (R Z2862 u24 24) 56) u64 64)⟩⟩,⟨⟨(R u65 Z239 65),Z4773,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1143,(R Z5322 u84 84),Z1143,Z1143⟩,⟨(R u109 Z2121 109),(R (R (R Z6322 u16 16) u80 80) u108 108),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3395,(R Z7569 u24 24),Z3395,Z3395⟩⟩,⟨⟨(R Z400 u80 80),Z4926,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1380,(R Z5475 u102 102),Z1380,Z1380⟩,⟨(R u109 Z2322 109),(R (R Z6764 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3675⟩,⟨⟨Z546,Z5037,Z546,Z546⟩,⟨(R u29 Z1554 29),(R (R Z5631 u39 39) u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2530 49),(R (R Z7074 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3976⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z4592 u39 39) u102 102) u103 103),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z954,Z5216,Z954,Z954⟩,⟨Z1838,Z5998,Z1838,Z1838⟩,⟨Z3017,(R (R (R Z7446 u16 16) u80 80) u108 108),Z3017,Z3017⟩⟩,⟨⟨Z284,(R Z4817 u102 102),Z284,Z284⟩,⟨Z1181,(R Z5366 u84 84),Z1181,Z1181⟩,⟨(R (R Z2185 u108 108) u122 122),(R Z6396 u123 123),(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨Z3467,(R (R Z7646 u24 24) u116 116),Z3467,Z3467⟩⟩,⟨⟨Z460,Z4952,Z460,Z460⟩,⟨(R u124 (R u92 Z1446 92) 124),(R (R Z5513 u39 39) u103 103),(R u124 (R u92 Z1446 92) 124),(R u124 (R u92 Z1446 92) 124)⟩,⟨(R u109 Z2356 109),Z6801,(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3760⟩,⟨⟨Z567,(R Z5078 u84 84),Z567,Z567⟩,⟨(R u93 Z1594 93),(R Z5679 u102 102),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2591 49),(R (R Z7192 u16 16) u80 80),(R u49 Z2591 49),(R u49 Z2591 49)⟩,(R (R Z4091 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4646 u39 39) u103 103),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1042,Z5246,Z1042,Z1042⟩,⟨Z1934,(R Z6076 u108 108),Z1934,Z1934⟩,⟨(R Z3237 u61 61),(R (R Z7464 u16 16) u80 80),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R Z323 u39 39),Z4848,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨(R (R Z1249 u84 84) u120 120),(R (R (R Z5396 u39 39) u84 84) u103 103),(R (R Z1249 u84 84) u120 120),(R (R Z1249 u84 84) u120 120)⟩,⟨(R (R Z2239 u108 108) u123 123),Z6540,(R (R Z2239 u108 108) u123 123),(R (R Z2239 u108 108) u123 123)⟩,⟨Z3536,(R (R Z7674 u24 24) u116 116),Z3536,Z3536⟩⟩,⟨⟨Z496,Z4973,Z496,Z496⟩,⟨(R u93 Z1485 93),(R (R Z5543 u39 39) u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2424 109),Z6848,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3801⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5110,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5724 u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2731,(R (R Z7299 u16 16) u80 80),Z2731,Z2731⟩,(R Z4219 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4251,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z695 u16 16),(R (R Z5119 u39 39) u103 103),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1734,Z5732,Z1734,Z1734⟩,⟨(R u62 (R u56 Z2748 56) 62),(R (R (R Z7304 u16 16) u80 80) u122 122),(R u62 (R u56 Z2748 56) 62),(R u62 (R u56 Z2748 56) 62)⟩⟩,⟨⟨Z152,Z4691,Z152,Z152⟩,⟨(R u93 Z1070 93),Z5257,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1945,Z6180,Z1945,Z1945⟩,⟨(R u128 Z3300 128),(R (R (R Z7470 u16 16) u80 80) u108 108),(R u128 Z3300 128),(R u128 Z3300 128)⟩⟩,⟨⟨Z334,Z4858,Z334,Z334⟩,⟨Z1254,(R Z5407 u84 84),Z1254,Z1254⟩,⟨Z2247,Z6556,Z2247,Z2247⟩,⟨Z3572,(R Z7742 u116 116),Z3572,Z3572⟩⟩,⟨⟨Z501,(R (R Z4983 u39 39) u103 103),Z501,Z501⟩,⟨(R u93 Z1490 93),(R Z5558 u102 102),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6857 u116 116),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4472,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z774 u80 80),(R (R Z5149 u39 39) u103 103),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1800,(R (R (R Z5790 u39 39) u102 102) u103 103),Z1800,Z1800⟩,⟨Z2831,(R (R Z7402 u16 16) u80 80),Z2831,Z2831⟩⟩,⟨⟨(R Z190 u84 84),Z4755,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1125,(R (R Z5291 u39 39) u103 103),Z1125,Z1125⟩,⟨(R (R Z2078 u102 102) u103 103),(R (R Z6300 u16 16) u80 80),(R (R Z2078 u102 102) u103 103),(R (R Z2078 u102 102) u103 103)⟩,⟨Z3337,(R Z7498 u122 122),Z3337,Z3337⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4907,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R Z1328 u28 28),Z5448,(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u45 Z2306 45),(R (R Z6664 u116 116) u122 122),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3635,(R (R Z7805 u116 116) u122 122),Z3635,Z3635⟩⟩,⟨⟨Z522,(R (R Z5013 u39 39) u103 103),Z522,Z522⟩,⟨(R u62 (R u29 Z1507 29) 62),Z5602,(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u113 Z2514 113),(R (R (R Z6944 u16 16) u80 80) u123 123),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4556 u102 102),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z926,(R Z5197 u84 84),Z926,Z926⟩,⟨Z1827,Z5842,Z1827,Z1827⟩,⟨(R u49 Z2913 49),(R (R (R Z7424 u16 16) u24 24) u80 80),(R u49 Z2913 49),(R u49 Z2913 49)⟩⟩,⟨⟨Z261,Z4783,Z261,Z261⟩,⟨Z1148,(R (R (R Z5344 u39 39) u84 84) u103 103),Z1148,Z1148⟩,⟨Z2150,(R (R Z6336 u16 16) u80 80),Z2150,Z2150⟩,⟨Z3434,(R Z7574 u24 24),Z3434,Z3434⟩⟩,⟨⟨Z406,Z4936,Z406,Z406⟩,⟨(R Z1385 u28 28),(R (R Z5483 u39 39) u103 103),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2329,(R (R Z6783 u16 16) u80 80),Z2329,Z2329⟩,Z3725⟩,⟨⟨Z555,Z5058,Z555,Z555⟩,⟨(R u29 Z1565 29),(R Z5654 u102 102),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2558 113),(R (R (R Z7080 u16 16) u80 80) u123 123),(R u113 Z2558 113),(R u113 Z2558 113)⟩,(R (R Z4019 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4600 u102 102),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z979,(R Z5226 u102 102),Z979,Z979⟩,⟨(R (R Z1865 u108 108) u116 116),(R Z6008 u116 116),(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R (R Z7451 u16 16) u80 80) u123 123),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z296 u102 102),Z4827,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1195,(R Z5375 u84 84),Z1195,Z1195⟩,⟨Z2193,(R Z6440 u122 122),Z2193,Z2193⟩,⟨Z3496,(R (R Z7654 u24 24) u116 116),Z3496,Z3496⟩⟩,⟨⟨Z475,(R (R Z4958 u39 39) u103 103),Z475,Z475⟩,⟨(R u124 (R u92 Z1458 92) 124),(R (R Z5524 u39 39) u103 103),(R u124 (R u92 Z1458 92) 124),(R u124 (R u92 Z1458 92) 124)⟩,⟨(R u45 Z2383 45),(R Z6815 u122 122),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3765⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z5090,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R (R (R Z1628 u24 24) u28 28) u64 64),Z5687,(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R (R Z1628 u24 24) u28 28) u64 64)⟩,⟨(R Z2652 u60 60),(R (R Z7197 u16 16) u80 80),(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z4119⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4336 u102 102),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z719 u80 80),Z5126,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1753,(R (R (R Z5753 u39 39) u102 102) u103 103),Z1753,Z1753⟩,⟨(R u62 Z2754 62),(R Z7335 u24 24),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z165,(R Z4735 u84 84),Z165,Z165⟩,⟨(R u93 Z1083 93),Z5263,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1950,Z6204,Z1950,Z1950⟩,⟨Z3318,(R (R (R Z7475 u16 16) u80 80) u116 116),Z3318,Z3318⟩⟩,⟨⟨(R Z348 u103 103),(R (R (R Z4868 u39 39) u102 102) u103 103),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1278,Z5426,Z1278,Z1278⟩,⟨Z2255,(R Z6580 u116 116),Z2255,Z2255⟩,⟨Z3594,(R Z7754 u116 116),Z3594,Z3594⟩⟩,⟨⟨Z505,Z4991,Z505,Z505⟩,⟨(R u93 Z1495 93),(R (R Z5565 u39 39) u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u128 Z2469 128),(R Z6869 u116 116),(R u128 Z2469 128),(R u128 Z2469 128)⟩,Z3850⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4492,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z5160 u102 102),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1814 u103 103),(R Z5797 u102 102),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R (R Z2837 u103 103) u120 120),(R (R Z7407 u16 16) u80 80),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4760 u39 39) u103 103),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1134,Z5302,Z1134,Z1134⟩,⟨(R (R Z2082 u102 102) u120 120),(R (R Z6310 u16 16) u80 80),(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,⟨Z3357,(R Z7525 u116 116),Z3357,Z3357⟩⟩,⟨⟨Z385,(R Z4912 u102 102),Z385,Z385⟩,⟨Z1341,(R (R Z5456 u39 39) u103 103),Z1341,Z1341⟩,⟨(R u109 Z2315 109),(R Z6696 u123 123),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3644,(R (R (R Z7830 u108 108) u122 122) u123 123),Z3644,Z3644⟩⟩,⟨⟨Z532,(R Z5023 u102 102),Z532,Z532⟩,⟨(R u93 Z1528 93),(R (R (R Z5617 u39 39) u102 102) u103 103),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2521 113),(R (R Z7038 u16 16) u80 80),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4561,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z932 u84 84),(R Z5202 u84 84),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1831,(R (R Z5970 u16 16) u80 80),Z1831,Z1831⟩,⟨(R u62 Z2963 62),(R (R (R (R Z7428 u16 16) u24 24) u80 80) u116 116),(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨Z265,Z4800,Z265,Z265⟩,⟨(R Z1171 u24 24),(R Z5352 u84 84),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z2158,(R (R (R Z6344 u16 16) u80 80) u123 123),Z2158,Z2158⟩,⟨Z3455,(R (R Z7612 u108 108) u116 116),Z3455,Z3455⟩⟩,⟨⟨(R u65 Z440 65),(R Z4942 u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u92 Z1392 92),Z5493,(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R u45 Z2333 45),(R (R (R Z6787 u16 16) u80 80) u116 116),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3733⟩,⟨⟨Z559,Z5062,Z559,Z559⟩,⟨(R u29 Z1569 29),Z5662,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2578 49),(R (R Z7111 u24 24) u108 108),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z4055⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4620 u102 102),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z986 u84 84),Z5230,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R (R Z1870 u108 108) u116 116),(R Z6024 u123 123),(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R Z7456 u16 16) u80 80),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨Z300,Z4833,Z300,Z300⟩,⟨Z1199,(R (R Z5383 u84 84) u102 102),Z1199,Z1199⟩,⟨Z2205,(R (R Z6468 u24 24) u108 108),Z2205,Z2205⟩,⟨Z3505,(R Z7662 u24 24),Z3505,Z3505⟩⟩,⟨⟨Z483,Z4965,Z483,Z483⟩,⟨(R u29 Z1470 29),Z5531,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2395 45),(R (R Z6822 u24 24) u108 108),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3773⟩,⟨⟨(R u92 Z599 92),Z5096,(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),Z5697,(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64)⟩,⟨(R Z2705 u61 61),(R Z7265 u108 108),(R Z2705 u61 61),(R Z2705 u61 61)⟩,(R Z4156 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4392 u39 39) u103 103),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z724,Z5131,Z724,Z724⟩,⟨(R Z1760 u102 102),(R (R Z5762 u39 39) u103 103),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R (R (R Z2784 u102 102) u120 120) u126 126),(R Z7367 u122 122),(R (R (R Z2784 u102 102) u120 120) u126 126),(R (R (R Z2784 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z174,Z4740,Z174,Z174⟩,⟨Z1114,(R (R (R Z5277 u39 39) u102 102) u103 103),Z1114,Z1114⟩,⟨Z2045,(R (R Z6234 u16 16) u80 80),Z2045,Z2045⟩,⟨Z3323,(R (R (R Z7480 u16 16) u80 80) u122 122),Z3323,Z3323⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4876 u39 39) u103 103),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u93 Z1292 93),(R Z5434 u102 102),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2266 u60 60),(R Z6604 u108 108),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3615,(R Z7777 u108 108),Z3615,Z3615⟩⟩,⟨⟨Z509,Z4997,Z509,Z509⟩,⟨(R u93 Z1499 93),Z5576,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2506 113),(R Z6889 u24 24),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3856⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4520 u102 102),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z5167 u39 39) u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1819,(R Z5810 u102 102),Z1819,Z1819⟩,⟨(R u56 Z2846 56),(R (R Z7413 u16 16) u80 80),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u65 Z227 65),Z4769,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1139,(R (R Z5318 u84 84) u102 102),Z1139,Z1139⟩,⟨(R u109 Z2110 109),(R (R Z6318 u16 16) u80 80),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z3382,(R Z7552 u116 116),Z3382,Z3382⟩⟩,⟨⟨Z392,Z4922,Z392,Z392⟩,⟨(R Z1358 u122 122),(R (R Z5465 u39 39) u103 103),(R Z1358 u122 122),(R Z1358 u122 122)⟩,⟨(R u109 Z2319 109),(R Z6736 u24 24),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3665⟩,⟨⟨Z543,(R (R Z5030 u39 39) u103 103),Z543,Z543⟩,⟨(R u93 Z1534 93),(R (R Z5625 u39 39) u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2526 49),(R (R (R Z7070 u16 16) u24 24) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3884⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z4589 u39 39) u102 102) u103 103),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z941,(R Z5213 u102 102),Z941,Z941⟩,⟨Z1835,(R Z5984 u24 24),Z1835,Z1835⟩,⟨Z3011,(R (R (R (R Z7432 u16 16) u24 24) u80 80) u123 123),Z3011,Z3011⟩⟩,⟨⟨Z275,Z4806,Z275,Z275⟩,⟨Z1177,(R Z5363 u84 84),Z1177,Z1177⟩,⟨Z2180,Z6368,Z2180,Z2180⟩,⟨Z3462,Z7623,Z3462,Z3462⟩⟩,⟨⟨(R u65 Z452 65),(R Z4946 u84 84),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u92 Z1442 92),Z5509,(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R (R (R Z6791 u16 16) u80 80) u123 123),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,Z3756⟩,⟨⟨Z563,Z5072,Z563,Z563⟩,⟨(R u93 Z1591 93),(R Z5673 u102 102),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2588 49),(R (R Z7188 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩,(R Z4087 u102 102)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4630 u39 39) u103 103),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z999,(R (R Z5239 u39 39) u103 103),Z999,Z999⟩,⟨(R (R Z1920 u102 102) u103 103),(R (R Z6044 u16 16) u80 80),(R (R Z1920 u102 102) u103 103),(R (R Z1920 u102 102) u103 103)⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R (R Z7461 u16 16) u80 80) u108 108),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z314,(R (R Z4841 u39 39) u103 103),Z314,Z314⟩,⟨Z1235,(R (R (R Z5390 u39 39) u84 84) u103 103),Z1235,Z1235⟩,⟨(R (R Z2236 u108 108) u123 123),(R (R Z6484 u24 24) u122 122),(R (R Z2236 u108 108) u123 123),(R (R Z2236 u108 108) u123 123)⟩,⟨Z3524,(R (R Z7668 u24 24) u108 108),Z3524,Z3524⟩⟩,⟨⟨Z491,(R Z4970 u102 102),Z491,Z491⟩,⟨(R u29 Z1477 29),Z5536,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2412 109),(R Z6841 u108 108),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3797⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5104,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5718 u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2719 113),(R (R (R Z7295 u16 16) u24 24) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z4188⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4448,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z767,(R (R Z5140 u39 39) u103 103),Z767,Z767⟩,⟨Z1765,Z5769,Z1765,Z1765⟩,⟨(R u56 Z2791 56),(R (R Z7395 u122 122) u123 123),(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨Z182,Z4744,Z182,Z182⟩,⟨(R Z1119 u24 24),(R Z5284 u102 102),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u56 Z2049 56),(R Z6284 u122 122),(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨Z3328,(R (R (R (R Z7486 u16 16) u80 80) u122 122) u123 123),Z3328,Z3328⟩⟩,⟨⟨Z360,Z4888,Z360,Z360⟩,⟨Z1315,Z5442,Z1315,Z1315⟩,⟨(R u45 Z2299 45),(R Z6636 u108 108),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3619,(R (R Z7794 u122 122) u123 123),Z3619,Z3619⟩⟩,⟨⟨Z513,Z5005,Z513,Z513⟩,⟨(R u29 Z1503 29),Z5593,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2510 113),(R (R Z6936 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4527,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z905,Z5178,Z905,Z905⟩,⟨Z1823,(R (R Z5823 u39 39) u103 103),Z1823,Z1823⟩,⟨(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R (R Z7417 u16 16) u80 80) u116 116),(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩⟩,⟨⟨Z244,Z4774,Z244,Z244⟩,⟨Z1144,(R Z5330 u84 84),Z1144,Z1144⟩,⟨(R u109 Z2122 109),(R (R (R Z6324 u16 16) u80 80) u108 108),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3397,(R Z7570 u24 24),Z3397,Z3397⟩⟩,⟨⟨(R Z401 u80 80),(R Z4928 u102 102),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R Z1381 u28 28),(R Z5476 u102 102),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u109 Z2323 109),Z6771,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3677⟩,⟨⟨Z547,Z5041,Z547,Z547⟩,⟨(R u29 Z1555 29),Z5632,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2531 49),(R (R (R Z7075 u16 16) u80 80) u108 108),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z4000⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4595 u102 102),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z955,Z5217,Z955,Z955⟩,⟨Z1845,Z6000,Z1845,Z1845⟩,⟨Z3018,(R (R (R Z7447 u16 16) u80 80) u116 116),Z3018,Z3018⟩⟩,⟨⟨Z285,(R (R Z4818 u39 39) u103 103),Z285,Z285⟩,⟨Z1184,(R Z5367 u84 84),Z1184,Z1184⟩,⟨(R (R Z2186 u108 108) u122 122),(R Z6404 u24 24),(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨Z3488,(R Z7647 u24 24),Z3488,Z3488⟩⟩,⟨⟨Z465,Z4953,Z465,Z465⟩,⟨(R u124 (R u92 Z1449 92) 124),Z5515,(R u124 (R u92 Z1449 92) 124),(R u124 (R u92 Z1449 92) 124)⟩,⟨(R u109 Z2359 109),(R Z6803 u122 122),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3761⟩,⟨⟨Z569,(R (R (R Z5080 u39 39) u84 84) u103 103),Z569,Z569⟩,⟨(R u93 Z1595 93),(R (R Z5680 u39 39) u103 103),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2613 113),(R (R Z7193 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩,(R (R Z4092 u39 39) u103 103)⟩⟩,⟨⟨⟨Z141,(R (R Z4647 u39 39) u103 103),Z141,Z141⟩,⟨(R u29 Z1044 29),Z5247,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1936,(R Z6080 u116 116),Z1936,Z1936⟩,⟨(R u128 Z3246 128),(R (R (R Z7465 u16 16) u80 80) u122 122),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨Z328,(R Z4850 u102 102),Z328,Z328⟩,⟨(R (R Z1250 u84 84) u120 120),(R Z5397 u84 84),(R (R Z1250 u84 84) u120 120),(R (R Z1250 u84 84) u120 120)⟩,⟨(R (R Z2240 u108 108) u123 123),(R Z6542 u108 108),(R (R Z2240 u108 108) u123 123),(R (R Z2240 u108 108) u123 123)⟩,⟨Z3540,(R Z7678 u24 24),Z3540,Z3540⟩⟩,⟨⟨Z497,Z4978,Z497,Z497⟩,⟨(R u93 Z1486 93),(R (R (R Z5551 u39 39) u102 102) u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2435,(R Z6849 u108 108),Z2435,Z2435⟩,Z3823⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5114,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5725 u39 39) u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2734,(R (R (R Z7300 u16 16) u80 80) u108 108),Z2734,Z2734⟩,(R (R Z4222 u39 39) u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z4275 u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z696,Z5120,Z696,Z696⟩,⟨Z1735,Z5733,Z1735,Z1735⟩,⟨(R u62 (R u56 Z2749 56) 62),(R (R (R Z7305 u16 16) u80 80) u123 123),(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩⟩,⟨⟨Z158,Z4705,Z158,Z158⟩,⟨(R u93 Z1076 93),(R Z5259 u102 102),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1947,(R Z6188 u24 24),Z1947,Z1947⟩,⟨(R u128 (R u124 Z3309 124) 128),(R (R (R (R Z7471 u16 16) u80 80) u108 108) u122 122),(R u128 (R u124 Z3309 124) 128),(R u128 (R u124 Z3309 124) 128)⟩⟩,⟨⟨Z340,(R Z4859 u102 102),Z340,Z340⟩,⟨(R u29 Z1255 29),(R Z5411 u84 84),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2249,(R Z6560 u122 122),Z2249,Z2249⟩,⟨Z3575,(R (R Z7748 u108 108) u116 116),Z3575,Z3575⟩⟩,⟨⟨Z502,Z4985,Z502,Z502⟩,⟨(R u93 Z1491 93),(R (R Z5559 u39 39) u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6863 u108 108) u116 116),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3842⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4479 u102 102),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z776,(R (R (R Z5157 u39 39) u102 102) u103 103),Z776,Z776⟩,⟨Z1801,(R (R (R Z5791 u39 39) u102 102) u103 103),Z1801,Z1801⟩,⟨(R (R Z2834 u103 103) u120 120),(R (R Z7403 u16 16) u80 80),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R Z191 u84 84),Z4756,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1128,Z5293,Z1128,Z1128⟩,⟨(R (R (R Z2079 u102 102) u103 103) u120 120),(R (R (R Z6301 u16 16) u24 24) u80 80),(R (R (R Z2079 u102 102) u103 103) u120 120),(R (R (R Z2079 u102 102) u103 103) u120 120)⟩,⟨Z3339,(R (R Z7506 u24 24) u116 116),Z3339,Z3339⟩⟩,⟨⟨Z380,Z4908,Z380,Z380⟩,⟨(R Z1330 u28 28),Z5449,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R (R u45 Z2312 45) u61 61),(R (R Z6668 u116 116) u123 123),(R (R u45 Z2312 45) u61 61),(R (R u45 Z2312 45) u61 61)⟩,⟨Z3637,(R (R Z7806 u116 116) u123 123),Z3637,Z3637⟩⟩,⟨⟨Z525,Z5014,Z525,Z525⟩,⟨(R u29 Z1508 29),Z5603,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2515 113),(R Z6974 u24 24),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4558 u39 39) u103 103),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z927,(R Z5198 u84 84),Z927,Z927⟩,⟨Z1828,Z5846,Z1828,Z1828⟩,⟨(R u113 Z2939 113),(R (R (R Z7425 u16 16) u24 24) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z262,(R Z4786 u84 84),Z262,Z262⟩,⟨Z1167,(R Z5345 u84 84),Z1167,Z1167⟩,⟨Z2151,(R (R (R Z6340 u16 16) u80 80) u122 122),Z2151,Z2151⟩,⟨Z3451,(R Z7598 u108 108),Z3451,Z3451⟩⟩,⟨⟨(R u1 Z408 1),(R Z4937 u84 84),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u92 Z1388 92),(R (R Z5487 u39 39) u103 103),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u45 Z2330 45),(R (R Z6784 u16 16) u80 80),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3726⟩,⟨⟨Z556,Z5059,Z556,Z556⟩,⟨(R u29 Z1566 29),(R (R Z5655 u39 39) u103 103),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2575,(R Z7108 u24 24),Z2575,Z2575⟩,(R (R Z4020 u39 39) u103 103)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4602 u102 102),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z983 u84 84),(R (R Z5227 u39 39) u103 103),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R Z1866 u108 108),Z6012,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z7453 u16 16) u80 80),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z297 u102 102),(R Z4829 u102 102),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1196,(R Z5376 u84 84),Z1196,Z1196⟩,⟨Z2197,(R Z6456 u24 24),Z2197,Z2197⟩,⟨Z3498,(R Z7656 u24 24),Z3498,Z3498⟩⟩,⟨⟨Z476,Z4959,Z476,Z476⟩,⟨(R u92 (R Z1460 u84 84) 92),Z5525,(R u92 (R Z1460 u84 84) 92),(R u92 (R Z1460 u84 84) 92)⟩,⟨(R u45 Z2385 45),(R Z6819 u24 24),(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3767⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R Z5093 u102 102),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z5688,(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨Z2681,(R (R Z7198 u16 16) u80 80),Z2681,Z2681⟩,Z4132⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4338 u39 39) u103 103),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z720 u80 80),Z5127,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨Z1754,(R Z5754 u102 102),Z1754,Z1754⟩,⟨(R (R (R Z2781 u102 102) u120 120) u126 126),(R Z7338 u24 24),(R (R (R Z2781 u102 102) u120 120) u126 126),(R (R (R Z2781 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z166,Z4736,Z166,Z166⟩,⟨Z1091,Z5267,Z1091,Z1091⟩,⟨Z2030,(R Z6208 u108 108),Z2030,Z2030⟩,⟨Z3319,(R (R (R (R Z7476 u16 16) u80 80) u116 116) u122 122),Z3319,Z3319⟩⟩,⟨⟨(R Z349 u103 103),(R Z4869 u102 102),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u93 Z1281 93),Z5430,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2257,Z6588,Z2257,Z2257⟩,⟨Z3595,(R Z7769 u108 108),Z3595,Z3595⟩⟩,⟨⟨Z506,Z4992,Z506,Z506⟩,⟨(R u93 Z1496 93),Z5566,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u128 Z2475 128),(R Z6870 u116 116),(R u128 Z2475 128),(R u128 Z2475 128)⟩,Z3852⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4517 u102 102),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z5164 u102 102),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1815,(R Z5801 u102 102),Z1815,Z1815⟩,⟨(R (R Z2838 u103 103) u120 120),(R (R (R Z7408 u16 16) u80 80) u122 122),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R u1 Z200 1),Z4761,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1135,Z5306,Z1135,Z1135⟩,⟨Z2083,(R (R Z6312 u16 16) u80 80),Z2083,Z2083⟩,⟨Z3359,(R Z7532 u108 108),Z3359,Z3359⟩⟩,⟨⟨Z386,(R (R Z4913 u39 39) u103 103),Z386,Z386⟩,⟨(R u92 Z1344 92),Z5458,(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨(R u109 Z2316 109),(R (R Z6716 u16 16) u80 80),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3645,(R Z7833 u116 116),Z3645,Z3645⟩⟩,⟨⟨Z536,(R Z5024 u102 102),Z536,Z536⟩,⟨(R u93 Z1529 93),(R Z5619 u102 102),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2522,(R (R Z7053 u16 16) u80 80),Z2522,Z2522⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4564,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z933 u84 84),(R Z5203 u84 84),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1832,(R (R Z5972 u16 16) u80 80),Z1832,Z1832⟩,⟨(R u62 Z2964 62),(R (R (R Z7429 u16 16) u24 24) u80 80),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z266,Z4802,Z266,Z266⟩,⟨(R Z1172 u24 24),(R (R Z5354 u84 84) u102 102),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2159,Z6352,Z2159,Z2159⟩,⟨Z3456,(R (R Z7616 u108 108) u123 123),Z3456,Z3456⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4943 u84 84) u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u92 Z1394 92),Z5494,(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u45 Z2334 45),(R (R Z6788 u16 16) u80 80),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3735⟩,⟨⟨Z560,(R Z5064 u102 102),Z560,Z560⟩,⟨(R u93 Z1581 93),(R (R Z5664 u39 39) u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2579 49),(R (R Z7112 u24 24) u116 116),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z4063⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4623 u39 39) u103 103),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z988,Z5234,Z988,Z988⟩,⟨(R u45 Z1879 45),Z6036,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R Z7457 u16 16) u80 80),(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨Z302,Z4837,Z302,Z302⟩,⟨Z1200,(R (R Z5384 u84 84) u102 102),Z1200,Z1200⟩,⟨Z2209,(R (R Z6472 u24 24) u116 116),Z2209,Z2209⟩,⟨Z3512,(R Z7663 u24 24),Z3512,Z3512⟩⟩,⟨⟨Z486,Z4966,Z486,Z486⟩,⟨(R u29 Z1473 29),(R Z5533 u102 102),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2398 45),(R (R Z6823 u24 24) u116 116),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3774⟩,⟨⟨(R u92 Z605 92),Z5101,(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R u128 (R u92 Z1650 92) 128),Z5701,(R u128 (R u92 Z1650 92) 128),(R u128 (R u92 Z1650 92) 128)⟩,⟨(R u113 Z2708 113),(R Z7266 u116 116),(R u113 Z2708 113),(R u113 Z2708 113)⟩,(R (R Z4158 u39 39) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4428,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z745 u16 16),Z5133,(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R Z1761 u102 102),(R (R Z5763 u39 39) u103 103),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R (R (R Z2786 u102 102) u120 120) u126 126),(R Z7370 u108 108),(R (R (R Z2786 u102 102) u120 120) u126 126),(R (R (R Z2786 u102 102) u120 120) u126 126)⟩⟩,⟨⟨Z176,Z4741,Z176,Z176⟩,⟨(R Z1116 u24 24),(R Z5278 u102 102),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R u56 Z2046 56),(R (R Z6236 u16 16) u80 80),(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨Z3324,(R (R (R Z7481 u16 16) u80 80) u123 123),Z3324,Z3324⟩⟩,⟨⟨Z353,(R (R Z4877 u39 39) u103 103),Z353,Z353⟩,⟨(R u93 Z1293 93),(R (R Z5435 u39 39) u103 103),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2267 u60 60),(R Z6606 u116 116),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3616,(R (R Z7779 u108 108) u122 122),Z3616,Z3616⟩⟩,⟨⟨Z510,Z5001,Z510,Z510⟩,⟨Z1500,Z5580,Z1500,Z1500⟩,⟨(R u113 Z2507 113),Z6907,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3857⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4522 u39 39) u103 103),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z5171 u39 39) u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1820,(R (R Z5817 u39 39) u103 103),Z1820,Z1820⟩,⟨(R u56 Z2852 56),(R (R Z7414 u16 16) u80 80),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u65 Z232 65),Z4770,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1140,(R Z5320 u84 84),Z1140,Z1140⟩,⟨(R u109 Z2115 109),(R (R Z6320 u16 16) u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z3385,(R (R Z7554 u116 116) u122 122),Z3385,Z3385⟩⟩,⟨⟨Z395,Z4923,Z395,Z395⟩,⟨Z1360,(R (R (R Z5473 u39 39) u102 102) u103 103),Z1360,Z1360⟩,⟨(R u109 Z2320 109),(R (R Z6749 u16 16) u80 80),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3668⟩,⟨⟨Z544,(R (R Z5031 u39 39) u103 103),Z544,Z544⟩,⟨(R Z1552 u126 126),(R (R Z5626 u39 39) u103 103),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u49 Z2527 49),(R (R Z7072 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R Z4590 u39 39) u102 102) u103 103),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z944,(R (R Z5214 u39 39) u103 103),Z944,Z944⟩,⟨Z1836,Z5992,Z1836,Z1836⟩,⟨Z3015,(R (R Z7444 u16 16) u80 80),Z3015,Z3015⟩⟩,⟨⟨Z276,Z4812,Z276,Z276⟩,⟨Z1179,(R (R Z5364 u84 84) u102 102),Z1179,Z1179⟩,⟨(R (R Z2183 u108 108) u122 122),(R Z6376 u108 108),(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨Z3463,(R Z7643 u24 24),Z3463,Z3463⟩⟩,⟨⟨Z455,(R Z4947 u84 84),Z455,Z455⟩,⟨(R u124 (R u92 Z1443 92) 124),Z5510,(R u124 (R u92 Z1443 92) 124),(R u124 (R u92 Z1443 92) 124)⟩,⟨(R u45 Z2338 45),(R Z6794 u24 24),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3758⟩,⟨⟨Z564,(R Z5075 u84 84),Z564,Z564⟩,⟨(R u93 Z1592 93),(R Z5674 u102 102),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2589 49),(R (R Z7189 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩,(R Z4088 u102 102)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4631 u39 39) u103 103),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1005,Z5241,Z1005,Z1005⟩,⟨Z1925,(R Z6056 u24 24),Z1925,Z1925⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R (R Z7462 u16 16) u80 80) u116 116),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z317,Z4842,Z317,Z317⟩,⟨Z1241,(R (R (R Z5391 u39 39) u84 84) u103 103),Z1241,Z1241⟩,⟨(R Z2237 u108 108),(R (R Z6488 u24 24) u123 123),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3528,(R (R Z7669 u24 24) u108 108),Z3528,Z3528⟩⟩,⟨⟨Z492,(R (R Z4971 u39 39) u103 103),Z492,Z492⟩,⟨(R (R u29 Z1483 29) u61 61),Z5541,(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u109 Z2420 109),(R Z6842 u116 116),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3799⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z5106 u102 102),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5719 u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2720 113),(R (R Z7297 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z4195⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4449,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z771 u80 80),Z5142,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R Z1788 u39 39),Z5774,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u56 Z2794 56),(R (R Z7398 u16 16) u80 80),(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨Z185,Z4746,Z185,Z185⟩,⟨(R Z1121 u24 24),(R (R Z5285 u39 39) u103 103),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u56 Z2050 56),(R Z6288 u123 123),(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨Z3331,(R Z7489 u24 24),Z3331,Z3331⟩⟩,⟨⟨Z366,Z4897,Z366,Z366⟩,⟨Z1316,(R Z5445 u102 102),Z1316,Z1316⟩,⟨(R u45 Z2302 45),(R Z6640 u108 108),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3620,(R (R Z7797 u108 108) u116 116),Z3620,Z3620⟩⟩,⟨⟨Z515,Z5006,Z515,Z515⟩,⟨(R u62 (R u29 Z1504 29) 62),Z5597,(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u113 Z2511 113),(R (R Z6938 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4529,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z906,Z5182,Z906,Z906⟩,⟨Z1824,(R (R Z5827 u39 39) u103 103),Z1824,Z1824⟩,⟨(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R Z7418 u16 16) u80 80),(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩⟩,⟨⟨Z247,(R Z4775 u102 102),Z247,Z247⟩,⟨Z1145,(R (R (R Z5332 u39 39) u84 84) u103 103),Z1145,Z1145⟩,⟨Z2133,(R (R (R Z6328 u16 16) u80 80) u116 116),Z2133,Z2133⟩,⟨Z3401,(R (R Z7571 u24 24) u108 108),Z3401,Z3401⟩⟩,⟨⟨(R Z403 u80 80),(R (R Z4929 u39 39) u103 103),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R Z1382 u28 28),(R Z5480 u102 102),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u109 Z2324 109),(R (R Z6779 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3710⟩,⟨⟨Z550,Z5046,Z550,Z550⟩,⟨(R u29 Z1556 29),Z5638,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2532 49),(R (R (R Z7076 u16 16) u80 80) u116 116),(R u49 Z2532 49),(R u49 Z2532 49)⟩,(R Z4013 u102 102)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4596 u102 102),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z959,Z5221,Z959,Z959⟩,⟨Z1848,(R Z6002 u108 108),Z1848,Z1848⟩,⟨Z3019,(R (R Z7448 u16 16) u80 80),Z3019,Z3019⟩⟩,⟨⟨Z287,Z4821,Z287,Z287⟩,⟨Z1186,(R Z5368 u84 84),Z1186,Z1186⟩,⟨(R Z2187 u122 122),Z6412,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3489,(R Z7648 u24 24),Z3489,Z3489⟩⟩,⟨⟨Z470,Z4954,Z470,Z470⟩,⟨(R u92 Z1451 92),Z5520,(R u92 Z1451 92),(R u92 Z1451 92)⟩,⟨(R u109 Z2362 109),(R Z6806 u24 24),(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3762⟩,⟨⟨Z574,(R Z5081 u84 84),Z574,Z574⟩,⟨Z1604,(R (R Z5681 u39 39) u103 103),Z1604,Z1604⟩,⟨(R u113 Z2614 113),(R (R Z7194 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z4096⟩⟩,⟨⟨⟨Z146,Z4652,Z146,Z146⟩,⟨(R u29 Z1051 29),(R Z5249 u102 102),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1937,Z6084,Z1937,Z1937⟩,⟨(R Z3263 u123 123),(R (R (R Z7466 u16 16) u80 80) u123 123),(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨Z329,(R (R Z4851 u39 39) u103 103),Z329,Z329⟩,⟨(R Z1251 u120 120),(R Z5398 u84 84),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R Z2241 u123 123),(R Z6544 u108 108),(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z3559,(R (R Z7679 u24 24) u122 122),Z3559,Z3559⟩⟩,⟨⟨Z498,Z4979,Z498,Z498⟩,⟨(R u93 Z1487 93),(R Z5552 u102 102),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2440,(R Z6850 u116 116),Z2440,Z2440⟩,Z3826⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5115,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5726 u39 39) u103 103),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u62 (R u56 Z2736 56) 62),(R (R (R Z7301 u16 16) u80 80) u116 116),(R u62 (R u56 Z2736 56) 62),(R u62 (R u56 Z2736 56) 62)⟩,(R (R Z4223 u39 39) u103 103)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29032 ok29032)
