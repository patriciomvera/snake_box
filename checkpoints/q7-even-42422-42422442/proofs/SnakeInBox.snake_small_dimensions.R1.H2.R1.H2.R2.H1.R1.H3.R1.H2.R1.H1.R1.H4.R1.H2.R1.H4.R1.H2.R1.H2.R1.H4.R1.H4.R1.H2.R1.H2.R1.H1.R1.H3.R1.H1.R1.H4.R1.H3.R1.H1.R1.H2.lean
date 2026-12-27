import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s27856 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 89619861700624) (lf 936845486496284720) (lf 57349)) (node (lf 1286299) (lf 7527091320773662916632) (lf 1286299) (lf 1286299)) (node (lf 8523341879) (lf 1144031961552699436) (lf 8523341879) (lf 8523341879)) (node (lf 6912794663) (lf 1130512369932877872) (lf 6912794663) (lf 6912794663))) (node (node (lf 79790579942186610048679940) (lf 95668450738220) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 26940786663433) (lf 98966515908636) (lf 26940786663433) (lf 26940786663433)) (node (lf 57729259970569) (lf 7896107283534492270646) (lf 57729259970569) (lf 57729259970569)) (node (lf 69826975260759) (lf 96766150443016) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 6420178585566483398790) (lf 5829855753602429288464) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 26941189365777) (lf 7084369466302363254814) (lf 26941189365777) (lf 26941189365777)) (node (lf 123159329734800) (lf 85221278416904) (lf 123159329734800) (lf 123159329734800)) (node (lf 3522845) (lf 130851414065166) (lf 3522845) (lf 3522845))) (node (node (lf 99516339658901) (lf 8265042144118633463824) (lf 99516339658901) (lf 99516339658901)) (node (lf 100617327796375) (lf 1008916274136809512) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956932425629850) (lf 882790749182656534) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3375445) (lf 108863462883376) (lf 3375445) (lf 3375445)))) (node (node (node (lf 872488965) (lf 10201096216) (lf 936856481612562500) (lf 872488965)) (node (lf 10551816850382935736334) (lf 112160387203096) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 11806208975238779568176) (lf 8265006131814288850990) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7315742797) (lf 138004547862584) (lf 7315742797) (lf 7315742797))) (node (node (lf 1006739467) (lf 819754092724666420) (lf 1006739467) (lf 1006739467)) (node (lf 1400875) (lf 109961632350236) (lf 1400875) (lf 1400875)) (node (lf 7181279307) (lf 9371954895824997842998) (lf 7181279307) (lf 7181279307)) (node (lf 210015244697662) (lf 792708304966385672) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 44533509398537) (lf 9371648630159615164432) (lf 44533509398537) (lf 44533509398537)) (node (lf 3288670225) (lf 116558836432926) (lf 3288670225) (lf 3288670225)) (node (lf 14295916741) (lf 698139315498287116) (lf 14295916741) (lf 14295916741)) (node (lf 3162411) (lf 129752305074196) (lf 3162411) (lf 3162411))) (node (node (lf 30238650343447) (lf 7084252369413516525592) (lf 30238650343447) (lf 30238650343447)) (node (lf 35737953443865) (lf 864786790262095916) (lf 35737953443865) (lf 35737953443865)) (node (lf 23623114832) (lf 13154607172) (lf 23623114832) (lf 23623114832)) (node (lf 3473761) (lf 13154189380) (lf 3473761) (lf 3473761)))) (node (node (node (lf 13221601413) (lf 86865915215902) (lf 13221601413) (lf 13221601413)) (node (lf 55528357437477) (lf 6641539521041959993372) (lf 55528357437477) (lf 55528357437477)) (node (lf 46734412161093) (lf 9371954891426951331886) (lf 46734412161093) (lf 46734412161093)) (node (lf 8523735143) (lf 936857584546742342) (lf 8523735143) (lf 8523735143))) (node (node (lf 24740957888517) (lf 918841539252813888) (lf 24740957888517) (lf 24740957888517)) (node (lf 90673421238059478307651620) (lf 86864371712030) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 12249124497688531337228) (lf 116561655005256) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 3260675) (lf 891787499989942280) (lf 3260675) (lf 3260675))) (node (node (lf 7674638247921714299016) (lf 954842291477217296) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 12282388627) (lf 116553870049320) (lf 12282388627) (lf 12282388627)) (node (lf 999917328870719638) (lf 698140415144149006) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3277113) (lf 7305649325995941199894) (lf 3277113) (lf 3277113))) (node (node (lf 118209782161559) (lf 900803493189976088) (lf 118209782161559) (lf 118209782161559)) (node (lf 1564851) (lf 1144013269854748716) (lf 1564851) (lf 1564851)) (node (lf 1990887) (lf 1269878) (lf 1990887) (lf 1990887)) (node (lf 3408241) (lf 130857722298476) (lf 3408241) (lf 3408241)))) (node (node (node (lf 10134560903) (lf 107214061027368) (lf 10134560903) (lf 10134560903)) (node (lf 56628003266567) (lf 783712100156801052) (lf 56628003266567) (lf 56628003266567)) (node (lf 12027736550504384708614) (lf 8265060178308352278580) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7315726417) (lf 130852286480488) (lf 7315726417) (lf 7315726417))) (node (node (lf 1171471) (lf 1008918479804039244) (lf 1171471) (lf 1171471)) (node (lf 131403519221931) (lf 954849988058644510) (lf 131403519221931) (lf 131403519221931)) (node (lf 8707854109071898083468) (lf 139652204838996) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 3162383) (lf 129751768203276) (lf 3162383) (lf 3162383))) (node (node (lf 46731190509587) (lf 8264925050528321617936) (lf 46731190509587) (lf 46731190509587)) (node (lf 103915996881045) (lf 1008905279020367912) (lf 103915996881045) (lf 103915996881045)) (node (lf 680011) (lf 1130493676355878932) (lf 680011) (lf 680011)) (node (lf 3260741) (lf 114360215797796) (lf 3260741) (lf 3260741))) (node (node (lf 31337759301653) (lf 7084333434206809341976) (lf 31337759301653) (lf 31337759301653)) (node (lf 4094074909) (lf 13422362668) (lf 4094074909) (lf 4094074909)) (node (lf 7852564517) (lf 137999849816102) (lf 7852564517) (lf 7852564517)) (node (lf 3506557) (lf 891802893152731172) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1204357) (lf 918841536031588368) (lf 1071953475720249392) (lf 1204357)) (node (lf 1286173) (lf 9371765728147973521432) (lf 1286173) (lf 1286173)) (node (lf 12953575607) (lf 7527082325669036064814) (lf 12953575607) (lf 12953575607)) (node (lf 130857387475110) (lf 138000521297968) (lf 130857387475110) (lf 130857387475110))) (node (node (lf 79791760605869320014209028) (lf 112163272884268) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 57727112241161) (lf 9371756723147742019612) (lf 57727112241161) (lf 57727112241161)) (node (lf 12101532530700077006856) (lf 7896125297933001785398) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 65427854778423) (lf 114358336749576) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 783713206245908614) (lf 6641512492847125954576) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 3288719401) (lf 8264961087021922041886) (lf 3288719401) (lf 3288719401)) (node (lf 102158438002440724053245970) (lf 891797947497889800) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 3490079) (lf 7231862345302922264590) (lf 3490079) (lf 3490079))) (node (node (lf 99516339626117) (lf 116557896908816) (lf 99516339626117) (lf 99516339626117)) (node (lf 104465887019158) (lf 963882476215304232) (lf 104465887019158) (lf 104465887019158)) (node (lf 14832803997) (lf 137998776467478) (lf 14832803997) (lf 14832803997)) (node (lf 3408215) (lf 130853695766576) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1409392645) (lf 878288799225069596) (lf 107760059220036) (lf 1409392645)) (node (lf 999903581552459918) (lf 116558433779736) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1441187618913452080) (lf 112161863598126) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 7315497005) (lf 891820488761327684) (lf 7315497005) (lf 7315497005))) (node (node (lf 11476770955) (lf 13087703092) (lf 11476770955) (lf 11476770955)) (node (lf 7181033515) (lf 8265060165114212745244) (lf 7181033515) (lf 7181033515)) (node (lf 1053954476615417994) (lf 7822338327135587500096) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 17114718399) (lf 8707655911099364409352) (lf 17114718399) (lf 17114718399))) (node (node (lf 79724190736521) (lf 7526983229984559317008) (lf 79724190736521) (lf 79724190736521)) (node (lf 11879694480) (lf 8265096195010743402526) (lf 11879694480) (lf 11879694480)) (node (lf 990909030104334484) (lf 738675560435449868) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3391789) (lf 81371645935636) (lf 3391789) (lf 3391789))) (node (node (lf 30238650327047) (lf 9371648634557661675544) (lf 30238650327047) (lf 30238650327047)) (node (lf 499755) (lf 954858784151683116) (lf 499755) (lf 499755)) (node (lf 1843421) (lf 16845946950) (lf 1843421) (lf 1843421)) (node (lf 3162467) (lf 13288407110) (lf 3162467) (lf 3162467)))) (node (node (node (lf 1105927) (lf 878301993499017246) (lf 1105927) (lf 1105927)) (node (lf 88255274378863047984037892) (lf 86871887822876) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 117111747322053) (lf 8264961099116549947444) (lf 117111747322053) (lf 117111747322053)) (node (lf 140203773452463) (lf 1071965573368102982) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 112709673787531) (lf 13423108168) (lf 112709673787531) (lf 112709673787531)) (node (lf 1433647) (lf 10603528222) (lf 1433647) (lf 1433647)) (node (lf 130305886871693) (lf 9371900862525073948744) (lf 130305886871693) (lf 130305886871693)) (node (lf 3350935) (lf 8781587002582412951560) (lf 3350935) (lf 3350935))) (node (node (lf 1204243) (lf 810727101253910544) (lf 1204243) (lf 1204243)) (node (lf 31339638579237) (lf 819750793317302312) (lf 31339638579237) (lf 31339638579237)) (node (lf 1843415) (lf 747682759824424974) (lf 1843415) (lf 1843415)) (node (lf 3522875) (lf 792716005708529686) (lf 3522875) (lf 3522875))) (node (node (lf 100615985488007) (lf 783709901133545496) (lf 100615985488007) (lf 100615985488007)) (node (lf 1466539) (lf 12214255660) (lf 1466539) (lf 1466539)) (node (lf 1925315) (lf 1130500274499485732) (lf 1925315) (lf 1925315)) (node (lf 3309941) (lf 966772) (lf 3309941) (lf 3309941)))) (node (node (node (lf 11208351879) (lf 109964249595944) (lf 11208351879) (lf 11208351879)) (node (lf 100617059360903) (lf 918820090991181852) (lf 100617059360903) (lf 100617059360903)) (node (lf 1035937878814244998) (lf 123157382692916) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1657385143260479536) (lf 138004547928172) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 25840603750411) (lf 14362001475) (lf 25840603750411) (lf 25840603750411)) (node (lf 131403519221903) (lf 6641611579735509680158) (lf 131403519221903) (lf 131403519221903)) (node (lf 6510223437) (lf 8265105231896812109908) (lf 6510223437) (lf 6510223437)) (node (lf 3490065) (lf 7231862344203410636812) (lf 3490065) (lf 3490065))) (node (node (lf 46731190542357) (lf 7822230214356251344912) (lf 46731190542357) (lf 46731190542357)) (node (lf 99517749035156) (lf 954863182198259752) (lf 99517749035156) (lf 99517749035156)) (node (lf 1810635) (lf 1130512368053829652) (lf 1810635) (lf 1810635)) (node (lf 3211591) (lf 11006804004) (lf 3211591) (lf 3211591))) (node (node (lf 1261021641035644936) (lf 7895990173451506008088) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 499741) (lf 954875276826345516) (lf 499741) (lf 499741)) (node (lf 15369543845) (lf 1130512369261789222) (lf 15369543845) (lf 15369543845)) (node (lf 3408255) (lf 792724801801551910) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 1335431) (lf 954870333050617872) (lf 936857579513495608) (lf 1335431)) (node (lf 846763051944411276) (lf 7896071238244798824472) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12819292335) (lf 7084369475098456277038) (lf 12819292335) (lf 12819292335)) (node (lf 13355938164705535279146) (lf 138000521396272) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 110510650499205) (lf 116553870237740) (lf 110510650499205) (lf 110510650499205)) (node (lf 31338833158153) (lf 7822239228152575868956) (lf 31338833158153) (lf 31338833158153)) (node (lf 14027399367) (lf 117659958689846) (lf 14027399367) (lf 14027399367)) (node (lf 2089211) (lf 6125057697579801018376) (lf 2089211) (lf 2089211))) (node (node (lf 26939175854093) (lf 83572547584016) (lf 26939175854093) (lf 26939175854093)) (node (lf 35737416605737) (lf 8265006123018195828766) (lf 35737416605737) (lf 35737416605737)) (node (lf 14430134419) (lf 85221278810120) (lf 14430134419) (lf 14430134419)) (node (lf 3309861) (lf 8781442890692871716878) (lf 3309861) (lf 3309861))) (node (node (lf 6641530511650192507012) (lf 8265096187314162008080) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 31339772813353) (lf 15033172008) (lf 31339772813353) (lf 31339772813353)) (node (lf 17114587351) (lf 16845668388) (lf 17114587351) (lf 17114587351)) (node (lf 3391835) (lf 13288128568) (lf 3391835) (lf 3391835)))) (node (node (node (lf 4630683653) (lf 783715955829489692) (lf 1071965570348154950) (lf 4630683653)) (node (lf 352291) (lf 7896161310237346398232) (lf 352291) (lf 352291)) (node (lf 581699) (lf 9371864819434403758126) (lf 581699) (lf 581699)) (node (lf 15906717924) (lf 107762542248004) (lf 15906717924) (lf 15906717924))) (node (node (lf 7453250302387237781643) (lf 878307492667850806) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1053937981793255562) (lf 123155772080156) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 59928551710733) (lf 117660629778496) (lf 59928551710733) (lf 59928551710733)) (node (lf 17114603713) (lf 1062924286098341896) (lf 17114603713) (lf 17114603713))) (node (node (lf 114908697059465) (lf 9371657637358869921808) (lf 114908697059465) (lf 114908697059465)) (node (lf 1466419) (lf 9371954882630858309662) (lf 1466419) (lf 1466419)) (node (lf 1540295949585891398) (lf 891797947766325260) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 3457327) (lf 107762206408726) (lf 3457327) (lf 3457327))) (node (node (lf 84023517546404981246148614) (lf 6715326495137909162008) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 516123) (lf 819754091852234796) (lf 516123) (lf 516123)) (node (lf 942183) (lf 2056296) (lf 942183) (lf 942183)) (node (lf 3309923) (lf 13959495760) (lf 3309923) (lf 3309923)))) (node (node (node (lf 4764803079) (lf 10603749406) (lf 4764803079) (lf 4764803079)) (node (lf 125356406513826) (lf 783712100156768284) (lf 125356406513826) (lf 125356406513826)) (node (lf 125907840311429) (lf 7896071253637961613364) (lf 125907840311429) (lf 125907840311429)) (node (lf 139654017663150) (lf 138001997807686) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 112710479126669) (lf 13690830915) (lf 112710479126669) (lf 112710479126669)) (node (lf 61026049777679) (lf 1144001175226744862) (lf 61026049777679) (lf 61026049777679)) (node (lf 130306155323533) (lf 139651667968076) (lf 130306155323533) (lf 130306155323533)) (node (lf 3514795) (lf 74774710386696) (lf 3514795) (lf 3514795))) (node (node (lf 12013707411) (lf 9664036880) (lf 12013707411) (lf 12013707411)) (node (lf 64325255864357) (lf 954858784151683112) (lf 64325255864357) (lf 64325255864357)) (node (lf 15101239497) (lf 936833944174329870) (lf 15101239497) (lf 15101239497)) (node (lf 3440961) (lf 7674737329858134196246) (lf 3440961) (lf 3440961))) (node (node (lf 6715326495144419672198) (lf 918817891967926296) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 2056363) (lf 1144014369366392876) (lf 2056363) (lf 2056363)) (node (lf 7315726437) (lf 891802896575283236) (lf 7315726437) (lf 7315726437)) (node (lf 3449251) (lf 792723698129174564) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13356032135) (lf 548904) (lf 13356032135) (lf 13356032135)) (node (lf 1035923583015338118) (lf 1008892084880769052) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535120453701) (lf 9371909858729212428340) (lf 44535120453701) (lf 44535120453701)) (node (lf 7986913395) (lf 16845291636) (lf 7986913395) (lf 7986913395))) (node (node (lf 9961448974183116652550) (lf 17046683715) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 131403384938639) (lf 7822203200455068467230) (lf 131403384938639) (lf 131403384938639)) (node (lf 53331750363153) (lf 1130480481410842632) (lf 53331750363153) (lf 53331750363153)) (node (lf 3162391) (lf 6051207674188580175886) (lf 3162391) (lf 3162391))) (node (node (lf 46732801187861) (lf 100065222246416) (lf 46732801187861) (lf 46732801187861)) (node (lf 31339772698647) (lf 918839882200645672) (lf 31339772698647) (lf 31339772698647)) (node (lf 1827019) (lf 1130533258775068692) (lf 1827019) (lf 1827019)) (node (lf 3457353) (lf 107763280150566) (lf 3457353) (lf 3457353))) (node (node (lf 84122774184073) (lf 7084360455804573614104) (lf 84122774184073) (lf 84122774184073)) (node (lf 105565801316508) (lf 14227767340) (lf 105565801316508) (lf 105565801316508)) (node (lf 7986815079) (lf 137999850209318) (lf 7986815079) (lf 7986815079)) (node (lf 3539327) (lf 8781713119864653971494) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 1335443) (lf 107212584583192) (lf 7674737355146901635140) (lf 1335443)) (node (lf 8117414155484147122316) (lf 7822320290746845429784) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 17114325167) (lf 8264961095818015064110) (lf 17114325167) (lf 17114325167)) (node (lf 16040943787) (lf 138001997414456) (lf 16040943787) (lf 16040943787))) (node (node (lf 900799099506311300) (lf 123151745310764) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 57728186064937) (lf 7527136358968959959068) (lf 57728186064937) (lf 57728186064937)) (node (lf 114912455598217) (lf 8265096208204882935862) (lf 114912455598217) (lf 114912455598217)) (node (lf 25502318652) (lf 6494001586253917896712) (lf 25502318652) (lf 25502318652))) (node (node (lf 44533509398543) (lf 702640709391581200) (lf 44533509398543) (lf 44533509398543)) (node (lf 4362477613) (lf 112160789856286) (lf 4362477613) (lf 4362477613)) (node (lf 64327135043605) (lf 1130534357481406472) (lf 64327135043605) (lf 64327135043605)) (node (lf 3260711) (lf 107762072190996) (lf 3260711) (lf 3260711))) (node (node (lf 7822230220957683957892) (lf 702645107706527768) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 31339772715033) (lf 1144031961552699432) (lf 31339772715033) (lf 31339772715033)) (node (lf 1843297) (lf 16845766704) (lf 1843297) (lf 1843297)) (node (lf 3318163) (lf 950328) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074084997) (lf 918841536836894748) (lf 114357128986704) (lf 11074084997)) (node (lf 1400995) (lf 9371909843336049639448) (lf 1400995) (lf 1400995)) (node (lf 1630403) (lf 139649654702126) (lf 1630403) (lf 1630403)) (node (lf 15906668748) (lf 1130534361507938372) (lf 15906668748) (lf 15906668748))) (node (node (lf 15944059559941) (lf 13087719478) (lf 15944059559941) (lf 15944059559941)) (node (lf 59926672416805) (lf 9371900838335818137628) (lf 59926672416805) (lf 59926672416805)) (node (lf 59928551661581) (lf 8265096213702441074752) (lf 59928551661581) (lf 59928551661581)) (node (lf 3187075) (lf 882780300735184904) (lf 3187075) (lf 3187075))) (node (node (lf 114910844559501) (lf 864770297587630096) (lf 114910844559501) (lf 114910844559501)) (node (lf 92487031301390908245950482) (lf 105557411594280) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 14430134423) (lf 1071941932861472780) (lf 14430134423) (lf 14430134423)) (node (lf 3359031) (lf 129752439291926) (lf 3359031) (lf 3359031))) (node (node (lf 87421443301511) (lf 8264852997332330070040) (lf 87421443301511) (lf 87421443301511)) (node (lf 1548467) (lf 12080021548) (lf 1548467) (lf 1548467)) (node (lf 1990885) (lf 15972810779) (lf 1990885) (lf 1990885)) (node (lf 3309929) (lf 13959610448) (lf 3309929) (lf 3309929)))) (node (node (node (lf 2617434119) (lf 963877533244899358) (lf 2617434119) (lf 2617434119)) (node (lf 1368103) (lf 954848888546983964) (lf 1368103) (lf 1368103)) (node (lf 8412670172895966150788) (lf 8265042163909842763828) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7449976881) (lf 1071971070926241872) (lf 7449976881) (lf 7449976881))) (node (node (lf 918813498284261508) (lf 963882476215304259) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 91277957943850287122169870) (lf 864777994169057310) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8117504253868195217548) (lf 8265105227498765598796) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 3293449) (lf 96766418878476) (lf 3293449) (lf 3293449))) (node (node (lf 7748434236364146507923) (lf 6641611572038928285712) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93091568025198314593337364) (lf 864790088797028392) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1843401) (lf 137998239711246) (lf 1843401) (lf 1843401)) (node (lf 3547567) (lf 96768029491236) (lf 3547567) (lf 3547567))) (node (node (lf 7896026205551489900678) (lf 1008889885857513496) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 4362575917) (lf 954868679756480556) (lf 4362575917) (lf 4362575917)) (node (lf 7852630117) (lf 137999716089892) (lf 7852630117) (lf 7852630117)) (node (lf 3391869) (lf 90166933258276) (lf 3391869) (lf 3391869)))) (node (node (node (lf 22541666230281) (lf 123151745089571) (lf 22541666230281) (lf 22541666230281)) (node (lf 31338833174565) (lf 95667980976156) (lf 31338833174565) (lf 31338833174565)) (node (lf 44535120453641) (lf 7822284278442500816950) (lf 44535120453641) (lf 44535120453641)) (node (lf 7852564565) (lf 7674521149379438624776) (lf 7852564565) (lf 7852564565))) (node (node (lf 96216999387271) (lf 1144030862041055299) (lf 96216999387271) (lf 96216999387271)) (node (lf 8781505959233624260750) (lf 98966650126366) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 123709085556881) (lf 16845438984) (lf 123709085556881) (lf 123709085556881)) (node (lf 3391773) (lf 9529917454) (lf 3391773) (lf 3391773))) (node (node (lf 99516339626131) (lf 105562780467216) (lf 99516339626131) (lf 99516339626131)) (node (lf 65424633159703) (lf 918844280247222312) (lf 65424633159703) (lf 65424633159703)) (node (lf 2056403) (lf 10403102742) (lf 2056403) (lf 2056403)) (node (lf 3391821) (lf 130853024677926) (lf 3391821) (lf 3391821))) (node (node (lf 84122707067016) (lf 8264952076524132401176) (lf 84122707067016) (lf 84122707067016)) (node (lf 4362592287) (lf 963886874261880876) (lf 4362592287) (lf 4362592287)) (node (lf 7449927751) (lf 137999850324006) (lf 7449927751) (lf 7449927751)) (node (lf 878288798419763216) (lf 96764942549040) (lf 878288798419763216) (lf 878288798419763216)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 79169333854224) (lf 8707800048277673082928) (lf 77978150488493595035746308)) (node (lf 1302683) (lf 100065759117336) (lf 1302683) (lf 1302683)) (node (lf 4228243487) (lf 1144037459110920236) (lf 4228243487) (lf 4228243487)) (node (lf 16040911047) (lf 936845489918836784) (lf 16040911047) (lf 16040911047))) (node (node (lf 79791760605864921497911300) (lf 98959536521251) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 57727649128487) (lf 7822230220953321111580) (lf 57727649128487) (lf 57727649128487)) (node (lf 57729796874249) (lf 9371846809433940754486) (lf 57729796874249) (lf 57729796874249)) (node (lf 69826975260727) (lf 9127264264) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 711647915559436422) (lf 684626310882066448) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 3288719405) (lf 7527091324072197799966) (lf 3288719405) (lf 3288719405)) (node (lf 123159329702032) (lf 137997836550152) (lf 123159329702032) (lf 123159329702032)) (node (lf 3359007) (lf 9530425358) (lf 3359007) (lf 3359007))) (node (node (lf 117108525703317) (lf 112159850332176) (lf 117108525703317) (lf 117108525703317)) (node (lf 105015642742935) (lf 1144024264971190312) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101305037) (lf 891797948437413910) (lf 15101305037) (lf 15101305037)) (node (lf 3391829) (lf 114361021104176) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1409359877) (lf 13087473688) (lf 8707800059272789360708) (lf 1409359877)) (node (lf 855771350710796430) (lf 7822338305145354944536) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1441187619047702584) (lf 109962840309806) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 893029) (lf 138004682096696) (lf 893029) (lf 893029))) (node (node (lf 2885787659) (lf 878307492533633076) (lf 2885787659) (lf 2885787659)) (node (lf 3154485291) (lf 9371846795140289593372) (lf 3154485291) (lf 3154485291)) (node (lf 12175328511995280900106) (lf 109964048269376) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 210015244632126) (lf 7231916385199915925512) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 10035389090457605750796) (lf 711647908914774032) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 4362477585) (lf 117658348077086) (lf 4362477585) (lf 4362477585)) (node (lf 117112149942421) (lf 698140415009931276) (lf 117112149942421) (lf 117112149942421)) (node (lf 3244331) (lf 9933078548) (lf 3244331) (lf 3244331))) (node (node (lf 47830836387863) (lf 7526974227183351070744) (lf 47830836387863) (lf 47830836387863)) (node (lf 11511056563710617616424) (lf 900815587817930796) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 23623114832) (lf 16845930564) (lf 23623114832) (lf 23623114832)) (node (lf 3490145) (lf 129755526299716) (lf 3490145) (lf 3490145)))) (node (node (node (lf 11074183301) (lf 107212987236382) (lf 11074183301) (lf 11074183301)) (node (lf 29140078338053) (lf 6715326497336932417564) (lf 29140078338053) (lf 29140078338053)) (node (lf 97926681079912863791333380) (lf 7084369478396991160372) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449927727) (lf 1130517868967493702) (lf 7449927727) (lf 7449927727))) (node (node (lf 42334217805837) (lf 12885450816) (lf 42334217805837) (lf 42334217805837)) (node (lf 90673421184014633310388236) (lf 783713199668396062) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 114912724082885) (lf 117661166649416) (lf 114912724082885) (lf 114912724082885)) (node (lf 3293443) (lf 8781541966586139164680) (lf 3293443) (lf 3293443))) (node (node (lf 936845489248256140) (lf 1008885487810969616) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 16308953267) (lf 117653515894824) (lf 16308953267) (lf 16308953267)) (node (lf 15101255893) (lf 10403037198) (lf 15101255893) (lf 15101255893)) (node (lf 3359035) (lf 6494001593950499291158) (lf 3359035) (lf 3359035))) (node (node (lf 100615985488019) (lf 918817891967893528) (lf 100615985488019) (lf 100615985488019)) (node (lf 1564843) (lf 864791188308672556) (lf 1564843) (lf 1564843)) (node (lf 1892547) (lf 2056310) (lf 1892547) (lf 1892547)) (node (lf 3457393) (lf 15838642284) (lf 3457393) (lf 3457393)))) (node (node (node (lf 11208302727) (lf 100059182333987) (lf 11208302727) (lf 11208302727)) (node (lf 88859811084653856798556166) (lf 810733698323677212) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 127008023060679) (lf 9371864822732938641460) (lf 127008023060679) (lf 127008023060679)) (node (lf 7315726385) (lf 138004682096744) (lf 7315726385) (lf 7315726385))) (node (node (lf 17043571204107) (lf 1144026463994478659) (lf 17043571204107) (lf 17043571204107)) (node (lf 105015240155303) (lf 963857187447603230) (lf 105015240155303) (lf 105015240155303)) (node (lf 1712209) (lf 123159664394326) (lf 1712209) (lf 1712209)) (node (lf 3244303) (lf 9396207628) (lf 3244303) (lf 3244303))) (node (node (lf 46732801122323) (lf 9371729694952907980816) (lf 46732801122323) (lf 46732801122323)) (node (lf 846776247694688404) (lf 864791188308672552) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 190221015138330) (lf 137998641856532) (lf 190221015138330) (lf 190221015138330)) (node (lf 3293509) (lf 11006705700) (lf 3293509) (lf 3293509))) (node (node (lf 31337759301641) (lf 7527055291976643887128) (lf 31337759301641) (lf 31337759301641)) (node (lf 499765) (lf 1008916274136809516) (lf 499765) (lf 499765)) (node (lf 6778560549) (lf 882796796832153638) (lf 6778560549) (lf 6778560549)) (node (lf 3539325) (lf 1062939679261524004) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1597573) (lf 9664225296) (lf 8781713125362212110384) (lf 1597573)) (node (lf 10478020865789331144716) (lf 7527136356769936703512) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12953575599) (lf 98967723868206) (lf 12953575599) (lf 12953575599)) (node (lf 7047028777) (lf 1071953475719790619) (lf 7047028777) (lf 7047028777))) (node (node (lf 84122371432583) (lf 548908) (lf 84122371432583) (lf 84122371432583)) (node (lf 31339370061861) (lf 7084369465202851627036) (lf 31339370061861) (lf 31339370061861)) (node (lf 114912455614661) (lf 8265060179407863906358) (lf 114912455614661) (lf 114912455614661)) (node (lf 13798732086116386390102) (lf 9127657480) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 783713206178758790) (lf 6715299469142098378768) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 35737416622097) (lf 9371765731446508404766) (lf 35737416622097) (lf 35737416622097)) (node (lf 14430150867) (lf 1130512367248523272) (lf 14430150867) (lf 14430150867)) (node (lf 3178789) (lf 7305649321597894688782) (lf 3178789) (lf 3178789))) (node (node (lf 117108525670533) (lf 117657408552976) (lf 117108525670533) (lf 117108525670533)) (node (lf 100617260679318) (lf 1008918473160097832) (lf 100617260679318) (lf 100617260679318)) (node (lf 14832738461) (lf 1130534358420930582) (lf 14832738461) (lf 14832738461)) (node (lf 3424599) (lf 11812110384) (lf 3424599) (lf 3424599)))) (node (node (node (lf 2483134469) (lf 89620666974236) (lf 936857581124190278) (lf 2483134469)) (node (lf 8191210140077751713934) (lf 117657945423896) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953559217) (lf 7822338317239982850094) (lf 12953559217) (lf 12953559217)) (node (lf 7315693613) (lf 1130512371275055172) (lf 7315693613) (lf 7315693613))) (node (node (lf 13624254603) (lf 963869282075697204) (lf 13624254603) (lf 13624254603)) (node (lf 90068884478223274941366282) (lf 9371864809538799108124) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1679437) (lf 7896125303430559924288) (lf 1679437) (lf 1679437)) (node (lf 1148555359906676926) (lf 882780298319167496) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 97316511015053) (lf 86871082516496) (lf 97316511015053) (lf 97316511015053)) (node (lf 105564995960976) (lf 9371900839435329765406) (lf 105564995960976) (lf 105564995960976)) (node (lf 1761367) (lf 747682759690207244) (lf 1761367) (lf 1761367)) (node (lf 3440941) (lf 90170020102166) (lf 3440941) (lf 3440941))) (node (node (lf 47830836371463) (lf 711652306961285144) (lf 47830836371463) (lf 47830836371463)) (node (lf 499739) (lf 963865983540641836) (lf 499739) (lf 499739)) (node (lf 15101305041) (lf 13959913552) (lf 15101305041) (lf 15101305041)) (node (lf 3195235) (lf 129755660517446) (lf 3195235) (lf 3195235)))) (node (node (node (lf 1006706695) (lf 864777994370547742) (lf 1006706695) (lf 1006706695)) (node (lf 88255274414891845003001860) (lf 8264852999531353325596) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 125907840344261) (lf 9371765743541136310324) (lf 125907840344261) (lf 125907840344261)) (node (lf 139654017663206) (lf 1130534361642156102) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 112710479093899) (lf 13422362691) (lf 112710479093899) (lf 112710479093899)) (node (lf 26941189316623) (lf 954849988058611742) (lf 26941189316623) (lf 26941189316623)) (node (lf 121510062301381) (lf 116561923440716) (lf 121510062301381) (lf 121510062301381)) (node (lf 3416479) (lf 936823497203253256) (lf 3416479) (lf 3416479))) (node (node (lf 1543675923) (lf 819734300642869264) (lf 1543675923) (lf 1543675923)) (node (lf 64325255864371) (lf 864786790262095912) (lf 64325255864371) (lf 64325255864371)) (node (lf 1761481) (lf 792718756098211854) (lf 1761481) (lf 1761481)) (node (lf 3350935) (lf 7305793441184017317910) (lf 3350935) (lf 3350935))) (node (node (lf 118208171532423) (lf 810731499300421656) (lf 118208171532423) (lf 118208171532423)) (node (lf 1466523) (lf 954863182198259756) (lf 1466523) (lf 1466523)) (node (lf 1990851) (lf 90170355810340) (lf 1990851) (lf 1990851)) (node (lf 3252619) (lf 747687701855387684) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13355835527) (lf 112161125400616) (lf 13355835527) (lf 13355835527)) (node (lf 127005875364007) (lf 10469343260) (lf 127005875364007) (lf 127005875364007)) (node (lf 8486466154191170060422) (lf 139650057355316) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1657385143260282928) (lf 130852286529646) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 25840603750407) (lf 14362894422) (lf 25840603750407) (lf 25840603750407)) (node (lf 96218744414351) (lf 7084333437505344225310) (lf 96218744414351) (lf 96218744414351)) (node (lf 53331750395921) (lf 9371909876321398472788) (lf 53331750395921) (lf 53331750395921)) (node (lf 3522833) (lf 7305649320498383061004) (lf 3522833) (lf 3522833))) (node (node (lf 46732801155093) (lf 9371756716550672252944) (lf 46732801155093) (lf 46732801155093)) (node (lf 846776247694688404) (lf 1008906378532012072) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 2056413) (lf 936833944576983060) (lf 2056413) (lf 2056413)) (node (lf 3227975) (lf 11006820388) (lf 3227975) (lf 3227975))) (node (node (lf 1261038683667218452) (lf 8264925054926368129048) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 12953559221) (lf 963882476215304236) (lf 12953559221) (lf 12953559221)) (node (lf 129757741613220) (lf 936839992360697894) (lf 129757741613220) (lf 129757741613220)) (node (lf 3441023) (lf 91266444886054) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 1597575) (lf 963849490866397200) (lf 114356189265976) (lf 1597575)) (node (lf 990878240020267148) (lf 8265006119719660945432) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12819292319) (lf 7527091332868290822190) (lf 12819292319) (lf 12819292319)) (node (lf 16040960235) (lf 138000521412656) (lf 16040960235) (lf 16040960235))) (node (node (lf 110511187435657) (lf 116561319460908) (lf 110511187435657) (lf 110511187435657)) (node (lf 57728185999397) (lf 7896026204447548293148) (lf 57728185999397) (lf 57728185999397)) (node (lf 114912455614601) (lf 123157516910646) (lf 114912455614601) (lf 114912455614601)) (node (lf 2056435) (lf 738665109437841416) (lf 2056435) (lf 2056435))) (node (node (lf 44531361898509) (lf 7822104113566684741648) (lf 44531361898509) (lf 44531361898509)) (node (lf 26941055115281) (lf 9371810767442782191646) (lf 26941055115281) (lf 26941055115281)) (node (lf 8929188018558074372242) (lf 137997836943368) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 3326245) (lf 90169885884436) (lf 3326245) (lf 3326245))) (node (node (lf 7822122132367603810436) (lf 9371900831738748370960) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 31339772813337) (lf 17046683688) (lf 31339772813337) (lf 31339772813337)) (node (lf 14967038111) (lf 11141341222) (lf 14967038111) (lf 14967038111)) (node (lf 3440987) (lf 13959299128) (lf 3440987) (lf 3440987)))) (node (node (node (lf 4630814725) (lf 878301993364799516) (lf 108859570847814) (lf 4630814725)) (node (lf 417827) (lf 8265096191712208519192) (lf 417827) (lf 417827)) (node (lf 614467) (lf 116559910174766) (lf 614467) (lf 614467)) (node (lf 130307833233612) (lf 138001863475268) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 1155085) (lf 900827140072210486) (lf 1155085) (lf 1155085)) (node (lf 24741897609229) (lf 139648446742556) (lf 24741897609229) (lf 24741897609229)) (node (lf 59928820162629) (lf 123158187999296) (lf 59928820162629) (lf 59928820162629)) (node (lf 1843393) (lf 74774709993480) (lf 1843393) (lf 1843393))) (node (node (lf 114910844559503) (lf 79167790317584) (lf 114910844559503) (lf 114910844559503)) (node (lf 3691421747) (lf 95660598984744) (lf 3691421747) (lf 3691421747)) (node (lf 1540278906820018198) (lf 936833944040112140) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 3277107) (lf 108861718052886) (lf 3277107) (lf 3277107))) (node (node (lf 87421443301523) (lf 7084261376612771282968) (lf 87421443301523) (lf 87421443301523)) (node (lf 417835) (lf 864790088797028396) (lf 417835) (lf 417835)) (node (lf 106994141370981130044981282) (lf 15838576667) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3342691) (lf 129756331606096) (lf 3342691) (lf 3342691)))) (node (node (node (lf 1543626759) (lf 13087522846) (lf 1543626759) (lf 1543626759)) (node (lf 125355399856260) (lf 900805692213231644) (lf 125355399856260) (lf 125355399856260)) (node (lf 7822338331541218279556) (lf 8265006135112823734324) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 139654017630382) (lf 114359612014672) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 112710479093893) (lf 13691805772) (lf 112710479093893) (lf 112710479093893)) (node (lf 91276186993368266130636814) (lf 783713199668428830) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 121509793800333) (lf 7896161338824648720460) (lf 121509793800333) (lf 121509793800333)) (node (lf 3547567) (lf 8781713103371979554824) (lf 3547567) (lf 3547567))) (node (node (lf 14161191059) (lf 954842291477250064) (lf 14161191059) (lf 14161191059)) (node (lf 64325255864341) (lf 1008901980485435432) (lf 64325255864341) (lf 64325255864341)) (node (lf 1843413) (lf 85221681463310) (lf 1843413) (lf 1843413)) (node (lf 3473729) (lf 891795196571336726) (lf 3473729) (lf 3473729))) (node (node (lf 7895918115861830975622) (lf 10200907800) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9224227824150015983770) (lf 900825483422728236) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 7852597349) (lf 1130512369127571492) (lf 7852597349) (lf 7852597349)) (node (lf 3187075) (lf 8707655926492527198244) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1122313) (lf 1597480) (lf 1122313) (lf 1122313)) (node (lf 1035927981061849222) (lf 1144000075715149852) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 57729259987013) (lf 9371954894725486215220) (lf 57729259987013) (lf 57729259987013)) (node (lf 7718199347) (lf 666607519426314248) (lf 7718199347) (lf 7718199347))) (node (node (lf 87420906365067) (lf 963886874261880899) (lf 87420906365067) (lf 87420906365067)) (node (lf 7010555477762724118670) (lf 8264925058224903012382) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 5436416017) (lf 1130481580922486792) (lf 5436416017) (lf 5436416017)) (node (lf 3408153) (lf 90169483231246) (lf 3408153) (lf 3408153))) (node (node (lf 83418980840614172431630340) (lf 7822239221555506102288) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 65424767508519) (lf 12885426216) (lf 65424767508519) (lf 65424767508519)) (node (lf 2056415) (lf 1071941933398343700) (lf 2056415) (lf 2056415)) (node (lf 3244363) (lf 108862791794726) (lf 3244363) (lf 3244363))) (node (node (lf 10268893333) (lf 7527082313574408159256) (lf 10268893333) (lf 10268893333)) (node (lf 1564735) (lf 14362001452) (lf 1564735) (lf 1564735)) (node (lf 7047274567) (lf 1130533259983028262) (lf 7047274567) (lf 7047274567)) (node (lf 684626312694005776) (lf 96764003024944) (lf 684626312694005776) (lf 684626312694005776))))) (node (node (node (node (lf 1597587) (lf 107212584615960) (lf 891820485338775620) (lf 1597587)) (node (lf 1302559) (lf 7896107267041817853976) (lf 1302559) (lf 1302559)) (node (lf 17114325151) (lf 9371765740242601426990) (lf 17114325151) (lf 17114325151)) (node (lf 9224444023324234301610) (lf 114359611818040) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 900803497552822404) (lf 123158389325868) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 57727649128457) (lf 105563585773596) (lf 57727649128457) (lf 57727649128457)) (node (lf 13490495625) (lf 9371900852629469298742) (lf 13490495625) (lf 13490495625)) (node (lf 25502253116) (lf 747672308692598792) (lf 25502253116) (lf 25502253116))) (node (node (lf 26939175837705) (lf 702640709660016656) (lf 26939175837705) (lf 26939175837705)) (node (lf 3288702993) (lf 7822338308443889827870) (lf 3288702993) (lf 3288702993)) (node (lf 1531287650685304900) (lf 137997837041672) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 3309863) (lf 108861583835156) (lf 3309863) (lf 3309863))) (node (node (lf 7822230220957885309060) (lf 6420169582758764707864) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 35737953542185) (lf 1144037459110920232) (lf 35737953542185) (lf 35737953542185)) (node (lf 23623114832) (lf 1269816) (lf 23623114832) (lf 23623114832)) (node (lf 3375457) (lf 966712) (lf 3375457) (lf 3375457)))) (node (node (node (lf 13221568645) (lf 10469531676) (lf 8781713142954398154832) (lf 13221568645)) (node (lf 1466531) (lf 9371954879332323426328) (lf 1466531) (lf 1466531)) (node (lf 1663171) (lf 7896161322331974303790) (lf 1663171) (lf 1663171)) (node (lf 1957999) (lf 107762542346308) (lf 1957999) (lf 1957999))) (node (node (lf 24740957921293) (lf 954863182198366262) (lf 24740957921293) (lf 24740957921293)) (node (lf 59926672416781) (lf 8265105201110486532124) (lf 59926672416781) (lf 59926672416781)) (node (lf 12249124497688531386436) (lf 9371900858127027437632) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 3195139) (lf 8781532959386884407304) (lf 3195139) (lf 3195139))) (node (node (lf 114910844559497) (lf 900799095143464976) (lf 114910844559497) (lf 114910844559497)) (node (lf 12282405043) (lf 109955994976296) (lf 12282405043) (lf 12282405043)) (node (lf 14967038151) (lf 85221547343884) (lf 14967038151) (lf 14967038151)) (node (lf 3424567) (lf 130851950936086) (lf 3424567) (lf 3424567))) (node (node (lf 100615985504407) (lf 9371657641756916432920) (lf 100615985504407) (lf 100615985504407)) (node (lf 1548459) (lf 954862082686615596) (lf 1548459) (lf 1548459)) (node (lf 1876163) (lf 15973179502) (lf 1876163) (lf 1876163)) (node (lf 3359083) (lf 15838576744) (lf 3359083) (lf 3359083)))) (node (node (node (lf 4764917767) (lf 10939105320) (lf 4764917767) (lf 4764917767)) (node (lf 30239724216359) (lf 963856087935942684) (lf 30239724216359) (lf 30239724216359)) (node (lf 1630279) (lf 9371846808334429126708) (lf 1630279) (lf 1630279)) (node (lf 7449944145) (lf 1130534362313244752) (lf 7449944145) (lf 7449944145))) (node (node (lf 918820095555379338) (lf 963882483530252364) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 91277957943850287122137102) (lf 900806791724892190) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8707800064226900869260) (lf 9371954907919625748556) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 3326217) (lf 107761535320076) (lf 3326217) (lf 3326217))) (node (node (lf 1220629) (lf 6715398548333900709904) (lf 1220629) (lf 1220629)) (node (lf 93091568025196665124454420) (lf 900818886352863272) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1843353) (lf 9932333076) (lf 1843353) (lf 1843353)) (node (lf 3178821) (lf 11006312484) (lf 3178821) (lf 3178821))) (node (node (lf 7896026205551422750854) (lf 1143997876691894296) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4362575901) (lf 963875879145439276) (lf 4362575901) (lf 4362575901)) (node (lf 7315693637) (lf 137999716106276) (lf 7315693637) (lf 7315693637)) (node (lf 3416479) (lf 1062939679261130788) (lf 3416479) (lf 3416479)))) (node (node (node (lf 40133852274697) (lf 123158389325864) (lf 40133852274697) (lf 40133852274697)) (node (lf 22542605918217) (lf 8264925057125391384604) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729259986953) (lf 8265006136212335362102) (lf 57729259986953) (lf 57729259986953)) (node (lf 7852564533) (lf 675614717875765256) (lf 7852564533) (lf 7852564533))) (node (node (lf 96217938927759) (lf 1008923977362178134) (lf 96217938927759) (lf 96217938927759)) (node (lf 1450033) (lf 7896017198347805163550) (lf 1450033) (lf 1450033)) (node (lf 123709085524113) (lf 738675560167014408) (lf 123709085524113) (lf 123709085524113)) (node (lf 3440925) (lf 114358739402766) (lf 3440925) (lf 3440925))) (node (node (lf 117108525670547) (lf 8265006115321614434320) (lf 117108525670547) (lf 117108525670547)) (node (lf 93694038668630720082395158) (lf 13422362664) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1728667) (lf 16845553686) (lf 1728667) (lf 1728667)) (node (lf 3457357) (lf 11141038118) (lf 3457357) (lf 3457357))) (node (node (lf 237595) (lf 9371756720948718764056) (lf 237595) (lf 237595)) (node (lf 8523358271) (lf 1008922871206674476) (lf 8523358271) (lf 8523358271)) (node (lf 7449927719) (lf 138000520904752) (lf 7449927719) (lf 7449927719)) (node (lf 89619861667856) (lf 7305793455477668479024) (lf 89619861667856) (lf 89619861667856)))))) (node (node (node (node (node (lf 1106053) (lf 107212047745040) (lf 8781587024572645507120) (lf 1106053)) (node (lf 1269907) (lf 7896026202248525037592) (lf 1269907) (lf 1269907)) (node (lf 8523341871) (lf 6715425586424339398702) (lf 8523341871) (lf 8523341871)) (node (lf 16040911015) (lf 1130517867491098672) (lf 16040911015) (lf 16040911015))) (node (node (lf 79791760605869319544422404) (lf 98960543219756) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 31338833174537) (lf 7896017197248293535772) (lf 31338833174537) (lf 31338833174537)) (node (lf 12101424440460528091144) (lf 112162400469046) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 69826975162455) (lf 107761266884616) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 783705509597364358) (lf 684626311150501904) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 35737416622121) (lf 100066161770526) (lf 35737416622121) (lf 35737416622121)) (node (lf 1008921229187940496) (lf 882790748243132424) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 3408159) (lf 6125057700878335901710) (lf 3408159) (lf 3408159))) (node (node (lf 99516071190661) (lf 7822338300747308433424) (lf 99516071190661) (lf 99516071190661)) (node (lf 855784546461073558) (lf 13690830888) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 15101304989) (lf 936833944711200790) (lf 15101304989) (lf 15101304989)) (node (lf 3424597) (lf 11812012080) (lf 3424597) (lf 3424597)))) (node (node (node (lf 2483101701) (lf 1008913529116033048) (lf 936856482552086596) (lf 2483101701)) (node (lf 999886538786652302) (lf 7896125281440327368728) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1441187619047702576) (lf 8265042160611307880494) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 893005) (lf 16845275192) (lf 893005) (lf 893005))) (node (node (lf 5033287691) (lf 918833285130903604) (lf 5033287691) (lf 5033287691)) (node (lf 3020251147) (lf 112160655638556) (lf 3020251147) (lf 3020251147)) (node (lf 15772262603) (lf 7896107289032050409536) (lf 15772262603) (lf 15772262603)) (node (lf 1720444884563640382) (lf 7305703361494888349704) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 10035389090457605750792) (lf 6420178585559972954128) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 106114751783057) (lf 123155906297886) (lf 106114751783057) (lf 106114751783057)) (node (lf 14832804037) (lf 1130485979237498892) (lf 14832804037) (lf 14832804037)) (node (lf 3309867) (lf 738671709728833556) (lf 3309867) (lf 3309867))) (node (node (lf 47832447000599) (lf 85772107743256) (lf 47832447000599) (lf 47832447000599)) (node (lf 11511025036863824265240) (lf 918829986595848236) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1843423) (lf 13288128539) (lf 1843423) (lf 1843423)) (node (lf 3514795) (lf 13154304068) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221666949) (lf 107212987269150) (lf 13221666949) (lf 13221666949)) (node (lf 55528894341157) (lf 7084261378811794538524) (lf 55528894341157) (lf 55528894341157)) (node (lf 97926681115941660810297348) (lf 7527091336166825705524) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8523735087) (lf 108862053875782) (lf 8523735087) (lf 8523735087))) (node (node (lf 81000834017446539126980612) (lf 13087801408) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 90673421238059478307651596) (lf 810734797835272222) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 114912724082829) (lf 123158724870216) (lf 114912724082829) (lf 114912724082829)) (node (lf 3318163) (lf 936823496263729160) (lf 3318163) (lf 3318163))) (node (node (lf 936845489248256136) (lf 1143993478645350416) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 8929043885775664726162) (lf 123151745122344) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14430150857) (lf 16845488142) (lf 14430150857) (lf 14430150857)) (node (lf 3391803) (lf 792716001547780118) (lf 3391803) (lf 3391803))) (node (node (lf 118208171532435) (lf 10200875032) (lf 118208171532435) (lf 118208171532435)) (node (lf 1564827) (lf 900819985864507436) (lf 1564827) (lf 1564827)) (node (lf 1892515) (lf 747687708499165220) (lf 1892515) (lf 1892515)) (node (lf 3482023) (lf 15838658668) (lf 3482023) (lf 3482023)))) (node (node (node (lf 13355786375) (lf 107214597963816) (lf 13355786375) (lf 13355786375)) (node (lf 88859811120682653817520134) (lf 819740897712635932) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1035945575462789314) (lf 116560312827956) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7315529777) (lf 16845275240) (lf 7315529777) (lf 7315529777))) (node (node (lf 17043571204103) (lf 14227767363) (lf 17043571204103) (lf 17043571204103)) (node (lf 97318524477583) (lf 1008893184392396830) (lf 97318524477583) (lf 97318524477583)) (node (lf 53331750395977) (lf 139652339056726) (lf 53331750395977) (lf 53331750395977)) (node (lf 3408145) (lf 6125057699778824273932) (lf 3408145) (lf 3408145))) (node (node (lf 15944596496389) (lf 7379508356586416799760) (lf 15944596496389) (lf 15944596496389)) (node (lf 103366241173668) (lf 900819985864507432) (lf 103366241173668) (lf 103366241173668)) (node (lf 1827037) (lf 882790749048438804) (lf 1827037) (lf 1827037)) (node (lf 3342661) (lf 129753378816036) (lf 3342661) (lf 3342661))) (node (node (lf 31337759285257) (lf 95667712540696) (lf 31337759285257) (lf 31337759285257)) (node (lf 4094009373) (lf 1144024264971190316) (lf 4094009373) (lf 4094009373)) (node (lf 15906676933) (lf 1130511269750145062) (lf 15906676933) (lf 15906676933)) (node (lf 3359103) (lf 792724797640802342) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1138823) (lf 13087408144) (lf 936856480001851448) (lf 1138823)) (node (lf 1279055281468424212) (lf 105563317338136) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 12953575583) (lf 8264952088618760306734) (lf 12953575583) (lf 12953575583)) (node (lf 13282128667113555558440) (lf 1071953478740197424) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 110510650499207) (lf 1597484) (lf 110510650499207) (lf 110510650499207)) (node (lf 26940786647049) (lf 7527091322972686172188) (lf 26940786647049) (lf 26940786647049)) (node (lf 13490512069) (lf 9371864823832450269238) (lf 13490512069) (lf 13490512069)) (node (lf 13798732086116386258998) (lf 129751499767816) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 1187857) (lf 7084234350616960499728) (lf 1187857) (lf 1187857)) (node (lf 4362477615) (lf 7527136360068471586846) (lf 4362477615) (lf 4362477615)) (node (lf 14295916691) (lf 936833943771676680) (lf 14295916691) (lf 14295916691)) (node (lf 3195173) (lf 738668411193950222) (lf 3195173) (lf 3195173))) (node (node (lf 117110136348821) (lf 123154966773776) (lf 117110136348821) (lf 117110136348821)) (node (lf 104465886920854) (lf 14227767336) (lf 104465886920854) (lf 104465886920854)) (node (lf 1008927826794610844) (lf 11006148635) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3490135) (lf 11812126768) (lf 3490135) (lf 3490135)))) (node (node (node (lf 4630618117) (lf 107212853018652) (lf 8781587036667273412678) (lf 4630618117)) (node (lf 303139) (lf 123155503644696) (lf 303139) (lf 303139)) (node (lf 106115624304816) (lf 7896125293534955274286) (lf 106115624304816) (lf 106115624304816)) (node (lf 7315497005) (lf 936856485035114564) (lf 7315497005) (lf 7315497005))) (node (node (lf 11476787339) (lf 1008905279020490804) (lf 11476787339) (lf 11476787339)) (node (lf 11745452171) (lf 116558702215196) (lf 11745452171) (lf 11745452171)) (node (lf 44535388921925) (lf 8265060184905422045248) (lf 44535388921925) (lf 44535388921925)) (node (lf 2089185) (lf 936823494652919816) (lf 2089185) (lf 2089185))) (node (node (lf 114908697059469) (lf 7822131135164449013776) (lf 114908697059469) (lf 114908697059469)) (node (lf 105564995960976) (lf 8265105202209998159902) (lf 105564995960976) (lf 105564995960976)) (node (lf 65426781003799) (lf 792718755963994124) (lf 65426781003799) (lf 65426781003799)) (node (lf 3457325) (lf 96767089967126) (lf 3457325) (lf 3457325))) (node (node (lf 47832447049751) (lf 6420178589958019465240) (lf 47832447049751) (lf 47832447049751)) (node (lf 516147) (lf 1008901980485435436) (lf 516147) (lf 516147)) (node (lf 1843409) (lf 16846028880) (lf 1843409) (lf 1843409)) (node (lf 3228003) (lf 13288505414) (lf 3228003) (lf 3228003)))) (node (node (node (lf 1543577607) (lf 900806791725080606) (lf 1543577607) (lf 1543577607)) (node (lf 125906229436549) (lf 9371657643955939688476) (lf 125906229436549) (lf 125906229436549)) (node (lf 112713432342661) (lf 7527136372163099492404) (lf 112713432342661) (lf 112713432342661)) (node (lf 1144045712696983726) (lf 138001997791302) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 86321394720901) (lf 13423370312) (lf 86321394720901) (lf 86321394720901)) (node (lf 61026184060967) (lf 963857187447570462) (lf 61026184060967) (lf 61026184060967)) (node (lf 130306155323589) (lf 117661435084876) (lf 130306155323589) (lf 130306155323589)) (node (lf 3449251) (lf 1062924286098735112) (lf 3449251) (lf 3449251))) (node (node (lf 82814444134824463330082835) (lf 864770297587662864) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 64324987412501) (lf 900815587817930792) (lf 64324987412501) (lf 64324987412501)) (node (lf 14430052505) (lf 882790748645785614) (lf 14430052505) (lf 14430052505)) (node (lf 3375425) (lf 7674728322658879438870) (lf 3375425) (lf 3375425))) (node (node (lf 118209782210711) (lf 819738698689380376) (lf 118209782210711) (lf 118209782210711)) (node (lf 2056371) (lf 963870381587218476) (lf 2056371) (lf 2056371)) (node (lf 8929278100447367282850) (lf 137999715598372) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3309943) (lf 747687705076613156) (lf 3309943) (lf 3309943)))) (node (node (node (lf 11208417415) (lf 112163272884264) (lf 11208417415) (lf 11208417415)) (node (lf 819750800901554310) (lf 954848888547016732) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1035945575395639430) (lf 9371900851529957670964) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1657385142991847472) (lf 138004682145902) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 81604190059559036492267526) (lf 15033172035) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 131403384971431) (lf 7379481342685233922078) (lf 131403384971431) (lf 131403384971431)) (node (lf 5436448785) (lf 9371954912317672259668) (lf 5436448785) (lf 5436448785)) (node (lf 3358995) (lf 7674584201973245181964) (lf 3358995) (lf 3358995))) (node (node (lf 29139004465157) (lf 7084369458605781860368) (lf 29139004465157) (lf 29139004465157)) (node (lf 103366241058964) (lf 1144014369366392872) (lf 103366241058964) (lf 103366241058964)) (node (lf 1810587) (lf 1130517865612050452) (lf 1810587) (lf 1810587)) (node (lf 3293511) (lf 96768163708966) (lf 3293511) (lf 3293511))) (node (node (lf 1261038683667218440) (lf 9371729699350954491928) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 12953559197) (lf 1008918473160097836) (lf 12953559197) (lf 12953559197)) (node (lf 1892455) (lf 1130517866820010022) (lf 1892455) (lf 1892455)) (node (lf 3473791) (lf 1062940778772758566) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 1204363) (lf 1008913528579162128) (lf 1062963868517138488) (lf 1204363)) (node (lf 990895282651873428) (lf 9371810764144247308312) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 17114325175) (lf 100067235512366) (lf 17114325175) (lf 17114325175)) (node (lf 15906726059) (lf 138001863180344) (lf 15906726059) (lf 15906726059))) (node (node (lf 684626317392527492) (lf 123151745122339) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 57727112224777) (lf 8264961085922410414108) (lf 57727112224777) (lf 57727112224777)) (node (lf 13490512009) (lf 139650191573046) (lf 13490512009) (lf 13490512009)) (node (lf 2056427) (lf 738665112659066888) (lf 2056427) (lf 2056427))) (node (node (lf 26939175854089) (lf 8264825971336519286800) (lf 26939175854089) (lf 26939175854089)) (node (lf 3288703017) (lf 109961766567966) (lf 3288703017) (lf 3288703017)) (node (lf 1744981) (lf 1130533257969762312) (lf 1744981) (lf 1744981)) (node (lf 3162407) (lf 96766955749396) (lf 3162407) (lf 3162407))) (node (node (lf 7822230220957885309074) (lf 9371954874934276915216) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 35737953558569) (lf 1008922871206674472) (lf 35737953558569) (lf 35737953558569)) (node (lf 17114587295) (lf 16845684774) (lf 17114587295) (lf 17114587295)) (node (lf 3490139) (lf 852024) (lf 3490139) (lf 3490139)))) (node (node (node (lf 9463472261) (lf 878307490923020316) (lf 1062963868517335120) (lf 9463472261)) (node (lf 1351843) (lf 9371900836136794882072) (lf 1351843) (lf 1351843)) (node (lf 680003) (lf 117659421818926) (lf 680003) (lf 680003)) (node (lf 15906717900) (lf 1130533261996294212) (lf 15906717900) (lf 15906717900))) (node (node (lf 15944059559947) (lf 12214255651) (lf 15944059559947) (lf 15944059559947)) (node (lf 59926403964941) (lf 7896161312436369653788) (lf 59926403964941) (lf 59926403964941)) (node (lf 44535388872717) (lf 139650862661696) (lf 44535388872717) (lf 44535388872717)) (node (lf 17047486656) (lf 7305793433487435923464) (lf 17047486656) (lf 17047486656))) (node (node (lf 97316510998665) (lf 783705503087001616) (lf 97316510998665) (lf 97316510998665)) (node (lf 3691405331) (lf 98959536521256) (lf 3691405331) (lf 3691405331)) (node (lf 1540295949585891350) (lf 85221547245580) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 3424565) (lf 114359276273686) (lf 3424565) (lf 3424565))) (node (node (lf 100615582834835) (lf 7526983234382605828120) (lf 100615582834835) (lf 100615582834835)) (node (lf 11584834534455200006170) (lf 900818886352863276) (lf 11584834534455200006170) (lf 11584834534455200006170)) (node (lf 1892581) (lf 15838961772) (lf 1892581) (lf 1892581)) (node (lf 3178857) (lf 130855843250256) (lf 3178857) (lf 3178857)))) (node (node (node (lf 2617368583) (lf 954849988058832926) (lf 2617368583) (lf 2617368583)) (node (lf 1026919682161262724) (lf 918820090991149084) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8412634141899923931268) (lf 9371810779537410097204) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449976937) (lf 138002668781648) (lf 7449976937) (lf 7449976937))) (node (node (lf 702640716170477700) (lf 954875276826345539) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 91277957943850287122169894) (lf 810734797835304990) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 130305886822541) (lf 8265096220299510841420) (lf 130305886822541) (lf 130305886822541)) (node (lf 3178761) (lf 6051171644292049518604) (lf 3178761) (lf 3178761))) (node (node (lf 12013723795) (lf 1008885487811002384) (lf 12013723795) (lf 12013723795)) (node (lf 64324987297813) (lf 1144009971319816232) (lf 64324987297813) (lf 64324987297813)) (node (lf 1745097) (lf 1071941932995690510) (lf 1745097) (lf 1745097)) (node (lf 3506497) (lf 936831192845123606) (lf 3506497) (lf 3506497))) (node (node (lf 7896026205551489900690) (lf 954846689523761176) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1548349) (lf 918839882200645676) (lf 1548349) (lf 1548349)) (node (lf 7047258181) (lf 90170356203556) (lf 7047258181) (lf 7047258181)) (node (lf 3219847) (lf 8781442902787499622436) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13745036271623) (lf 116561319460904) (lf 13745036271623) (lf 13745036271623)) (node (lf 8486322024707295297670) (lf 6641611578635998052380) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 40136939708425) (lf 7527136373262611120182) (lf 40136939708425) (lf 40136939708425)) (node (lf 137455262646450) (lf 6124994647185017716744) (lf 137455262646450) (lf 137455262646450))) (node (node (lf 96216999387275) (lf 1008922871206674499) (lf 96216999387275) (lf 96216999387275)) (node (lf 8781505959783715651750) (lf 9371729702649489375262) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6510223377) (lf 1130485978969063432) (lf 6510223377) (lf 6510223377)) (node (lf 3424537) (lf 91268994875406) (lf 3424537) (lf 3424537))) (node (node (lf 86321931657363) (lf 8264961079325340647440) (lf 86321931657363) (lf 86321931657363)) (node (lf 65424767508503) (lf 1008911876090232872) (lf 65424767508503) (lf 65424767508503)) (node (lf 1826971) (lf 1130534358286712852) (lf 1826971) (lf 1826971)) (node (lf 3342667) (lf 114360350015526) (lf 3342667) (lf 3342667))) (node (node (lf 10268893321) (lf 98966247473176) (lf 10268893321) (lf 10268893321)) (node (lf 4362592311) (lf 15033172012) (lf 4362592311) (lf 4362592311)) (node (lf 7047274535) (lf 1071947981182058534) (lf 7047274535) (lf 7047274535)) (node (lf 878285499884830736) (lf 1062946276330897456) (lf 878285499884830736) (lf 878285499884830736))))) (node (node (node (node (lf 7158066364012550996100) (lf 900827138058944536) (lf 8781541999571487998020) (lf 7158066364012550996100)) (node (lf 1288063580369010710) (lf 8265042148516679974936) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 1581121) (lf 7527136368864564609070) (lf 1581121) (lf 1581121)) (node (lf 1941613) (lf 10402725944) (lf 1941613) (lf 1941613))) (node (node (lf 900803498022609030) (lf 918829992434565166) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 57728185999369) (lf 8265006121918684200988) (lf 57728185999369) (lf 57728185999369)) (node (lf 14027399305) (lf 8265105215404137693238) (lf 14027399305) (lf 14027399305)) (node (lf 2089087) (lf 747672311913824264) (lf 2089087) (lf 2089087))) (node (node (lf 44531361882121) (lf 6641530507245635469328) (lf 44531361882121) (lf 44531361882121)) (node (lf 35737416572945) (lf 7896125284738862252062) (lf 35737416572945) (lf 35737416572945)) (node (lf 1531270608053633044) (lf 137997837058056) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3326247) (lf 114359142055956) (lf 3326247) (lf 3326247))) (node (node (lf 1237015) (lf 6641530511643681980440) (lf 1237015) (lf 1237015)) (node (lf 35737953542169) (lf 810743593928343596) (lf 35737953542169) (lf 35737953542169)) (node (lf 23623114832) (lf 2056248) (lf 23623114832) (lf 23623114832)) (node (lf 3408225) (lf 108864805060676) (lf 3408225) (lf 3408225)))) (node (node (node (lf 10000375941) (lf 13087506460) (lf 1071986461069115496) (lf 10000375941)) (node (lf 1351717) (lf 711654505984540700) (lf 1351717) (lf 1351717)) (node (lf 1728707) (lf 8265096203806836424750) (lf 1728707) (lf 1728707)) (node (lf 8523735147) (lf 138001863573572) (lf 8523735147) (lf 8523735147))) (node (node (lf 42333143965709) (lf 963877534855512118) (lf 42333143965709) (lf 42333143965709)) (node (lf 59926403915789) (lf 9371909845535072895004) (lf 59926403915789) (lf 59926403915789)) (node (lf 12248998395249496195084) (lf 8265105220901695832128) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 3219847) (lf 882780301674709000) (lf 3219847) (lf 3219847))) (node (node (lf 792713258540826760) (lf 918813493921382416) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 12148170899) (lf 112155286667304) (lf 12148170899) (lf 12148170899)) (node (lf 14967038103) (lf 137998105477132) (lf 14967038103) (lf 14967038103)) (node (lf 3178809) (lf 10067296278) (lf 3178809) (lf 3178809))) (node (node (lf 118208171548823) (lf 83565836828696) (lf 118208171548823) (lf 118208171548823)) (node (lf 1548443) (lf 963869282075574316) (lf 1548443) (lf 1548443)) (node (lf 1876131) (lf 16846274670) (lf 1876131) (lf 1876131)) (node (lf 3285391) (lf 15972810856) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4765048839) (lf 13086588968) (lf 4765048839) (lf 4765048839)) (node (lf 30239724199943) (lf 1008892084880736284) (lf 30239724199943) (lf 30239724199943)) (node (lf 12027736542807803314182) (lf 112162266251316) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 7449944113) (lf 138002668879952) (lf 7449944113) (lf 7449944113))) (node (node (lf 918820095354028164) (lf 1008918477656555596) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 97318524510375) (lf 918821190502809630) (lf 97318524510375) (lf 97318524510375)) (node (lf 8707854109071898132620) (lf 117661971955796) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 3178765) (lf 114358605185036) (lf 3178765) (lf 3178765))) (node (node (lf 15944596496403) (lf 7084333429808762830864) (lf 15944596496403) (lf 15944596496403)) (node (lf 93091568025198314593222676) (lf 918833285130780712) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1646745) (lf 10403086356) (lf 1646745) (lf 1646745)) (node (lf 3195205) (lf 107763145932836) (lf 3195205) (lf 3195205))) (node (node (lf 1253401) (lf 6641611576436974796824) (lf 1253401) (lf 1253401)) (node (lf 532541) (lf 1008911876090232876) (lf 532541) (lf 532541)) (node (lf 7315693605) (lf 792724804284579878) (lf 7315693605) (lf 7315693605)) (node (lf 3441021) (lf 7305793448880598712356) (lf 3441021) (lf 3441021)))) (node (node (node (lf 40134926016521) (lf 139651063988264) (lf 40134926016521) (lf 40134926016521)) (node (lf 57727112241189) (lf 9371729701549977747484) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729796874309) (lf 9371810780636921724982) (lf 57729796874309) (lf 57729796874309)) (node (lf 7852433461) (lf 90169080578056) (lf 7852433461) (lf 7852433461))) (node (node (lf 96217938911371) (lf 1144037459110920227) (lf 96217938911371) (lf 96217938911371)) (node (lf 26941189365801) (lf 8264952079822667284510) (lf 26941189365801) (lf 26941189365801)) (node (lf 123159329734856) (lf 1130494775062216712) (lf 123159329734856) (lf 123159329734856)) (node (lf 3473693) (lf 9530310670) (lf 3473693) (lf 3473693))) (node (node (lf 117110136283283) (lf 9371810759746200797200) (lf 117110136283283) (lf 117110136283283)) (node (lf 93696104730989123407855654) (lf 954873077803057192) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 2056395) (lf 738675561106538518) (lf 2056395) (lf 2056395)) (node (lf 3490125) (lf 11811618864) (lf 3490125) (lf 3490125))) (node (node (lf 253979) (lf 7084369463003828371480) (lf 253979) (lf 253979)) (node (lf 4228309039) (lf 1144030862041055276) (lf 4228309039) (lf 4228309039)) (node (lf 7986798663) (lf 882802294390292528) (lf 7986798663) (lf 7986798663)) (node (lf 107212047712272) (lf 882802290967740464) (lf 107212047712272) (lf 107212047712272)))))) (node (node (node (node (node (lf 1138821) (lf 819734301515366416) (lf 1062946276331290672) (lf 1138821)) (node (lf 1269899) (lf 8264961083723387158552) (lf 1269899) (lf 1269899)) (node (lf 8523341855) (lf 7084360467899201519662) (lf 8523341855) (lf 8523341855)) (node (lf 15503777959) (lf 96767425970224) (lf 15503777959) (lf 15503777959))) (node (node (lf 79791760605869320014209030) (lf 112155286855724) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 57728185999399) (lf 8264952078723155656732) (lf 57728185999399) (lf 57728185999399)) (node (lf 99135754491495030974873608) (lf 7822338321638029361206) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 69826975031351) (lf 108860778528776) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 783713206245908618) (lf 6420151563962208682000) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 26941189333009) (lf 7896026205547059920926) (lf 26941189333009) (lf 26941189333009)) (node (lf 5839167571) (lf 1130511267736879112) (lf 5839167571) (lf 5839167571)) (node (lf 3440927) (lf 738668407972724750) (lf 3440927) (lf 3440927))) (node (node (lf 117110136316053) (lf 8265060158517142978576) (lf 117110136316053) (lf 117110136316053)) (node (lf 104465887019174) (lf 954875276826345512) (lf 104465887019174) (lf 104465887019174)) (node (lf 14832804045) (lf 85222218334230) (lf 14832804045) (lf 14832804045)) (node (lf 3359063) (lf 129754184122416) (lf 3359063) (lf 3359063)))) (node (node (node (lf 4630585349) (lf 1143997876691820568) (lf 1071964470836527172) (lf 4630585349)) (node (lf 999903581552459926) (lf 9371864807339775852568) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1441187619047669808) (lf 9371846805035894243374) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 892973) (lf 16845291576) (lf 892973) (lf 892973))) (node (node (lf 9597722763) (lf 12080144436) (lf 9597722763) (lf 9597722763)) (node (lf 7181017131) (lf 7896125283639350624284) (lf 7181017131) (lf 7181017131)) (node (lf 13758980235) (lf 112163071557696) (lf 13758980235) (lf 13758980235)) (node (lf 17114718431) (lf 792708308187611144) (lf 17114718431) (lf 17114718431))) (node (node (lf 10035389090457605734408) (lf 7084261372214724771856) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 12886352046) (lf 139648580960286) (lf 12886352046) (lf 12886352046)) (node (lf 14295802005) (lf 10403020812) (lf 14295802005) (lf 14295802005)) (node (lf 3375405) (lf 936830091722686484) (lf 3375405) (lf 3375405))) (node (node (lf 47830836371475) (lf 8264843990133075312664) (lf 47830836371475) (lf 47830836371475)) (node (lf 516157) (lf 11677319212) (lf 516157) (lf 516157)) (node (lf 15101321425) (lf 13288824902) (lf 15101321425) (lf 15101321425)) (node (lf 3539297) (lf 114362497499206) (lf 3539297) (lf 3539297)))) (node (node (node (lf 13221798021) (lf 810734798842003486) (lf 13221798021) (lf 13221798021)) (node (lf 88255274414894044227608610) (lf 7526983236581629083676) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 97926681115943859833552900) (lf 100067638165556) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 140203773485231) (lf 1130533262130511942) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 86321394720907) (lf 954870336271843392) (lf 86321394720907) (lf 86321394720907)) (node (lf 90673421238059478307602444) (lf 864777994169024542) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 112713566560397) (lf 139651399532616) (lf 112713566560397) (lf 112713566560397)) (node (lf 3326211) (lf 8707800026287440527368) (lf 3326211) (lf 3326211))) (node (node (lf 936845489248239752) (lf 783705503087034384) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 1482805) (lf 810743593928343592) (lf 1482805) (lf 1482805)) (node (lf 1761493) (lf 738675560569667598) (lf 1761493) (lf 1761493)) (node (lf 3506491) (lf 8707655918795945803798) (lf 3506491) (lf 3506491))) (node (node (lf 118209782145171) (lf 1008889885857480728) (lf 118209782145171) (lf 118209782145171)) (node (lf 2056383) (lf 918834384642424876) (lf 2056383) (lf 2056383)) (node (lf 1990891) (lf 792723704772952100) (lf 1990891) (lf 1990891)) (node (lf 3178869) (lf 15972876398) (lf 3178869) (lf 3178869)))) (node (node (node (lf 10134610055) (lf 109962102112296) (lf 10134610055) (lf 10134610055)) (node (lf 88859811120685952352403462) (lf 864776894657429532) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 963880284776317062) (lf 117659824472116) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7047094321) (lf 10402840680) (lf 7047094321) (lf 7047094321))) (node (node (lf 25840603766799) (lf 14228676692) (lf 25840603766799) (lf 25840603766799)) (node (lf 131403519221927) (lf 1144001175226777630) (lf 131403519221927) (lf 131403519221927)) (node (lf 5436448841) (lf 139653010145376) (lf 5436448841) (lf 5436448841)) (node (lf 3457297) (lf 738667308461096972) (lf 3457297) (lf 3457297))) (node (node (lf 29139004497941) (lf 98965710602256) (lf 29139004497941) (lf 29139004497941)) (node (lf 103366241173652) (lf 12214255656) (lf 103366241173652) (lf 103366241173652)) (node (lf 1810643) (lf 891797948303196180) (lf 1810643) (lf 1810643)) (node (lf 3162439) (lf 130852890460196) (lf 3162439) (lf 3162439))) (node (node (lf 10330428896601853558792) (lf 7822203197156533583896) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 499757) (lf 13690830892) (lf 499757) (lf 499757)) (node (lf 15906676901) (lf 891803996086911014) (lf 15906676901) (lf 15906676901)) (node (lf 3383707) (lf 792724800862027814) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1204359) (lf 954842291477438480) (lf 107759119401016) (lf 1204359)) (node (lf 1279055281468424204) (lf 7822284261949826400280) (lf 1279055281468424204) (lf 1279055281468424204)) (node (lf 17114341567) (lf 9371756733043346669614) (lf 17114341567) (lf 17114341567)) (node (lf 7449976939) (lf 1130534360165761072) (lf 7449976939) (lf 7449976939))) (node (node (lf 84122371432581) (lf 116553870049315) (lf 84122371432581) (lf 84122371432581)) (node (lf 57727649128485) (lf 100066027552796) (lf 57727649128485) (lf 57727649128485)) (node (lf 110514274869385) (lf 116560447045686) (lf 110514274869385) (lf 110514274869385)) (node (lf 13798732086115580952630) (lf 9127772168) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 9346855575561) (lf 7526956208386795044880) (lf 9346855575561) (lf 9346855575561)) (node (lf 3288719377) (lf 105563719991326) (lf 3288719377) (lf 3288719377)) (node (lf 16309215443) (lf 1130517864806744072) (lf 16309215443) (lf 16309215443)) (node (lf 3227941) (lf 792711603501269006) (lf 3227941) (lf 3227941))) (node (node (lf 117110136283269) (lf 139647641436176) (lf 117110136283269) (lf 117110136283269)) (node (lf 35737953558581) (lf 14362001448) (lf 35737953558581) (lf 35737953558581)) (node (lf 15101321375) (lf 11007123492) (lf 15101321375) (lf 15101321375)) (node (lf 3359067) (lf 13153894456) (lf 3359067) (lf 3359067)))) (node (node (node (lf 2483200005) (lf 107212853051420) (lf 936857582063714374) (lf 2483200005)) (node (lf 319523) (lf 139648178307096) (lf 319523) (lf 319523)) (node (lf 565315) (lf 8265060175009817395246) (lf 565315) (lf 565315)) (node (lf 130307833233612) (lf 1130517868833275972) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 13624270987) (lf 1008913530995081268) (lf 13624270987) (lf 13624270987)) (node (lf 15772016811) (lf 117658213859356) (lf 15772016811) (lf 15772016811)) (node (lf 44535388921869) (lf 116561118134336) (lf 44535388921869) (lf 44535388921869)) (node (lf 2089153) (lf 74773770469384) (lf 2089153) (lf 2089153))) (node (node (lf 97316511015049) (lf 8264852992934283558928) (lf 97316511015049) (lf 97316511015049)) (node (lf 12886352016) (lf 9371909846634584522782) (lf 12886352016) (lf 12886352016)) (node (lf 65426780905495) (lf 882790748511567884) (lf 65426780905495) (lf 65426780905495)) (node (lf 3359023) (lf 10066788374) (lf 3359023) (lf 3359023))) (node (node (lf 47832446984199) (lf 6641539518842936737816) (lf 47832446984199) (lf 47832446984199)) (node (lf 516139) (lf 1144009971319816236) (lf 516139) (lf 516139)) (node (lf 843877) (lf 1269864) (lf 843877) (lf 843877)) (node (lf 3260771) (lf 13288521798) (lf 3260771) (lf 3260771)))) (node (node (node (lf 2617319431) (lf 918821190502998046) (lf 2617319431) (lf 2617319431)) (node (lf 98967120789636) (lf 85764860084252) (lf 98967120789636) (lf 98967120789636)) (node (lf 117111747289221) (lf 105565196386356) (lf 117111747289221) (lf 117111747289221)) (node (lf 131407344877742) (lf 108862053990470) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 112709673787525) (lf 954873077803057219) (lf 112709673787525) (lf 112709673787525)) (node (lf 61026184060943) (lf 1008893184392364062) (lf 61026184060943) (lf 61026184060943)) (node (lf 114912724033677) (lf 123158993305676) (lf 114912724033677) (lf 114912724033677)) (node (lf 3482023) (lf 1071931485487693832) (lf 3482023) (lf 3482023))) (node (node (lf 10134659219) (lf 918813493921415184) (lf 10134659219) (lf 10134659219)) (node (lf 31339638464533) (lf 11677319208) (lf 31339638464533) (lf 31339638464533)) (node (lf 1761433) (lf 891797947900542990) (lf 1761433) (lf 1761433)) (node (lf 3408193) (lf 882787997316579350) (lf 3408193) (lf 3408193))) (node (node (lf 118209782145159) (lf 864774695634173976) (lf 118209782145159) (lf 118209782145159)) (node (lf 1400987) (lf 1008906378532012076) (lf 1400987) (lf 1400987)) (node (lf 1876069) (lf 882795697320525860) (lf 1876069) (lf 1876069)) (node (lf 3342711) (lf 8707610890496253411364) (lf 3342711) (lf 3342711)))) (node (node (node (lf 13355901063) (lf 1335336) (lf 13355901063) (lf 13355901063)) (node (lf 1035927981531652258) (lf 963856087935975452) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1646665) (lf 8265105214304626065460) (lf 1646665) (lf 1646665)) (node (lf 1657384043480219696) (lf 138004682162286) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 9961376916589078724614) (lf 15033983072) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 131403384971407) (lf 95668115193886) (lf 131403384971407) (lf 131403384971407)) (node (lf 6510223433) (lf 698134917183275016) (lf 6510223433) (lf 6510223433)) (node (lf 3277077) (lf 738667311682322444) (lf 3277077) (lf 3277077))) (node (node (lf 46731190509573) (lf 7527091316375616405520) (lf 46731190509573) (lf 46731190509573)) (node (lf 1499191) (lf 900825483422728232) (lf 1499191) (lf 1499191)) (node (lf 1827027) (lf 85222084116500) (lf 1827027) (lf 1827027)) (node (lf 3342663) (lf 11140530214) (lf 3342663) (lf 3342663))) (node (node (lf 1261038683667202056) (lf 6715425574329711493144) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 12685058205) (lf 1144026463994478636) (lf 12685058205) (lf 12685058205)) (node (lf 7449944167) (lf 91269867831334) (lf 7449944167) (lf 7449944167)) (node (lf 3506559) (lf 1062940778773151782) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 1597579) (lf 878287699444989976) (lf 129749620686904) (lf 1597579)) (node (lf 990895282651873420) (lf 109961363914776) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12819226783) (lf 7822239238048180518958) (lf 12819226783) (lf 12819226783)) (node (lf 16040943819) (lf 108862053597240) (lf 16040943819) (lf 16040943819))) (node (node (lf 7379382255801213173892) (lf 123156241842220) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 31339370061833) (lf 9371765730346996776988) (lf 31339370061833) (lf 31339370061833)) (node (lf 14027399365) (lf 7896161326730020814902) (lf 14027399365) (lf 14027399365)) (node (lf 208914994790460) (lf 8707601867903835865096) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 44531361898505) (lf 9371630615761105649680) (lf 44531361898505) (lf 44531361898505)) (node (lf 35737416605713) (lf 9371846796239801221150) (lf 35737416605713) (lf 35737416605713)) (node (lf 64327135158293) (lf 1071941932593037320) (lf 64327135158293) (lf 64327135158293)) (node (lf 3211559) (lf 9932570644) (lf 3211559) (lf 3211559))) (node (node (lf 7822230218758660702340) (lf 702645107438092312) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 35737953558553) (lf 1008923970718318632) (lf 35737953558553) (lf 35737953558553)) (node (lf 1144037465621446814) (lf 11812429872) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3539291) (lf 15838576696) (lf 3539291) (lf 3539291)))) (node (node (node (lf 10000343173) (lf 900827138327379996) (lf 1071971067906293840) (lf 10000343173)) (node (lf 1368227) (lf 8265105198911463276568) (lf 1368227) (lf 1368227)) (node (lf 1614019) (lf 123156980039726) (lf 1614019) (lf 1614019)) (node (lf 130307833233612) (lf 1071964473856475204) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 24740152582155) (lf 12214362166) (lf 24740152582155) (lf 24740152582155)) (node (lf 26941055082509) (lf 8265096193911231774748) (lf 26941055082509) (lf 26941055082509)) (node (lf 59928820162573) (lf 7896161332227578953792) (lf 59928820162573) (lf 59928820162573)) (node (lf 3162371) (lf 7674728314962298044424) (lf 3162371) (lf 3162371))) (node (node (lf 114908697043081) (lf 819734300642836496) (lf 114908697043081) (lf 114908697043081)) (node (lf 7717969971) (lf 100059182366760) (lf 7717969971) (lf 7717969971)) (node (lf 14430134471) (lf 137998105378828) (lf 14430134471) (lf 14430134471)) (node (lf 3522869) (lf 10067181590) (lf 3522869) (lf 3522869))) (node (node (lf 118207768879251) (lf 86871619387416) (lf 118207768879251) (lf 118207768879251)) (node (lf 1564861) (lf 918833285130780716) (lf 1564861) (lf 1564861)) (node (lf 1925349) (lf 16846258284) (lf 1925349) (lf 1925349)) (node (lf 3211625) (lf 13959594064) (lf 3211625) (lf 3211625)))) (node (node (node (lf 4764852231) (lf 963857187447791646) (lf 4764852231) (lf 4764852231)) (node (lf 1026919682161262724) (lf 10469310492) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8412670170696942895236) (lf 109963242962996) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7449976913) (lf 1130533262801600592) (lf 7449976913) (lf 7449976913))) (node (node (lf 7526974222789667537028) (lf 954875284275494988) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 91277957880799342247591950) (lf 819741997224263710) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 8707854109071898132676) (lf 9371900864724097204300) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 3211529) (lf 90169349013516) (lf 3211529) (lf 3211529))) (node (node (lf 14161207443) (lf 1143993478645383184) (lf 14161207443) (lf 14161207443)) (node (lf 93089501971846011145191444) (lf 819754091852234792) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1745049) (lf 1130534357884059662) (lf 1745049) (lf 1745049)) (node (lf 3522881) (lf 91270471270436) (lf 3522881) (lf 3522881))) (node (node (lf 7896026202252887867526) (lf 963853888912719896) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4362575925) (lf 12885426220) (lf 4362575925) (lf 4362575925)) (node (lf 7047258149) (lf 1071946881670430756) (lf 7047258149) (lf 7047258149)) (node (lf 3375485) (lf 882795691481956388) (lf 3375485) (lf 3375485)))) (node (node (node (lf 13745036271621) (lf 117660831105064) (lf 13745036271621) (lf 13745036271621)) (node (lf 26940786663461) (lf 6715398554930970476572) (lf 26940786663461) (lf 26940786663461)) (node (lf 57729796874311) (lf 105565330604086) (lf 57729796874311) (lf 57729796874311)) (node (lf 7852679221) (lf 7231799291609604079624) (lf 7852679221) (lf 7852679221))) (node (node (lf 87420906365063) (lf 1008922877850550356) (lf 87420906365063) (lf 87420906365063)) (node (lf 8781505959783715651726) (lf 7527082316872943042590) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 114912724066449) (lf 10402988040) (lf 114912724066449) (lf 114912724066449)) (node (lf 3375389) (lf 96766553096206) (lf 3375389) (lf 3375389))) (node (node (lf 99516071190675) (lf 7527136352371890192400) (lf 99516071190675) (lf 99516071190675)) (node (lf 65424633258007) (lf 1144019866924613672) (lf 65424633258007) (lf 65424633258007)) (node (lf 1728715) (lf 137998642348052) (lf 1728715) (lf 1728715)) (node (lf 3375437) (lf 11140923430) (lf 3375437) (lf 3375437))) (node (node (lf 10268876937) (lf 7896017195049270280216) (lf 10268876937) (lf 10268876937)) (node (lf 4362592303) (lf 17046683692) (lf 4362592303) (lf 4362592303)) (node (lf 7986864231) (lf 1130534359494672422) (lf 7986864231) (lf 7986864231)) (node (lf 711647910458277904) (lf 1071953475719856176) (lf 711647910458277904) (lf 711647910458277904))))) (node (node (node (node (lf 1089541) (lf 918841536568459288) (lf 891820486278299716) (lf 1089541)) (node (lf 1288063580369010702) (lf 9371846792941266337816) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 11806208975238779568176) (lf 105564793733166) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 893035) (lf 16845176888) (lf 893035) (lf 893035))) (node (node (lf 900803498022609028) (lf 918829986596020270) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 89462576903014139050622984) (lf 9371810766343270563868) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 936859236700815496) (lf 9371909859828724056118) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 210015244697710) (lf 8707610875103090622472) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 44533509398541) (lf 7822122127965194256400) (lf 44533509398541) (lf 44533509398541)) (node (lf 4362477609) (lf 8265060166213724373022) (lf 4362477609) (lf 4362477609)) (node (lf 1531287650685304852) (lf 698136016963354636) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 3457321) (lf 9932963860) (lf 3457321) (lf 3457321))) (node (node (lf 17044108140563) (lf 6715317487938654404632) (lf 17044108140563) (lf 17044108140563)) (node (lf 31339638497305) (lf 819750793317302316) (lf 31339638497305) (lf 31339638497305)) (node (lf 2883681) (lf 13153894427) (lf 2883681) (lf 2883681)) (node (lf 3440993) (lf 114362363281476) (lf 3440993) (lf 3440993)))) (node (node (node (lf 11074117765) (lf 1144000075715338268) (lf 11074117765) (lf 11074117765)) (node (lf 29140078370853) (lf 6420178592157042720796) (lf 29140078370853) (lf 29140078370853)) (node (lf 1613893) (lf 9371900848231422787630) (lf 1613893) (lf 1613893)) (node (lf 7449960495) (lf 138001863589956) (lf 7449960495) (lf 7449960495))) (node (node (lf 42334217707533) (lf 900827140743299136) (lf 42334217707533) (lf 42334217707533)) (node (lf 90671650296583557193433100) (lf 9371954881531346681884) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 12249124496039062568972) (lf 112163608428616) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 3227907) (lf 7674737322161552801800) (lf 3227907) (lf 3227907))) (node (node (lf 936828446616682632) (lf 9664004112) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 16308936883) (lf 360488) (lf 16308936883) (lf 16308936883)) (node (lf 14430036119) (lf 698139315632504846) (lf 14430036119) (lf 14430036119)) (node (lf 3211577) (lf 7231862349700968775702) (lf 3211577) (lf 3211577))) (node (node (lf 100615582834823) (lf 864774695634141208) (lf 100615582834823) (lf 100615582834823)) (node (lf 2056381) (lf 1008905279020367916) (lf 2056381) (lf 2056381)) (node (lf 1925351) (lf 2056308) (lf 1925351) (lf 1925351)) (node (lf 3375473) (lf 966760) (lf 3375473) (lf 3375473)))) (node (node (node (lf 9597689991) (lf 95668450738216) (lf 9597689991) (lf 9597689991)) (node (lf 56628540203047) (lf 1144000075715117084) (lf 56628540203047) (lf 56628540203047)) (node (lf 98531217821732469624815622) (lf 7896125296833490157620) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449747505) (lf 138004547862632) (lf 7449747505) (lf 7449747505))) (node (node (lf 918820095555379332) (lf 1008918473160097859) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 97318524510351) (lf 10603560990) (lf 97318524510351) (lf 97318524510351)) (node (lf 8707854107422429315212) (lf 123159530176596) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 3244301) (lf 9396092940) (lf 3244301) (lf 3244301))) (node (node (lf 29139004465171) (lf 95667175669776) (lf 29139004465171) (lf 29139004465171)) (node (lf 99517816152213) (lf 12080021544) (lf 99517816152213) (lf 99517816152213)) (node (lf 1008923978503880856) (lf 16845537300) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 3227973) (lf 108862657576996) (lf 3227973) (lf 3227973))) (node (node (lf 13745439023113) (lf 6715398552731947221016) (lf 13745439023113) (lf 13745439023113)) (node (lf 4094074925) (lf 1144019866924613676) (lf 4094074925) (lf 4094074925)) (node (lf 7852564549) (lf 1130500274633703462) (lf 7852564549) (lf 7852564549)) (node (lf 3473789) (lf 882795693897973796) (lf 3473789) (lf 3473789)))) (node (node (node (lf 40134926082057) (lf 95660598984739) (lf 40134926082057) (lf 40134926082057)) (node (lf 31339370061863) (lf 7379508363183486566428) (lf 31339370061863) (lf 31339370061863)) (node (lf 44535120437257) (lf 109963377180726) (lf 44535120437257) (lf 44535120437257)) (node (lf 13724904574675183108148) (lf 91268592222216) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 96217938911367) (lf 5756068777307456864272) (lf 96217938911367) (lf 96217938911367)) (node (lf 35737416622125) (lf 9371756724247253647390) (lf 35737416622125) (lf 35737416622125)) (node (lf 114912656949392) (lf 1130500272620437512) (lf 114912656949392) (lf 114912656949392)) (node (lf 3490077) (lf 129751902421006) (lf 3490077) (lf 3490077))) (node (node (lf 86321931657349) (lf 109960827043856) (lf 86321931657349) (lf 86321931657349)) (node (lf 93696104730989123407855638) (lf 963880277192015912) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1663131) (lf 792718756635082774) (lf 1663131) (lf 1663131)) (node (lf 3277139) (lf 107763951239216) (lf 3277139) (lf 3277139))) (node (node (lf 221203) (lf 7379517368183718068248) (lf 221203) (lf 221203)) (node (lf 4228309023) (lf 1008923970718318636) (lf 4228309023) (lf 4228309023)) (node (lf 7986798631) (lf 891809493645049904) (lf 7986798631) (lf 7986798631)) (node (lf 79167790276624) (lf 891809490222497840) (lf 79167790276624) (lf 79167790276624)))))))
set_option maxRecDepth 524288 in
private def p27856 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x115a8bac58904251bc63e986f0a2e70dc413247d5886e01043ea4089845e02228b8c5c30b8a00728b7c2c9020945b621883792292459c8abd1570ed91f5626a845489a7134c26385808f5717e422e47638faa1eac2d946c58d8a1d8a8b5c0a70256041288bc22f009e02262ff9116810f184c3194001810e00040445169885e009c222468f8c26193a346c6f90e090abe15783d28b631a3c2d8868ca2cf08bc300826484e708dc13951658596098a8b1c76d22ae098a8b0c41b22bf1654113515d8f721832234c37106a61cf4234515b8a4e064a8acc75d0ed1455e3cc871aa2ab15c426b51538ba2183229ec6db0e961dbc22e45398a7a14e42c051518c1a453e87787b4a29b0b3413150f78872123c87b50a780e2429a8a5c37908d13bb601280211dd945262fe852f08bd451e89780510f72021436cc7990db10e360fa806101350e2e1c583c10719451601a8129223d438611690e088d308bc23446e38f961b8a8a1c009000a07428a0c00503a511a62fa805904c9119621c846486db01ac234436986da0ee41b4513f87ba0f9c5d9513d806a02540ecc00d01b107560ec800f03a944ee89d913d1ec60a447ca513d852a0a747ad513b9d163a0c1498e7ca27308d401f824ea26f0fe486a49fd873e0e441cd89fca26b053c0c84639802a032c83346358c7216dc31a5133817e436c31682c522631f7c396c7c50e5944be2f9860ca25b0a8c16c42578bd2095a114c3bd076e163c11442758826105c13a512b88220e12894c14f03a5449e2da85b70c99449627a84ed199d44763488108a0c3418416c4729a23a1ca23b3c7b50fa61d9c22e4249845a00ac15e8248a247053c0cb5121814e041288fc0a701b1400680190050caa400287ac3b521ea1f5a88ec7db0fd141d610190750b01446e0bd911a8e930ed43ac874886ff0dfc3f5873b8fa21cea88dc5890851085e1008216a233081c10080d6a2030144880511786e6099288ac40b0859444e300845d88621172888c43100ba117a887c33b07a544360228192a21708dc30285cca213194436a510782ae14e4289510581061c3638687d50dad440e32887b4a20310c422e808321ff1d9c3e986d49a17120c23b8d0aa1fb13d449f4e259c4a0d3c6bb50fb8a361f743c2c7d10f0943e621b849b21ef00ec22b50f58fce1d0a3ecc3f708411b2e3ec86cb21e71e742cf50f187b6108a221c42f088543be3e98766a1db43b48778f7704ee3d8a877c28f05063d5a876cf591f0a09f47b650eb8ada15fc26c4b6586e62d92874c22d0491439e0308096a1cb0f8c34b50e3885e175423e84428e1f1b7c38750e1869e175c017824a8e7b0e9438ac7150fa61cf286fc14f0325037e113841b082e042206dc0db000e037a329c4130ca5435686a859ea1bb07f41ff81a10439355e1fb8d56a1b70f9c316869aa1b30f7486bc5a121ab1094869c7a30f4a1d52113c203044d066e3129058832b1b34383409f832a00240cd409d813e001404e46bd808a114a35dc0030d7a1aea868c0ab098a0362867c5a1219b1a8c865d04d0f351bd63e886f4a193106435550c78bae0922862c23704e11c4e21c8712a18708dc3038270a1830cec1c350bf808a065a6abc3dd08491cfe85b873e8d571a4435547418f7a1d02136c23704d9119e21c84668f9310dc11a804700391b1636287c89aab355c6aa8580a17b42dc3db50bb8bd2011c22a50b98f321d8a85bc7d50e19119e29f849108cd1c4e29f849108d505460a883d28d931b24389478d803a02c610380b085c70b8c16e83d28e071e3438150b58872119a859c43908d142c630190af8c0e0bd2853c439214d42868508702a15b18ec17b50ab8c26192a854c69104ea181435550a78c0e11a2852c23704e9428e0a781d0a1431f9c3cd509f831605ec00e42158b120852236c43908d9425e84b85a0a13b10e4303846ca12708048495091846e181c13a46df8f961b7a3b0c20121211cde0b987610ddf1ef437746d38da61cda3aec7d50eb91e1e3f38786a1371be43ce50998fb61ca284bd0570f3942563c3878d8fce1f5a3c5c7a50f191b36366878aa127162c848c3ed042d423e3ae87d50f6d423610182070205422e3f290898c2618c23dfc7bf0cd5421e39a87d10fb942162e085c70c951f962da85b70c951f0e82287e08f7f1f943f387be8d9f1b3c3e1508387ca41b2840d04d0fad41fe0698216a0fb08e411d83d2a0f709f47b5506587ea419283cd06b08451c863a786f98fb61be2374d06b08411b4636886e88d731ae439082aaa0ef03fc114507582ae089a839c43b087a1602838c5070a691f063e0866ea0df189c162506d8c4e1a6a106c1fb041941ae82b874ea0d30fbc0c08428a0cf085c10983ef032d4196199837e8ca7080c0dd82268ca31f4c38a41098ca216fc3294107820e003408450638fe210843abc6d30ead1ea635c87a90b65418635187ed0e631f14398505f85b21efc397c7e70e5d41760a7801ca0b7080c11450598cd61a6c3e0c7c120af1f6c3ec505583fa0c8c1fc8425043e414e3a690518fce1c0a827c7ef0e131e94384504d8fce1f92825c3eb0859412621290478fca1f9c3a650458da21bfa372c1fb0176083c09186f90fb61b9210ac20103060852214c2010429109e21483a7084d410e0fd83db041941060fe83f9043940fe1cb83f5084d) (q (ReplayFast.packedGroup 6 0x19448b782629dcf17548c28f128fa7053c8d691288ecf0bc43e946158be61d9a077c0ef1de502a630a80a89dcb167c391879c9dab053c85f4b1586760d8a3b7c159003903be3b780571ec203bc58a806308de3d6c24d8f631eba117414c865b1ece1f6c7ac40a981520ac23b7d1571ebd03be0778f611eb2199c7b1476b8966438a0a4c2c9065103be58a8f6122ae03bc7828f0d1e1646e424d8f0908de15740a446e3882a0f4a0a4c5d50dc63c4c76a81490f6a19443d280611de245cc78346e38eba1edc0a4d12f050e3c1a077d157162a3d8424d8f5708de3d7c0778f6322261dbc38e8fe11eb601540a491731e7d03be889876b0dc61dbc2188055045e01840fa87a51fbe3b9c07782871fae3b920a4c5d5050e18343db87b50eba3d04789806103ea1e9477240ef80c21e9477780a101de086c0e9912902923c9401486c6a3af1be482151d58776085a7a0c0550ca243bc8b991131e8146de02c9172a2af125458a51518c0611b28a4d0ef222511762f9845d0baa4542775c41b1dd3165482d4ee59dd63b9477491130baa43bc899c7b5225d3f5e02a80a10226444c8ab876b06de1b8c0ea821b01dd3b9e7ec8ee7236e3f5a7eec17d02b13cae2e9860c9e2700b48a44b159e263f748998b151e5547262ef8444962b285c66181a5034631fc8e48b14a3a7069422f51d18a4e115a8e7c2cb04c546fe8df80f09fc317d43008fe0a39b0fb421451cb881a088a8e4c4130445471e19e8158a38b018c04c51c3868205628e0c58b042546fe37186bea37b15dc26c51b7805a45242f99158a363018c3ed4f13a26607dc1b48c571e263d6a3c6c2250ade1e32789cf1306a63da28d7c58f0449465e0a5802901421aea8c6c06521691e36111822507820f0c2b881590f1945b62ca822aa2673d848b68065226545b67b090b52265459e25380b09ba737446e985809fbb459c030838d0012075c0e984131ec200ec01a8fdd1ec2416c2b2857109b232fc7ae84b51dad459e7b0838d007600d47ee808f12fe3f7e77981131dad3f7603090b51fbe3f8423e8fdca2cb015416585f504c5458e301846aa2af444c8ab9166a29312d48714fdf88ee11c47ef47e780ae1f9a8a3c5e508a944ce7b184771ebd431e063801c8fcf444c30082cb0fcd42a63f4907fa0ae420a83bc41320df163c82d50678b0a0fbc10b50658b0a084a3f3c76f0e3a098a3edc2e70fa7181486246ef8dde000a3e8c60708d51f2e23d91468f8b080483346e587ca1b923dec5f5232d17e62fc91628f770f9c89947b3846e42a23d8c3e720dd1ebe21b91b68f5b01a48d847a5806a46ba3d1c04b23191cf6027873c8f33013c8b2479780ba45b23cac43122911e4e11690c6843f07f410f47918b1641fa123c22d048d092e116824a841f07ec107420b83f6082a223c42f088d1e3e1c79064844307f4110421d83fa0872133c22f04cd117e218845e84c708bc1314759882e41da230c43108c11c063ac87008dd71d6437547258f4a1c923bec7a50f451d2e3d2877c8d8f1d2c36346db8e961b6a361c7990d851db63cc876c8ef71f143bd47718f8a1dc238fc7c50e3d1b9e3e286e68e6b1f4439a47238fb61c8a1dac7db07691de63ed87788c231f9c30847338fce1cca0a6c7e702991ce63f387388a131ef428443398f7a0ce2376c7cb0dd91b063e586c08d6f1f4c35b46118f7618422d9c7b30b651dfe3d885b28eeb1ebc2d947738f5a16ca2b1c7970ac51d163c985628e671e3c2b147258f2a158a391c7910ac514263bf850889471dd425146ed8ee6128a1dac74507690ce6399833885571c9415546c18e460aaa0a6c6ed0299000e36080028d7f1afc00146b78d6e000a361c6c300051b1e3638002a2eb08048ba47ab80ae1eaa8b3c05d22cd0db621c836c84eb08dc13a4257846a095a124c5dd0491441e21e9106a227017488950e18526438235ec4370d79119e03784668e2701bc3894159840a056233ac6930ce90ac611c82b084df08dc13744a9887612a2108c2010421084e10082128433080410c4255846a0952128c23504a1094e11a825288a710dc2294459886e116230dc6950c3511ae21c846a868b08ec1a24513887a144a127c235049d089610182248457080c11542238406088a8ddc3e90d31115621b8454a12301c484850bb886e42ea8dcc05700ba3c128dbc4cf08a946d61e483c3070d09c600e85c304e146ce0d9801ca36304bc04c51af826a02528d6c0f3003909962fa822f220609928d5c48f216546a603291a78c0642ca8acd15908b91f562f287d48e8f00ec04d46ff8dfe0ed43d28746a34b0d1c0cb51a38f3a167238ec74b0e3945ce1439172a34307dc01b9198a33f129c26e519d8076126c1c6519b8b224322234c28708d14666031809aa32f0a1c0449103a2061832640c3750a5e320231cc58b0c711e0e3ed8782a32b1c8420f509d80e24272222c42f0889464e1178264a2e708bc2fa9172a32317cc22e5163845e1eac1689162a31f043c041514d845e45328c6c5f522c9462e0558580a31301ac23651878ba644ba8c2d08f225d460e88480808e7b07941a9873ca303177c28c867e8e7b0a141b9873d01111b863e986e0a2ef07dc8bb47438fce1d0c1da5165845e0a048b2517f8b8e193a8bec1f7006e025a8bdc1f1013545e601b8094a2ef00dc04d4457886e) (ReplayFast.packedGroup 6 0xa6c97092db25ba008408d85ed25aa4b6495352d58bda33dc6cb92e105360f3c1e282070406124496a90b30c0e0bd4085813ca5d3012c02687131a814a9e32e8e488bdb4b84103820525b61f2495392e719ee365c96e811b00424adc14d92bf25d217b43028de7009e46e40418d4f0daa19443d152e98baa184c3278e4f0be24574010918f0106353c02782f11bcd4b9e95f8e28a54f33dc6cb92e125b64b7408d8021040e08143e4829b00a2020c36c87b9254e44bc2e98e3aa54f33dc6cb92e125b64b7408d829b00424a9a96ec207040a1f246cb8d2f25c64b7469c52e38cba365a96ec02725b94b6e9708d9719ee197496d8d291a72009496ed2bf1a624b8c96e52e59a5e4b3e2f292cea5b7365c32e92e119ee0a6c97292db00a2480c6c752e5a57e36ea971c10d211a4b4a970cd970cce36aa964d2c91b014b7e32e8e58a5bb0a6c96c52db853615fc2ba856d0af6374c901865d009e012c7248de70ece353a96cc5f32201348e9648d22a5af048408d8d32a5ab42342488d9712764b4e08a811b1a3d4b4614791eca59f133404352cd840a08040218192a217184c88552cb8bca4b0a964c205040614fc0e94dc78baa175c6fe80471b8d4b1e2f8860ca58b179424b92c3899a11528b8c205040e45c2960c34f06e62d5a95bcd97256e36d295fc491234d4af6050811101894aee6d384731b5d4ae601d8039006e080453483bd0ada0f2c2bd836b0a522edc0b88be8a56f198c6d752b5840e080c178810a8207040c17b4d499a920b3c1658df49a9315fc2ba856d0af635241668d54a567081c101810aa563378c1658d4ca55f081410392aea373081c101810b211a0b2408691b8a213442404152af84a608d42dd801ca55b0fe421152aba5560a3c1418dc4a557375413b8deea55304c484652a780a217cc2ea915d01054a96061820ea54741e434d4239847208dc17952a18b1202bc0538581077e085a94fc1c50396007294ec4370876135a94dc4130b2607341135299882606ec11152978b2606f411252958b2606f41135293882607241115291a10e4a3e84d859ea51b421c375d09b0b41048e2d181230dd61e9a945c0d304314a2610f82c7a142167a161c2c707520b0a843c3e50176083a810c50309b53b168108ec508ea40aa2b0c18106d10d76843835c895b1584256851ca50f060c8ba526987de49a2942d09721b54a0e91e869aa50306740708220a4ff1614834527d8fd61a8293dd0470d4149e60688212a4ef0a8c18087baa4eb0cc41e9527380d209b2938c303054618a406182c485ab0a8c12d82d48a3f147c3ee526f8c8a49b620386a2a4d7102c192842ca4d3060410852678bce094a932c6270cd21a6a931c15b06cd49562059254a4c30a8c8fd47bf86061efa856c0e1215949660599258a4bf1d0c39382c08e570f7c1998391047e0d5c39582c6a4bb179c128525b84b60b4a92cc15b042119a615187d70fbe1cbc39686cf05aa0b0413e8668a4af03448495255864a412a929c2a306060b12395c7350e55494633e83588a3f1e1428f512b84d244aa927c6c30efd49361fd86a0a4970e6c3ec478b87c619f434c45358f1614d2924c39b063e1082923c6450d45491619d8366a48715c426e5241894e137426c923f8bca115a91ec7250fc148ee3748698a473108491bd06b0d351d2e3a584ba86b30f8c1ac8698a46b18141375233a09a1a8a918c50d02b148be0c083668f7f19143df522d8efa166a3dfc7bf0d4548ae204842ca453189c8419227a2620b0290ac41724294896827821ea447059c1064359a10e0d620c6c18d085148868408698a43f1e1428d521d864a486e20582f6a4331a1c350521787be030c0b8820aa42b03ec837521381f60bda0f3c6f303cd1e2e3c587ee8e971d2c3f046f38df21bca908c045228d483e021824ea41b06741c4520b84a2093c2da8005218948262c28216a40f01bc85a52058072094a1d2c61b06a20e928b7c04b022a0202386c1e522de1c34000505d80ce41728b9c60104c544168b9811b2209480e012811b220a47b2900c06b234d472628c91c88ecf01a43b351ff8f7247f62fa860ca3f71d0c39382c4a2ff17048bf51e18bd247828fcc28d0bc20d54040870d049511162f18444a3ef164c82d51f5828a036a8f9c5e9008e094a8f8c7890a6147be0208452a3a312348e851ed8bae45ca8f5c409209547a601091008c33186415851e7804e02128f2c1530a25463e010804b231d478e29f848d0fa1478602384568a6f14ec29b8580a2d70b948b5515d8db245728efc5270d791ebe02087aea3bb009c880514d8bf6453230dc3510c3547662f18442821f17ec010810f23b1186e2f0824a894b129430d473f86760e221d2c73f0749476e2fd8262a3b30b448dcc0832212098a8d6c1330209469635b86dd0189439e0fa90e6a30b12d45bc4eef80be04a40538eeea2e700ac15b90e8a2df00c41a7824aa2af01641b891929fc314fc8c64f3f806611cc79f824a9e0b3c143db4fdf867610441c44fd78b6a42ca7b3c5b504a506de0db81589e830a0c1658b4c9e7f42dc3db912e8d931d94364824a9e4b018404a4f0d83e20252785c19f0d6d3c2601c824e9e0f018c04a4f05a16e092a779c1811de30fbc2c58428888b00cc222824b0a2a4692270c5f50512098a26dc4db0ad21382777c60100ba))) (q (q (ReplayFast.packedGroup 6 0x21e67d848f021e20040438141167e0c0c5a74141905637fc7038e0d0bde4402043c073021e050440082390092123c67d8db50c264b3c2fd882b1c0e37f404185d50dae1d74221864f095616d404345fb80e6123c67d8d09091e01cc09e85fa8283123c67d8140821f123c11c807319f601ac08781408bf70c0c499410f847201c408783c500d60f3c1798049000a33ec6da8d170f9217ec6f78dc51bba34ac38d8de28f93122c96545fb847201242fd8e0d1cc2375c69c8e370e37120490145fb900208e4024848f0bf61c6c36c80831ae60b445998df50f9212046824df59c0e12046fe45fb8bf645341318dd385a2352a6e5cdef0cba37d26ddc48b1a7535ce6a984811a99348e8c78d26821f08e4035848f00e633ec6b98e07021e05060a0893e821f34b411c806b1a9601c46ee804919f636d46dd810f1a4638326ddc46f090234ec6fe4d7384720f1403583cf00e20bcc247807319f6348c6a48d089adf425c34d4d3b899a42ea691c3c5047201ac1e7807105e636d468bc6130c06193a688c03f24cd3406023926699f736d41de83cb19f6179c933804306ce094267dcd171a46340467d8d109a4734ec68b8d228bdb01142f646c58d8a460269dce1d052a372a691c29d1a4533ee149829d19f5348e68882911ba9345e6cd8daf052621cc6c7493d89a24462440d08d025204bc11c48738072499a436c137006a0262435c2e9020d000614e81e3000121a68b890b290cf0014085485f84a63d8242dc3e90d35210e82984229057381c23d8dfe903301c486147fb8e9e107a377c2c10e5a1d4a2f6c2050402456a0b9c6ef02e5123e11c8d971a4e044408d8d4300be33da11cd2b70bda123c11c85c58bca00ec24c92c2847336bc24785ed1b2e210c11a82372556216c3e485c5056e4aa411b8d2b078a08e468f82cb10bd1716100882b0b8a08d469480c3017621ac3fd84f721662064433484390d217b44218daf091e365c4368d271b420adc24e8b3b2576469c32e8dba90db00e46c748698bda210c01c8daf1b2e0a3c6c748439b5e365c1038205003a21cc14c8d9a903311cc6e847fda5763682247cd171ca617b4247823722c6345c7168d3310da365c10282070ece354408888810072007421c8e4108e61ff414c8e1a8ffb08141008203105a210c3fe88690126206449e88750a8a074c43b81a31b0924f628a8169259a35aa440cd171a66365c247886d0ece354408885ed046e458c716857f0ada1364100857b11023d841478d23167a00dc49e8b3b088214a45a04d2f88ee11f47144d179b2e199c247857f0ada17b411b916309b2365c68b811f040a081c71884b51a5e10e400e8039006e37546b782b7257134be8b18e31040a081c722847111a632fc4c180910039345e69a889d8cce365a436cdab1b2e17b4247823722c64adc1028207113a179c01c825522e2007413991eb10da368425a8d2690db15fc2b684d910da0c7c460489d9b2e17b4247889d046e458c2bf856d09b22f9c59f8d17096a34a41478d349a2f38c41478dce913b345c44e88809a0b34d415b8dd4913b227469a865b1a71227615b865f1bad220669982b71ec11f266b98d2e8e2321cc00e448f8e2234143888eed0f9217b46cb92ab1102123c4188d3a891f123c90048819b2e17b46d587c90afe15b426c8d271b4236bc23e8e6a906315fc2ba856d0af634c415b8dd28e231f246d585ed1b2e3c2c41892ab11020adc44e92d10e2242e469d8f13256134ee01d8d22913b354c1658dee910337141658d469063365c78583c5079e0bcc77687c90bda080469d85c5110220c415b80c31ba222748d590ea9a7736ac6cb8f0b078a0f3c17987c90bda458c69d92ab16660adc6e7847d1ba9458e1028207086e00ec00e4d3b9b56365c785811f078a0f3c1798eed0f9217b42bf8205040215b410384d91a760074955893d16993c2e1e283cf05e61f246cb8d2b1a3e34a413b82cb169d3bb63e48dab0bda365c2bf856d1a4e3bb426c8e6b08ee11c47184e6ba556047c1008e6b127a46146d0493d8122246449e80c3126539ae9558e6a9ddb4aac01d8e6b9b1e0adc6914d05879e0f146824d73856e373a3e4cdab040e08143e4857f0ada13642f68d971a4e081c1028235007200743e48da1096a21b46c982831b5d34ee21c8da69a470814103885b10ba007268bc039255d343602791832299342609e89348bdb17b46d74d0585ea4aca387c70f0189200601280211a5117b695b85ed1a2e20049678cef88de469c677848108f64b9a677cd0908e63412400d2b71a2e184c2f6846f1b2e08141e5857b040e348421b85e50f92348c6778cfb1a1a0adc23b811f1a12180c9008141100219d42e64d23840e08142f68d210f92345c2378d9704060a6c241847b25ae34cc7768f611c8208b415b91ed2402458c38587110282354429f86d91006248c050804b1b0a3c2c8b74d219a4212042418e2c9a43343423e8d049a2f34842f68d971a2e120c96f4d218bda11bc6cb92b725aa4b6c240847b1ae634a46978d31004a133490890af1a424b4c68f8d3b009647e40ee81df1a4535ce14d83bd079619746eb8e37056e13349088d731cd60dac1aa8b34a5b7345c6cb52d58bda365c96a8d178cba345a96ac207040a1f246cb84810cba38da857c3cf078a081c101810b215e0db22f6cd9719ee) (ReplayFast.packedGroup 6 0x47423f3c06f23c51f4614191648f47103483747998dd243923c8c2010f211d661018758842b0fb410a479780e21f4212bc04704ad1e5620692948e3713a42d0471388461c8495247118852085c053909e8e1b101c35046f187d21be4931820c8dcb05a4370c3e904191b26828904d043a0dd435046bb8f36167a2fdc0d1250d17e60d090408b8b104c19d857f83760e222bdc3ef042905ce050802902e515d60d1821c89c30c6c372448f8b3e117e86586a0888b06ec2098384879f162c10b4275817a083a132c41b22d9092e303846d0b2609d41134239804a175c3e54207809e13820d8c49310d905063ae90b708890486030814f03e2075a08ac6030c95043e1aa824a81e3166435a40ed86e2099206bc5e3006603c200fc0d7003e019424a810f10d1007e00f8cf71b5e04546da810f01da048411c87d50282081410388c9119a00720a0cd2f1c8211cc716412181da36bc08a8cfb024205043338e408283017c6a18cfb022a36bc076812100c601840248b7b086233ec6da847308ee38b46f58d850bca43e43ea822f22ca149c6998717232e35aa090cdff1c0611dc5bd40ed821e36bc08a8db5079e0f142e280ed0472018c02f82f3028204846cb414180be350a090c0630ffa3d046c9411599f60814103846f01ae127408792e11c0e391408a81211bde08dc3884121822a1f9c4408d52822b018c02f8def0fce354a087c005006a08e2080c05d0bf103c68e483550d9103b609b893c81af007c67b4087810e24240b4891c810f05c40b588fe81031c2c37881b0803f01cc67d8db5079e08041e2808701ae11bc3ea8df51b5e11ec24184811a42123c7148121000a007c01e803f19de35946e78e37215e0bdc2eb8d4d009604541678a5101da020468686d70daa378c85b86f10c0e1f44848824b0e2614ac1b7815f03623602076c1dd03be4b2206bcdaf010e36d41008207113a035c00f8027091e037206bc89d01ae021c67d8db50402081c07880ed000a012403581011c06117c6f540ed81e2227406b80871b6a03b40878deb009e0502087c3cf078a345c08782f2828317d40a0445f9aa2045488487a2828333ec6da83cf078a345c8dc82f281db03c444e80d7010e33ec1e783c505ea03b46ee8e031c1a12448578dd3169903b60a08d4901da012c22f856d822a020a22fc6d50ca213846e5414181c203b632e80ec81e3227406b808701e2365c0a08071022a117a0a0c071256a4afc70181151aa103c667d80d7010e01c444e80731b6a080407886d70eba05042b692b5257e47d22b6c071079e0f142b682f7103115b607080ed0cba043c70140f18c0e01c4041804b01e24ad422fd2e301d903c602592e91aa103b62bf85750ada15ec6aa810f1cb1035e0438db501da035c078801f004e048426a8da08243080410380dc81e3080410380f10242043406a41218cce03c42fd8120828312ac2d7848e824336d410082071c82040626880dc81e336d467d8005007a03c425580cf02021d742d78667091d0406080820504061b5c3b48083010a04540ee8da70be6117c295908d03a634fc0ef8d408203081c1018051009e012c6f38d4f05e20402078c03f007a010467d820101b6043409086d7010601447148d671ba21754078412199f642dc0908d651b9e175c12583551c75048667d85d50bf6359c6e880f18e1a385a06bccfb1b6a08041038dff00a2035c07880830dae1b643ae87b9024203746e3912e824312ac26884d51c06438c6fe40f18402081c07840d780a236d41008207021a048400f802701ae13546fe4121821a080410380d5021a080406d80411bfa371c2f984ab22b2110a076c08701da04340908e0d1b6a080432d8e0309a2036a090c10d1b6a15fc2ba856d0af60454090865d1aaa396449e8005211903b6043814101da4a9c2fdccfb25b1123e26884d51c5903b66da801f004e1974100820701da38da0a0c08719f636d41008207028203c600f80f0821f04b484640f1804e37f4076c4d501b9021e0878db50e36021c11c806700d2043c024848f19f603c42fd8d311bce360c01080830daa194407645fb99f6123c11c810f010e01a403380f11a4e17cc67d91e881e339146f78d870f2e399a076d14b1c9d021e08782390092123c67d8db5010e03b47228dff1a9e34c405085fb231e1b5432886e122ca379c07882c9059e3924302868e8bf7120c720846f090234ec71440ed847201242478cfb01da11ec2f991e90be611ec67d8d1f0a7a348a2d7c5d5088503b611c8049000a123c67d8db51c0e34d46a980210bf6020c36a865101da361c0368def045b18043cc40ed9b6a34d411c80050bf6123c0248cfb0042020c36a90ef0f2a399a043c10f047201242478cfb1b6a0f3c1e2820310021c6c04186d70daa42dc877882b0862021c16482f304d20bdc03680ed1c0e375469a8d531b0e08b488282b701421aec2d78ac1034e117a076c431091e08e40248cfb1002020c36a86e121de17cc22f88311a8e34a46be80a101da069c0d688630d6d20c62478239009233ec04186d521de17cc22f84310dc21b5c11688311a9634b46bf80a10d76069c076483199f617cc6da92030cce47749728d32905739146ff88310f26374238dc239000a20ac38d847b0bf717ec23c8e528e37391424184811c8238a496792a68bf711ec23a92c51c61)) (q (ReplayFast.packedGroup 6 0x1a6a70bc4071c2d480e86d913123b1385e8288e16a3f318d47c351f588260e1a8f6c06f03ad47a689886969a470cec6914e59a13239641da51e386ca0f4c11e82a10581460e8c18baca3bb0d942f3889aa3b302fc31682c2a3a300dc0c951cf8e9a41342f04dd79bae0b126fec40524651bf637e8ab084bf0fec212425d84be097492742bf85460afa37ecdfd0dfa2fd272cc3311cb20afa37ec2a301760c3c37e4c2589e630928e4d06b084946e683591baa367101432282d8a357103482d51978b2607341155101833a0964880518587fa101465046fda10e1bf439687b0a307300c6a68ae4a30310348254e459c8a2f3a8b9c403080a2cc2748ce9b1d220a4c74e51718e5a0b0a857d0af1d063dbc1448f94a2df07e42a781daa2db1654839516b8e42108a379c6f303dd39267248b94a2cb3874659516387b6456e0b4820ca2b309f47b7436b847a0daa88cc5011f0534e669c8b75060e3082884c6050c9909d61f4827485030a5c14d82811fd50cfe287833ea20b15cc1154e3b880e38ec9364ebf88e63afa880c33b070934d60308d34a1f3089c033905aa1d70254871803704213db63eb904d10d93bde7b68ef705a23e22872d1210445438e01a8094a197432468182991a25432667f8dfb053a3822774cee9218b01840e850c380be4482792c39903423cbc74191431e4942e628985809cff101c43681ad1c7535362018d4c9cfb39f414882851ead39f673f82791cf942be8578287050a3a2a857cf77053a39fa0f3c3e903ce08321afc35f07a542b61498f56a11b01840eb50558012075a827c40d0859400e03182729e8300dc1b44d4d8c8a3534827926c9e7f12dc34d4f0f80f201ec5c04f0b87ea0e5c211436b82b60daa776ceed07420e5c5b54eed940e0e544e34a1d80f201f450e4ee9867a053c1b14ee787ba1a62735d1f306d1192632490c89ccf41446a64e6181763b6272cc23d06c9393e27685011f25392661e825b1931361620d85951b093876724832307ba38741fd8e4e9c3b04341a3801f1c920cbc08685031c39393e212874f20ae2fd486d8ef3199d38761918ef31c39392619183dd1c9e04341978e489ca739645724e49821a0d1c00f8e490646140c7298def0b8a39666828a4a9bdf0f741fc8dee9ca72f8c2798f829c9f0fec6f74e4986460f745fa8e4507ea37ba722cd051529390669587f08ac308f42b04e3ba09e087271bc74f084938c611d8d7c9c5b1a7435a4e0787f6381a714d26d215a087a70ed1251f05386e3e188689c2f483410e4e0d8aca490a368c6d10249381e3eb87e30d931b246954e0382b608326ffc1b9236537f65d68d0514f537d631382a3058137be6f784249b97372c1064def8e9e1be45fa9087156134be07f8d2e9bd706249454de79e1e49cc7f24de381ce100c10f4ddd803e32ca6ebc72d0df9375607082649ba719c43624dd18b2a194a6e7c179031200726e5c7210849371e82984249b8b414c10f4d4987ee0fe457946a9a53e089a00fc01f19ce1aa46a44daf894e350a6c2c7b300d23ba26a4cd3107ba35246c246a999ce31a400f86a89a4f0f746cb87e30eae355c5d68d27185d365e684906d17d91aa63548d97065a040c1918f7c9b2f0cec1c483871b2718146c3c06d2189040e64983951721007e00f8ce7020631a26c2d055164934be07e801c993b05dc00e46a7844e41d40eb4103a3360c8c20c83dd1a62040c6b284250e9a1d3c82890570aba1a6c3138bff15ca15d44ec44c9940e32740d18b0882070cec1c4838700da0cbc2ae912903a60d9c00a83bb02050cfe19f8674803f339c6348d850c8e0c8c34886a71a5e18c42dc85e706d2152c2aa855d17ea341430e832f003e361c0bc85130991361e52e89a707423df2264c58b0312160426487c48d8b1b1440047cb8046079414e87ca91370d941b3804304a5225e44b889b0b99361631d832307ba18d4280912503362fb4313832f2005360e3138bec9b0348dc2124d7fa0ae1a6a6bec33d003935ce1f390870f861a6a0c6c58b07de06343c884290eb218e46b5c1790039359e18e831716891b4636887549acb0fe41fa8b089a9f0fdc6a74d55842e10a401e911e9aa71c842134d51862e349a6a7c3f518313536073821e9a97041c77b8d49986e039c5924d47908643726a1c22720b6019c0824d41a1de1eaa69fd053083d116602084589a7700540eb4d39863a0c2c5a94d3580be0992268c58b042e13447c14d3380c609b2698c59508361aaa697c323065e2fd43138f869a5b0f7468447118b121c42695c757084534a66828abe9a4f0f7486d87bb0fc60ebc3ab84249a47104c1e94d21807e094a68fc3ef031934360d6821c8f83189427687c11a13189434d4d05a1061f0c8434cfb8742109a135c5cd04d60e1a67bc3ef08511efe20287be99df0fa4914461588e218525a6c201254129461ee92a2927b0a3c90145e38bc63cfa484c4771dcd1176239845c8c73001c31c45e1880a491a125c0710495043e2f0810e91930fbc917489d87c2488a0ffc055239d05360ff814c8a1310d4284433984660ce2155c23105551ae611886b88d8308c436046ed88661bb2251c433094511a60f0846891030f94952486d88024862434c3e9041d218e034916a836301940d8483180664762415c05d22e5200601891c8831b16240c647fd808a) (ReplayFast.packedGroup 6 0x41ac3ec52b79eda420a95ac7d721051aa62c986a8a56700d40fc52b18f16337a352c4010d492ade0b38ab6a55f104416d4697a4ba44e412b920f01510ace1ef82b306a20d2434b4445847e3d62152c44505ca4a6205bc2a5016e0b12955c0d304254aa61eb8424a54f0f7434d4daf8ae236ba952c3ff080e3282282c54b0a09193631383e71afd184e84486130c99360e3128d829aa70e746a9889c965b2cb451650a3a1460832950c58709be4a8426e44d18bce18ba169c3b30662134416952a3802a003c08252a18892140a945c38f192539061fd8e409a5734ac35143598cfa05ac1ac4ab782d62ada93ac3e31a11498e82a87c30f1534ae1f48d2aa49f0e748b5889c9a571fa43f891051a55491e882874ea487339c3228c368c9b16d43265229834a0dfa912c341071120ae328882aa447105435551fb87720e228cbc413232d45c615183f705a60ed412c8331088944161f4910485df0ba419540ad85de02b21bfc4010d0e0dfc436516582be05b436346978e921f8c34b4e2985ba46d216dd051209a385c1e48e2885af0b6c1d782d6a2b3195c34d51058df2415c10683532375428e1aa91baa0ab0f840b8820c9e4b0fd42114e29880e38a2776d25d1fe934361ff8d0c9dd33ba4624839b18f53ba61c8839518a539863f0904511393966004800f0129394e8ac8f949c8b359c82a80d89c3b18143254e0387b20b126f7c0050325365e86f83669ae70d9c02183649acf003400280d89a97005c00580d49a53101c10e4709806a47122b0c407043d0b8e20b8d4a8153161c26f85770a51007e0548561068e043417187091ace34a434e8eeb1ae6007c2818d971f0637762798cc49b2f105c17290c08e130b8c0548561082e080c69486910b2a3bac3ac822722ca2fd491183ef0e120b7c17483d323360cf40eb4d7385c632ca694c2e30d691c2617187c105c63df418b8cb285c702a41f58561082e10b4384833b23ba2fd417183eb0152158420b842d0e120cec8828bf523ba48640869229244a01e43138e8d012a00dc1b347098d5e1c241f580a90ac2105c0868a2d1a52324c5c8807907323a0c6a5d0eb01fe01841114d2997ea34a430e8d73156134a63848bf51c8a48a491283990c4e3e5a384c0a90ac2105c086929517ea1c248348ef324d2159482d8d27807e447a384ce451a52490c30cc86d209a47ea2b0cd270c3202a42b08d6708220cec086832f218209a43848d4b1ca51c2608683ef21d6477474087091f0d352e6f78bdd14262dd403c8d67021a3df474083a11a96398454e4d278c324592171c38704020b8c3138db68c330fac2b080a9082247ac30c833b021a43048ee836706ca09a416e8043255e3c1c1e98cf91b6e1c263138d268c330fac2b0833b245e1abc1f585610152104419d8e531a52385c37b8e0306cd15866cb87090ac21a741a3810d1bba04343e0809d0c323a0a6cbd1650e131abc2b0c7090ac204346b387c119b30cbc7be47c19dda31ec509839916e91c265928c930ac20fac38487c1173628ec0d0839900f2189c7978e831f2e21cc77447c187fe158405483eb081610b438483e703fa488c17d87c10c7633640ce821d0e0a415c6cb90930b1602cc2148e5921460a84033806d05f133662b08b91145a06841cc8f2e8f830f9c93687e90c4e35fa384cbcf021a27645a28d271e49158691187091c3a2c4463d83ff1de638746568bdd24d206040868d67248e067410e8705213215848ec4709a44649a40598ef303020fbc054840b085a0bec31a8cd90e122b9456787c1163d33666018b9b19b61f061f386271a121f047cb87df052645c2384c10d248e0674203821d0e0a1c2482b87ef0a9e33644368bcf21b6322a66cccd921b62ffa923c1f90aba00d40ecc1d90131490e55d8d0517fd380e70191fb14e1380e1f48e02a20b080c20881bb088a0b9488282e2a4670ab40659166a453341452e52259a0a269a911cbf51a0a2ac2694cd291805483630584f30cdd47ee1f3920c9acf359c8fd8bdc965b06940d08b2ca433072489551fb86262dd28c1c189049a0da2720ce410d453c3e93684072449399e2f386308d4b1a1c35242af8d2a0aba6f5c5bf0c610bde82682f70c7649b217bc3ff03fa4144826821f06ee03843a182a105ed37560e481c3003936e66b5806d05e50dde200870d06ee087201fc03d007e0da26b5c2f705e618141394a1d800a041230cca1d1e1e271a056c0ad0c31352e8718035001a0352693c9d900f22d125f1c19d1ba91eee2c583ef1bd51bf61ec842489a309641c240a99b72134418780a90d221bf41f782011a96165420d907d21f22f8c15187bb230630946938cac97c72f7470e830f0d3a0fbc1a3810d17ba27641ee801f1aae2f8c3a787530ea213cc03d90570dce1bd409381251a1202cc0708bed04ca162c0ce821902b607a26a5c10d1b720cac268830f1a95309668f83ef0402162c77987910c7235aa268c0a90d3a1bf41f78347021a2eb418d86271b720cac6108f87003e349c61284d09b731abc054c6fd07de399c35a840d085a0bec61b8bf50212339c15187bb07ce08042028ccf0c4e19148498db91b7a3f0405991fb015249d26b5cd6b19ed237646e88e10039460e10090730b162382733d183186e45cc1f392191662399c906c627241948661f392118c4e19146fe920d8fae)))) (q (q (q (ReplayFast.packedGroup 6 0x6c623784670d2600e4032809b1d2210e41e8857d046a099c0d881310162007412781b723191cf61c6917702b1099e1338da31b624d1c3018e0f1c09119e233826723e638ca233c26708de120c3fe860b08cd19fe03892be88cf116c11a8cfd0bd2095c9a391e11c8e0d1c301851519fe1cf472d8e6f1cda19c433f87c70ca2452c2338d8a8e7b08d42f48e4708b61954680873d1c4133fe6f686551bed33f69a68e390caa399c71a47fd88b61ff471e469384ce47cc68342679b62120411a8267240a1a4c34a84390b9a180c9a58d1899eb346467e83d1078e0bd467f82831ff933ce8bb836684cf36c4240846f0bce16d42ea842f06da3f5c024806f00e2019467a8cfd1a2a346c67985f5269a346430782d11a3a08bc33883790b661c741334ffd859a2d22726c04d03c6479a400d08f10011b1633886c48ed7009c3b54e478d2a1a4c21c8ffc9c1f199c32d8e0e9b774d046b4d08f0baa12048b447fd8ba2174c7348e5d1b76393239ece670ffa37a4723804f0ba239443de846f23c2149c6b4873d1c991ff69a386030ffa39bc6bac6551f891ff69a3860326a237dc3fe8d750e7a39b29a8c43f0caa196c6f687fd1ae21cf4734534f80de14fc24690b4823b008408e8082888712e42214ded9bda37946f48dbb1be5399e34a8e66a69b1a543488114a6971a5432a8e671a29479e24091e6a29f453c9a047fd8bd21ff29a4c53f240d3816702865d1cb538ae9a4847708fa38aa9a4ce4308e638ba7f0c4951fc14d1e34a8693046a10dc2f485cc9c7b17542e98e3ca68b0ae4874405780ae464273ec0631cf94d0e27486251add4d062ea8473225d4cfe1f6821088c3016c29784608d8b0d4c36251bd8b0e46f4294533d8b3e4cee8698f2485b30fdc186842507520b62867c645219d4ce61fc90d6a66f0f9c3138d6e8eab1d5499ac77d0b3d4cce0b4928f0dc14cc62c7840d044d45ee030803722f54cbe0998502a2231804888532d86de400a995c4ef09ce2e2a793c3551e4d372e1ee8dcaa4f70fec93d825ea5a7019404d4fcf87da4b4a13dc27b1d2e3ac413c8e9e84f709ec14882851f9d09ee7ed827b1fd94ca614b82911fa537be0078dee8d531034354479987ae0c643138798a64f06841ff8b4a8d1b1b84346821ca64b22743468574a4530ccc914532386321bf291bc3dd0632189c91b86fca6430c64210531f871e108228fc78b0cfa147a98ec3e104194c6e20382209ff710142474ea79d4e120423d8ffaa633093c12880050b6a09ca98bc757084d08e614a82388c73080431c52df87fe4b7a384c1350e11043e017810ea62b00947b0453d80ba14f2334c3090cd14a0e1ee92828fa7019c3e9531388023042986c3db261929461fa8a50a19b43342cf53058a7e4c1260dc3fb07ee0fd460d531187ce1a62987c3e5041d093612685ea9aff0f746bf4271846e09c2986d16b041d06de0bb81b69273039c49c530b8f86436a984c3f90ae94c1e0369128a1e30fe4878530580de11aa7ffc00d000a03526becd7d0b413ff630385cc82331bdc37c90510f3a087c08c85a089ab385c3eb445989aa1162753cffd08ea3ffa752c3db21ad3a8e7538ea308e63a92981c3e5041948b691687ee88bf117c2d0530186160c5c5d752ff87820edc1b252fd87f6435a97dc5a321a6109a97cc0150012036297bc4b91db94bd60a98192a5e7127c21b844b0b9943261fd90ce89e313c4864511587d64452865c33d02fa0d9a7e6c50d1f99348e1018d228e270f9438944f1a1960a5c14d8e1e84ff09fc27852f181664bbe1ed820e84bf0f7412f52ed80a211720dbc511036d3a7685d86bd06d10a0614084529d37255c4b182ff12f90a061f781890082084213fc28104fe0a0c14c8e9a84ff0a0474e827f1d5d47260c98366a1430fbc718836706ca08d46e7507d8b16135a7f5c19d16953f9e2018b4a9fbb0fd486a4fd9819e00727e6c33d1fb906de19e81b69f970fe42124e99a3e614a2729ce531eb5327601e8c9c8bcb1be444044598bca116274ac1ad16953a460328e7d807202626bed0a104392d2e163821c8dc71a4419d86e292bb257473e8b4b04fa0a547484b4b9d260a247e5495d92ba2d2c13c82911d212d2e7f5827b1d5d25767ec8fcd050a3a52278c4f11fca3f9c14e8e9889e313c475382871d4113c614482851fe50c062788300926b0fbc100907d1afa0f4a189c2cf05963de2183d06b084d0c06189830706022ce2189cba116960c4c4ae44f189e224d2773c3dd23923b9a1e7c0d1079d29461cb8a50a5d70fe4974c5a12142087a49cc40325110c0617e830112714b9e2b38158a5cb4b9456182ff15814b96182831115a54b8e1fc9288926b4b8c4a38311126913c618b830b063a2cca242c07b09e21212368c6d1084d34ee0068d3aa5c70bfc1828932860f0c1c17e894ca5c3003c0028198a5bf06b4110472191021c8437e52dd880615d216ac3150c8a0b52932c64507ca499296dc5e12102342296cd0810d3539867309082a5af06fc134838aa5ab44e49078210965b060c10c44c9965a1322969c589042d4b3e12b82550bce135a774cee916d62d841c78b749ce719f40b88e72943b001c50e52cd9cb24232965c03901294b261cd8ace9a6709b4699806d03f14b0e0fd81fd14954aae2c5817f2555418e831886ca5770f741c7878b2573) (ReplayFast.packedGroup 6 0x2e0423a8e8b1f6204c477e813b1f0a3b7c25c802d257a1b7c3af84470f3a168c4774447a0ae2e0c8dd85df088d12e62e485bb095612e43178fba8a3312c4237843917023e9c7d484811d0e10e4009800b1f223eb404c809b22ee04ec2ab8f1b1f02146414c8874970312c447dc439086e23ec7ce84771f4123ee238847d1f51239e2408ebe91af10ec21b843d0b0e14a426f815b0c3a1f0e3e186e0915f4c2c44048978646109a449c23104660ed22a8c30d1aad12c625888ef0aa220462d68dab1b5a16a23fac32523d5172e1f585a786761bc2258c5510b42172c2d384b1086e1e7437c905717061b84434885b02b602cc30e80a911cd172e25885cb0f3a1be482b88690972216a2e5c5510b41169e2a885a3096223343ce8b83115d12c646685550b9612c42a885a711ae23da2e5c8fb119a13dc25885551022341444944b191f615442d388cd24c612c427b88150b421e7437c86e50aba1fd4682881a8963154446681fb112e16843cd879d0df2415c37088692376216c28b87330962172a46bc5ab11ad225e2a885a711dd16ae1f493428b4f225c21b85a70b56368c6d0907291f7154444bc4371f3d154646683e90aa2225c2a585590aba155447d882511ee141c5c045a98b5216948394b81a2b605a4470c6fb0f0a147244bc897184643ca44bd0f309c610dc37c88690166415c42d861d09b622bc2e5c6e50aba207a2a8c8cd170e138c2e58551112e167c3ce905710b610dc37c88690166187426d88af8aaa235a2a8c4e30aa222bc46b489791ee23842c38b808b9723341f485c90b8616ec2e58b830f3a15642ae859f104a225c8ad4cbf87f6108a457c5831701225e38087e32106225a40ac815003e22ba25bc4b71f45320627a880898470fa437c90571e7e21a2469c4e911a52e1e25a84b316f11f0e3e1885a97071be482b86e10a3246ea5c0c43b086e4a7426c861d01662de670d885a96d314642234b658b6a16fc31949098096045c24180829003194487791d323251f1e7538ea28e830f9c83645db87da1c42221c5db08851cf62748cbe8d3f1a547c282931ef91a56147828b1f29179e34886b489a30fa483c885a836334741b98cf4808747cc0d88db70086138c39e85e6836336c433080439b62341c6d681b1008504560308f0c8087010c6d486950d22134408a8d1889a3124c8d48dbc8363341c02184d11c9634042e880430362198c7008d8b1bd2013c70c87bd1ca11346683934d1b79116e16682068507124c09d8e908087116c3a084d10d3e1cf42f380431cbe0a0c3328e088507179c72f8d8b1be2176c0d886910fca444c69087691a6e1d7422140438e820a0c6c5869f0e7a179c02186611be60a1c71042838e820a0c34a83d1078e1a4432581090c0a0bca141c0430ece0a0c6ef82991bc10a0e0218283050e37ea3a0cdbd0d3e1cf432b85e70cb6397a30ac12921c51346719869f1c5e1cf42f386611c69016e3e38c228087368c02d804302b61a7c39e856b0af214a426886611cba14643128b8689a3395473284b30a322e1a02dc69f0e7a1a5402d84d11cad016e34f873d00b6397c2f3c69509a1016e02181b112124d044008b6880871a7c39e81b10086116c02d84b50e81016e22d85e700861a7c39e81b116ca2da428a86150aaa016a30ac6151a2a36ec72f46158362344467886151a6d2da67348d111a792d9625987418aaa2de230acd69230d010e021845b8d3e36b2221c02d0885010e2f38b65096a12cc021805b170234dc67880510c2a4d0202dd17b00b5010e25984b500861a7c22d849f03ee483c3a090df00b72e04692805b16d11d0625a84b300861d0404a804916d22e066888db696d3117469b474180861d042dd825296cb1a7c39e8b848e830efc2b5808d2142031c10b45e78bce15ac2bc85288bcf1a7c39e8d6d0bce1a7c22d81b1077e0f346bb83670e82095401c849e8bcf0efc2b583cd0af2179c1b38d711aee14a42598b870cfa2d723fecd95050e367238cc36f0a56048234fc69f093a36c438c8e3f0ffa4bb468e469f9b621c6427181b10d2216b434f87fd9c4e0a7414382991a3a1ff46fc469f97062e042cd879b0f3a413482b86a10d3e0e9c32a869a8047014401181e501091ff624e8e7d027636623a0cb7d0cfa2d6a38cc1b10d2a1a4468787190e8238e471e8e1d1bc91d0638c8d0f03620efc1e386911b7a16b435a842d1b1636742ea8ded1b291c6638c8d0f08b606c42b983c7079a15e47318e1f0e82346c6c48541071232023a0ce1f078e0f346898e0f1be20e1c1428b648e33343c1e38691079a16b424e86b50aaa10746fb8e631cca344c70f8e0f1be20e1c14287fd06e61c645b487410cfa0e8a6fbcd0f1bee1a543488e1d1b7937de71e849d1a1e06c46f28e2b223a388c6f68df69bcb37946f68e149c570b246ca8ded1a06081c14486510f6a4d02707c6950d2238726f6c05d0f79362e34a869105ce442268dc039093a0e32687cdb11a0f399c6834d0b877e0f1c2164d078caa36da680ce671b6d33fe24e81f7013533f609d809c8ffb0a1488b47c78c8a331a39ec57d0ad6136468884d68d2736a423d8cf888cf342c687847b1c85099e2398db0836f38ac6d841b1836236a46d8847323e6368a0d8c46f07a215f41e68579046a10e4233869300723a4403281b1026a04bc058873d0039)) (q (ReplayFast.packedGroup 6 0x21f443b8865245a21b2258c4b102521acc358c55d0a0518ce1438f6289730a4c7bb44b18972004c00d800b002e0c941388129027616ec12984e30962257426bc85d10fa218431387be8973157446685bb0b9218c425c844724ae1ac43058fbd1f7619647c2444782521acc27e41298252223221cc0e1024504a631986b311de04a42238809100904a631986370872343c0948816887318cc2e485bb087610dc2b2863109ad04a63198833101a11bc25584b90b7610e400584371f3e3e9c7da885f021a20c4019875b0eca43bc36d87ab1df604a40958e891f06014418a8082901b20344664833886e20cc26d482d87da48aa319c5c90b7618cc41686b311a623ba45cc40d021522ce0058017025a036231bc63709c61acc4779337111918de2b58437087618dc26b861d0d6623bc44683e7102b1b2c34d46378d6623bc2e485bb0c6e15ac40a87371cad22c623b84831d69228e283816b0a3d214e07d9196909334fc9844839a0264034239901084cf03ec13344b5a5b249b2259c4b509663b82404c43b086e202241ac3f9264520ce2e485bb0c6120b639b8fb28d6300b441644b18d6212c2414cf9f25ee3eca40ec4072199192e1dd926a897317242e184b90c95205e2e485bb086e352c31884da9013162c678462f87da10b225cc191096323bc092c6af024a23120e8c64f1a6104960e885c90b8634c4092864f087b03ec775412583a218bc680843d0b3e1e7482b87a10dce12c42cc85890abe1a442ca8d0f097220247758439086e038409280730a02127a404cd2d101104961918124897313a464044b183a234042cf879d20ae12c42c3802d1a5a20e2258d0570b32163425583dd09621a6a21ec1d10b2a18bc21c843d0a82073440e8817005a12e4419481d83a2152c34885951a1e234c21e84390a82073431785990b461e9c3ab84fd101a22cc41e881c90470f7486a47f9a612414c95641d183a21abc3fc862f1046214c223882907ba0f8c451482990524d0c46d88c0905310ec21b80d10b16137c26c861d09c635ba411c43d087216442a0819d0016074400d862f0a8e065c2a586910b3210dc2cf879b20a2208c68788d309fa3c747dc8f931f3e3edc40686c490471abc41a90411051203647d8439086e3e7c7d384731f61074631785bb0036004c00581d107de203444481d30a8e064c1298368902f00b440b41d18c5e1abc00d801303a216ec005833b04a60d92406c62f0d5e006c00981d183a2203421c843d0b22150234ac695117a068c424480d90a6208c4589053101922c6462883d1171203686e880d07f222c240ac43b086e138c40a480da1ba15d445e47f9900a1fe4475480589ea20323fcc7f9266e2012463c3db26711fe63fc8323108b0f7499c47f98ff213d499b8844905300b441448bf863e4ce2454c3dd268518be45485c90b7618bc2ae85570d5e22fc3658cee917f10dc45f88c7118211043128fa299df0f7439b869a915322a46778446915322a420d85950aba16642818439086e089c0fa880d119a13d46928ec508e634f623d8eb69a6f0fd486c48a9915223ae35788c49153153c475885307f220341918b4b226e06740d683d7117222244544d25887210dc80c88e720551bce8ad81690de534863bd87a09a3b08fc07748db87f2236c40f8d1983462d2a68ad0d3084517962f2879c9a03080c6804d13a136456a41ac02d106934462ce909b1139343e100858b20e514a62c385289a0f100c9924d018d2245b267ac23f06223f42678c0d109b133be2e485bb087610dc2c580d10c62137a5c3c32f05b52e0e151830319dd2e062c580d1043123de1f5924491bb106c94a48d78b1649e2444c33b082a0e2243dc4751d1521d620d8d4290b30f7491d46e987c61ba43c5483d87ba3c2a1c2c33b08120e1241bc4f50b41209620a90c0902b135c469481189d616823afc0bf1dc11cde312862711111c5620691f68bbb17749a243a381120dcc38a83a28dbf105c94a45fd8aca10a2230c5fd08c11a560d081a510b116a631388048a330ffc6be44b98d5e152c41a883709de0e5c1ee933b0b4512c601686271112162c4174447805a20f2133c41720b506462ac88cd08720642016c439096200b40c8c19104ce16a46d384711021099e21c82671b51064621b8da31b4216a2016c4b108de170c2dd84390026002c21b8b81005a3e747cf8fa108f63a1422381910b461e7437c90570dc246ec01484b903ba07d47c78f3108d23dc404c8253200604ec7ae836f1efe1a541d244b98026002c04d4191805a10dc21c8f9d09622e047d0847b1d0a3e7c0c8881502763dfc21b8f8f053221ea0c8c02d086e10e47ce84b11f4211ec7428209068e498c47b819109723c620c8c01b001607dc0c844b982ce155c4124447805a10dc21c8f9d09622e047d0847b1d0a3e7c237801310d23b6c37c8701026e1e743f1917d0b4646ec78c881506a63e3a016c4b1170211bc009851908ea11cc7d88e8b1f2a00b4059813710d245f437c87011e3e1e743f185a323760d4c40a402d896214642398b8108de11d47458f950036004c00580171dbe00b425c86df22fa439c04b8f1f1e6e07740a584470f3a168c40a88dd24c6235c47b44479706441439b84468dbf12c45c0851908e63b7c23a8e8b1f6217242dd813b1f0a1b7c15d86311f751b7e258851908e6) (ReplayFast.packedGroup 6 0x43d200cc6ff242d004611b8011003208ec0e991f503ad25763ef87e30e5a1d5c70183af084124d61df842891f71be482b910521463d6a437c3f90ff71e2c83582b08c670ed43fd4235846a21ba25cc2bb1eca0adc7c342bb857a0aec7ac423591f608d411b8633046e09e425c46338c663d5a47dc237046a394a477c5791dd523ae277897e91b702fc05e8a7291a7189c312894e919b13d448848c589d22882460c01f1301219602183649087210c10e400d801a001443248bd87ee0bfc39048b987f20c2c6e38de29167105c83748a1882e03ec11148758b2a21d2446c62d103521f620b880490ef0bfc3ec48658b1e173407b822490bb03cc00547a387da161490487a30851207e82d90f909e11e8e99887d30f45206e1ee8d80902f1b2c3c5480987ae493a402c58f20de002c113437186ea0dc47f443739e920dcc7a147fd869e20223e9c0a7007a002a3dfd05b0b7f0edc10b426b8b7e0cec2e085b504d51eae1b491f3015115b6025856c8f1b3ee478181171d1d1dbe1ee831f1f9505ce370817310d11d8e2838532837f06d40df86308017002c82e45db8016176a354c00b0d511d1e00590a08e23002c7184709801624d2349c00b1939179e0058dce8bc7002c6ea45cd801637fa2bec00b18490636005818c8af3002c69744f180161c42233c00b221509ae005826a87a3002c94f43cd8016427a1d1c00b0fa50b2e005878c854f002c2e6401d80160072123c5f5009e175c1488025048e464c153808507263c148fe42a78bae4572123c5f50bae0a4488141b7829e07cc29f91ed00de44a420987e7218206c629381f31da9022604484f11b6206dc3fe8043077e0f1c1e68387048e0a9c6ca81b100be45dc1b18d5f1b2236749608dc28363119c90081b1090638120d8c3cd078e0e1c0d88d02854f16b40db8db109e202242f38247848e16b499742479b2a36746df85791b5a01ac2418cf9025e3f848be8d7b08d2357a044cdb1036e1ff41e883c7079a0e1c04482f31b2a367402183cd077e0d941238b571692206c1658d44848f010c1b98e131bb639c46ac835105962d1a044c7fd0086022420e8d951b2236746a28dc3103e01541d1408985f61efc02183cd077e0d941e383870ffa1a446ca8d911b3a35146e18dbf045e17d440f805506e619c40448c431142312c38b825f216e1d8c3a7861b048e0a9c84c802b0f6113c66d8885d036f13c40db8043079a0efc1b1881718ad13c602183bf079a46841b28db109e215f48538043227636a46c88da3103e178a2bed0a7078e0f34022852708ae16d42be90bf001e053c1c490a48afb010c0ee8da91b2208e467c41b789e236c4853857d0d260f1c1e6806310be07d48ce8cfd036d15f62be8063214e179c2d6855b0e8e06da2f3c3bf078e10b42f3457d9b62429c34884670b5a342c35a45799b5211dc6d644f1a14e08dc02183d10afa0efc34883cd0af20d9427882e510ca018c38491770162205c3b787ab10091dbe005919d00761dba432cdb1214e010c1df86910f56119c89d8b7a8f5716b435a926b0a0513c685383bf078e1a4421687ab09e21ad402183cd077e0d946d885ad0ab615242a9846713822dfc5be88a316b52186283851e8f570f1c1df842d00860f341b2806322ee205c2be856b0d221ad42d6855b013600ec01a84d90f56208c6db485f871209b20a0c14f03e200dc0a0485d8ffa2dea419c757105f0e3c792481f903e3672411c6270c4a2eda2a1c03700c2053c0eb8543032d207e1a88dbe9037010c6fd8dc906a2384240bc043102e37346ec83531ac1205e712835106aa358a406caa318b6498c664480983c227bc4d781ad13ed20160db8c568f7f010c2eb85d31bb11eae2be856b09b218d23b2cce50c8a30d20a9c15320ea1cf61db842882330fe41ed820f0df2046471b4737873a1fe236dc3230d2b13d486b4637847e0b0a318c00b01923f622e4c00b019a431a2e1c009228116ee277873c8b530e6c18884268b2f0f5c92444d7862e1bf2258c411170d111e07d9298887713d421cc32325f510de1fd88228627167c869827085a3475c3ce42b187ae0e742114191882e484a092c3dd226d002e005819111de049435a42978b26099a138c3db197d006e070801a8253102439f4095880a433a016cf7b1f8e0b44781401b86263bda005c02d0d6623bc005882f0252005e271933680270f948ad400b84e2495c09486b311de049431b8d0f0a060a5c00984b104e2495c0058017088e006c1f6858b0852065c88a80950b76094c17d843b086e172431884df016618dc68786b311de049409484e30b86164c158827303ae1b6c13d91cb087216a2158ce291a45005e138925702521acc25884470c6e343c281858b07da172400d80130016005c15881050852065c26b85932396348c0eb44d791de049414bc54b0b2d0a361468fd31fb60a5c74b428d89ae3ac41468ff489af4ca41458ea884e31cdc35981290d2a140435988ef024a17242dd86310252138c00d80130016005c09d832504a6135c138827a8d2b1acc09484fd07da48ac39b86b311de17242dd8631096204a4271801b00261d942a587ab03ae472c34a8f388ecb111c1f684b10252006c009800b002e22cc99f8197222a22e421644478eca155422347ab903e4a1440d4575880e15d23b2d25702521acc2aa85028db7))) (q (q (ReplayFast.packedGroup 6 0xbe4398f6a804700847b580391f7e00047d286630cc23e347dc8283027633f47d7809900461d742218ee31ace3ffc779824e804701743b4919080433efc13e80210f6e00ba010c0231f5e01940988f8d00023e940198fbf04fa1d742d784ab00961ed432880591f8a2d940108fb91e263b8c01a81350131008612c849306da3c0c02a802080b33efc13e80011f4a00cc85b87930eba18a42d7404b9f7e00be0008fa50baa47f2016c0011f4a3efc13e85d50eda47fa011c0011f4a3efc13e914f1f7e01748c840219ef63f1c01691da80033efc0008e8f093600ba000cfbf00963dec0118faf005e11bc03980591f720084034806d1f363c0c3c68f3d00ae43fc0004059892e00ba025c2890bea00bc2378fc91e561ed4877846f222612347d7402380e2012a010c0591f1a0a6c0258faf00a217cc017846f00463b8c010811b0532020a011c02308b207620c3c29d1f35016602c87db1f8d01660178497051d012e017848b1f721484017848b1f721f6c3338f8c805f008c0228fc90ba600bc7cd804b00b23a3c0c38f6b004a186c85b87b7036e48fc7e286551f8e077c8978faf00e2469a0efc47b09063ebc33f8fb8836f149c01141878046149c8f0405980964684011404b80463f247cd85d31ef6149c8f08f6b030e01641238f3d1d1e07c402541878046149c8f08f6b1ef63e6c0178fc9030e3a3c23d80251f5e186c0db870b1e7a19448db41879ef6008c29391e11ed604c47c68045247e3f147cd802f03ee012c79e91b70e2e42dc1248ee3026a0272025c04508ae16f40a78061003a011435e863921bd00be7cd8023008a0a7414982871d1e3dac7bd8c810bd247840c38254804700bc7d7802303be3cf40ff8f9b00963e347df8f231f921f2c2348e8f1ef600ec8d891c501033f1c09d828e804700bc7d780811f363efc791846f09363a3c14e802305331b643dc8f2b1f91077e0ff802f1f5e3e6c7df8f230f964674747402f805e47cc7b5410fa6923cf2017c48d1f36012c7c68fbf1e4600bc149810f1d1e00ec7e481df1e7a11a40f08f7b074a181c99641dfa1ce4c1409d86030a423ee2087c0811f363efc0ef8f7b021e091a0efc48d214d02067cd804b1f1a3efc79185f30bea17bc7d78f7b1f8e12348f987e70f2e46c41738f6b1e7a14ac747909121c201340ef814b06de0202087c46f1f7e09f412c804b1f1a013c23d84831f5e3ee414c8007000a4afc087870b0ca2098c16491ad0059043e0878f228533012c7c68dc11b861f247e28299057a3b8c3d784cf027216d48f78d6721a2149429b846a85331f247e28fbf04fa3c8c0178dc11b861e4c385865104c60b2414c82b78caa3f1a14cc6030c9e11942db853b08a90a3e32d8fb884ef429c7bd422d8cc23ee2103c2991f35012e7df82071f7e012c7b581d9008e4b120ffcfbf0ba63f22025c04b1e0604c47bd8fbf0ece07fa025cfbf009608b47478499040d08b6025846f23e63dac7df828f1e4600bc2b686d7216e043e0878fc8809747cc7b58fbf045a3a3c02586631f8a1f54771893d04ee197423d80051f8e469c7d7422d807609dc1168ee284ef0a3c2eb811101420adc16686630956451c7e2422d8faa07663318fc4826f124c0ff4131826e3ee40ec8e8f02623ebc2498fbf03ff19747e341d99f7e07fc7d281311f5e198c0ec865d1f8a0b2468b8fc683ff013c0988faf04ee3efc0ff914d0fa23f1c78192010916081e3338fb883ff009438b8651216e1b5496885dd08de3b8c3ea8fc483b3013c13b8481040e194436a41319f7e04c409b8fb903b24b448a4870a82633efc300827708de11ec23b84731d1e3ee47d2813103b200ec04c92d100be1c2c781865103fd07667df8ee3045a11bc23d84731d1e3e940988035099e0762116cee30c02017413b87191d1e009436a8651045a081c78182c9025a029c08280671e7a200429e80848dab00942eb86d50e16020c18d90e88e33175c13b91330ca23bbc3e88f02826f199c7df41318c0209dc09b81311dc63c0c15b802b03fe1c5c85b87931f7d0506300805d02821c5c3b491930e32444265fc29d1d1d16fe8d88fc71f360a4c7b588731ae9148632d8fc689971f4c79144c3844a088c2b285be88ab115422b84cb098614842c044598a4e116264ec009000a075a640c03923310c1e1f38319060e1a6a62dd28f113930961fd8d2a970f0fec8664b6987b64352551c3dd0e0a414482b874d0f364a9c21286650b4103b62028aa280b30164076473787ae1cda018c03116d12dfe14e8e4c96fb00dc67f48e788fa239a5adc393245119d61818674822b00dc08a46a78812430202bc47700ad124e24991a885670bfc8b8425d857a0aca117c22f04b90eb687c86a685a70eb4169418d9de60632551c30324c903b614380ec938334ec72242d587fa0b5233ac3e71be90a0668f828086870d0c33a498187f2135a42ed15f10ba3baa387cd150b3d0b3e2b082cf24d90b36015870f21d1006e00d8ef71e020b3477a48c7a0f63dea089c3db07f2231c21281131b891fee27a90ce8dff191471d45b38cf619dc2d944b9a1060c6418342bb87f248da15cc4b91dc20aec76b82b91db10d663fd83ad06b1108e199835886f346e4211437387b645ac8b1437187ce4d0a11dc23b06e20dcc7a2437186f20dc47f2423b9ff20dc47a442378546) (ReplayFast.packedGroup 6 0x10d4219870f07623b92042c3ed0346067404284290b12133c42a4085834621440ce81a3010a12ec1f681a5081a472c11385af0aca091c3b088bb0af304ac915408587da062c01e8855042e103404244bb82b606740d1841d034a16f48e588550fee162468f8761108e02cc25d85bf0af2168a2dfc79f0dea115442044bb885e10cc27584ba8b7b16bc12388e48b5f0674007806b00d216bc0cb8385117516be21784310a4e3e7225fc62d097d15f62368431086a14cc366879f0b3d15e6427884b24ae13d43fb456d88ba3baa2b1c11d22e914f62b8805888bb03dc22e427d87da103413e453b88da149428a852b090f065421784311b4a121c6cf4525886a10cc77244cf881a02148e644bd816612ee25e87792345121e246855e88db0654476446b833a47ea1d2c43508620e920cac19508d51176079811d11ad06562ad846d032a208422e86ad0aa6121c41f445d87f6065441d81fb08b90656410855311ca152425d84cf0a4a23640ca884e8a4b133c2a483cf07de14940ca8537896e211a292c85710de22aa267c6ad0a9212ec26788d90a430f3c25b83ef1155133e90a858f0b0a12ec2ac842f086214ac26780d111ae0f3c31c87bf076e0a3c07b8045216a3e72267c88711c6227c2f086271afe1fa2243c4cf11f111b640585590a420c8c2ad846d1042121c29288b7207e1d34826886d0a9223a2292c58f0ab210c494d841321f242d42d68fa6890f1564465807b0a42214424388351115121e21784310ea61dc4243860b10e1148627988ca84e31d5c13844b7885e10d43c5867d21f50e961d291f088b310bc21984b6832b11640ca93088977156421784330c4a0f7468487df0ef612ec27388ca89ff0f6c1ce9195113913c61cb8372896f0f7425b44cf885e10d4265c16911c2458a25bc6250e963422259c30b0fb1126686d862d0fbe1dec25f449387ba4ab2248c3230917189440d44898d5e230a236c6ad11e111ae35988c288d3189442d445d886a10cc2b1872525061d5c3f7825f0cb21a8a22dd21f0e89116621a8431034614ca22ac079073e07ba221c3eb221d0f460a0822a879b0fec15183d90c650b3e828904d059d0e9621984350e450e8e1f48d6e80b309548ea80b080af015c02c438382ea09521c0c58f03b2089a1b6c3d92641054e10081530b010b3637586e48597230462c42bd826a0ab405842b787220ccc92842a786aa374a11ac23510b90a6e11a87d2801b08d400641bf846a06fa14cc23510f90a3e11a8804850708d4477426b846a09aa13ec235103d09de11a87a284ab08d42e44249846a18c2005c2350015091e11a85da845b08d43544207846a4bca0ffc2350d25077e11a85e683b308d42f141b7846a17320c6c2350af9061e11a818c828308d42bc4137846a13c2098c23507a1047611a83cc823708d41d1410f846a0b2a06fc235054d007611a801c81af084410983b7010b1594113408387ae4bf2040c40520c101f627b814680e315cc82d406587de0f3a02ec2a3236501662598eda80af20a425984b680a30f9c86d862d244d013e3139058809b10143fd403989ea4cda019d0970f1500be19983b4805b2dd4563851916c5009e305807d0911008e79590bd0c3500861c1838107a5004602980a1237d00060008fa51f7e0044237847308fa12047d78fb91d1e00840118f8d214e0a0c46340219f7e00047d2801109023a3c23e8fb908e63ebc2498fc7004e3dac1418020804f3e6c008846f00023e947df847d1f7211cc7d7803309023a3c03280231f1a429c09d8f7b22fa3c8c870870b0ca2455c08740239f7e00047d2801109023a3c23e8fb908e604dc7d740218cba3e32008c0011f4a3efc0168e8f004e008c7dc80110dae1d742d7876b095618d47e24011800200b40108023093e3ee47d28e8f004e00bc7df89091e0601ac008804f1ef6181c01c4011804200040168023093e3a3c7cd8fa51f7e2dfc79e853f004e00bc7dc89091e06021408e81dd03ca3b8c00884ca804700b4747804d1f5e01440178022809b1244010404b8bfa089a01cc04d08da14fc79e402d805a3e347df866700723ee2016cfbf005a3f141168039893a0082016c021009621cc7b580391f8e46c47bd802d1f7e00047d2802f00423f2406b8f23092a3ebc02b81411e0604bc174886b0212165406f40399f7e0164010402f807200bc7e240598cb6012e24e8fb8805f3efc0258f7b051209f40178e8e809701640258f8c80b3081c7df40399f7e00e43318f8c807300847df80391ef60a24747849d045900e67df80390fb60ada025cfbf1f3616fc65f40399f7e018c0c38e8e804300847478039030e3efa01cc03900b23ebc0008fa500423a3c0138fbf0f721b6402e804b1f71017602e8ee31f7e00047d280211d1e009c3db875d0b5e12ac0388f8d027213fa038c7b90db21ed432880591f5e00047d280211d1e009c7df856d1e0648041b68fc70c0e116c7bd405d9f7e00047d280211d1e009c3db875d0b5e12ac3dc86d900b23ebc789918f1f723c0c1b686071ef6013c041810d09fd01660008fa500423a3c9768fbe8097242478192010a4100e60008fa51f7e1754897860d1f5e00ce7df85f504ed008e7df800108ba3e92010cb7b1f7e00847b582931f3500860108f7b1f7e008c1038f8c804739f47df91b1010100860118fc50042)) (q (ReplayFast.packedGroup 6 0x1b0603c839f03d91ade1eb8832810b262c042832106362d0a2f1c3dd220a4ab2138c79d0f4e4414138427584ea426c408404b836605d402545af87c2083a042c0850ab6178c20e85ae8bc7338c2f18cb113160f7427a933916451aa62be856f02ea470a2f1c6a91962262c1ee84f50bc51aa60428cb10d520fd435b46bf87f22c8a35bcdd11921113622684da8d53262c34ac3dd0d290df6117837c8d4f44c43d846938c8a02022e4c3b12125171e1f68329209d17062f090810f1516be2e38cb1010a262c2d7801f18de2ffc6828abb042a0fb4674867d172e4b5411f8f688b5f02144c585c10b9216ba2fec6030c61172610a8ef309ea16843ce90570d4d17062e080850d26262c27a85a10f3a1be42e48aa70c4a17f2349c98b09ea08541f6898b0b421e743d090570dce1a4c353c74117f21e2c5de4693830249a41b380b31ace4be419d812700e645ba2e0c98b010a13d42e085af0c03162c84992ab239a032c0ba81b70af9170628085c08bdf2a4c542839114b5171e2e38cb08bbb1b0431945c799c602144c586af02121d9427a86b11f69170631a853b1f6507462e085c703a114ee312862717d5021651585ef0a7602143568bf313160c5c19685db8d261bf2042c53b0c0202142f7898b0d5a2fcc2ee85db0e9e1be48438aae8bb70c5c2ed45dd8b1e080c0c383170bba1a4e3a790570c4e4a9a300c6010bdd1776213825f0bb9176e213825f0bb51a361fd83f5193d0cb61fd83f9165d044e1fc8112810b17bc29d8c350d5a1d94084898b061610741968f888023021400845b3810a16ca0b9c08502e519fe0429164845f0214117466b810a1afa001c0850005194604286c68c9f021435b4633810a1dca318c0850efd186e04287748c0f02143d44603810a1b0a300c98b199a35445f9405780ae20a22fecaa7131629bc31a80db0ebd17d631284ed061e066c33583a9074e417a2f9c1690d1917be65886b30a7517a68f786bd20c9179e1f785108bcb0fdc91b45e3a5fa33922eec39d18e1176e1d08b988baf050491945d58f3a1e9c88293168b5f16bc55745d3881a18ba2e6d0930f22446c06581d90af91726843827517d516f627592848b5f34145f9454587c64d0a29ec0951869047e1fc83dd0db504661cb8d4682270fd458341118232044c088811f25d514ee671898b00722fca152c33b054914de1dc857e8a6749cc136806d23951496919801c8a4304a498386a68a37420c835836c8a2316149048429007a0e062098381014e41ba285c3fb061a41242f044bd82aa12f225fc30d07ee435a25ec06d03ad12c61f483a325fa126632c90c8891b014c07484898df2415c04283e90dc2083c684814b005246921bbc40703fa414482683770e85121e3cd871a890b179438d446d876e385a22dc7051a520674094445987ba0c340cd4085810a11b40fd8524886b0f6c0d6884284cb34c4285859508b20992219c62508630c3440d41cb881a164c0e58714885f0764111422b8b2604c411543c789621d321d8c0cb01a600721d5c39d060f189c1834235883608d2116c8d701a2162c95581750a79035e06b929702fe05d42df41bd8b26142c2c48201044a416c3df8131078e462a0cac2a301010216042883b032a11b4474822d0a9e208206bc1bd252a4a5c06b83c1076e03dc21492e704a908b6474842f086a10c4219848707623b942cf83ab0f3a415c34c845b24ae367c6d2848d050242ec6c691df045a356c1aa884688b7167c3d08771085e10c422d822d0fee12142a5884c88b7056c22d842f0862367c6d28527091a203c24288ce8763230c21a84331dca0eac40a83b1219a196421b445b885e10d429d422d8b2610bc2188715081a4cfc0538227045a010429f8f9c88b315042a2920083970a6c1134195907602144788489032a116c47681cb09d211620e5c4870932214446881cb11ba4a6c40187f3100e12de3138a50839745842b681cb031a229c25b88e48933236442b88130ada1484479445b88b611b21d2d0db05fe4ae20c1c511038a05e48e34085907602142d783a5030611b440588c308b710d421983dd1dca0ec436d4183832a23b40c1880b11a2116c99f418388da060c0bf842f086a10c42198ee51b3e12fc6d2445b89d610bc21984bc874b16bc04283a509324a1a1d2c0850b5e116c28d817502fe056c2178435074a14743c08787093206040ba817f02b610c43b1819d0b7a130e2df84c2874b21542df85c91dd622ec47c86870749146e21a84310a36215446a849901ae06744488533212a436a28dc43508621264934851b0f1214cc0ce80d70a6d146e21784350f06415c28d867d114a436c442449981662344445842f0866126222dc5af08b6021225fc48d08a5116e0fe8195085e10d4219845b24d202cc3998777090e226425f88de88b707f4243819511ea116c456453d842e0edc2df82230f7e06e429e81b68b7f03dc2df45c9a53212ec2dfc0f3003916f621a88550a3e211a2d7c0850aae239477984b7114d15f620b81410445116e2178435086619f422d453b8a3a1e0c8794085810a2082298c4bb08261624111905b038615c412a80590ac512ee07b9292890f10d421981fd1dc90e9621a84310a620e9436683b124f9021641d852b08da15f429d8085118610bc21a843307ba3b9425d84871b3e07842938d5a8977) (ReplayFast.packedGroup 6 0x166431285051f650b469428950839f4a144a5405ba1b6255a02bc54b039e073402b859904fa1abc20685930e2a089c0e284fd021214fc2df8fb50ee6016a13ed28515a5073e2d0879d20ae073402b86af039e1d045d741cf8436073402b86af04fa073c2a3859d050216843cd904d24da414410d859909fa0b4402d8f9f0882211a0e7c5a10f3a415c3cd905108d2073a13ec5a10f364144694819d0f3a415c0e680570b32102470b8129077209f496a854709fa1f447c98f6105263ec213ec5a10f3a415c234854514e9073e53b90dd1335015e0e686af0b32168c3ce80570b62073c04a827d02620a0468f8b0b13762c5c59584411f1e0e643e4427d87d6415c357827d10d6164c38a822709fa04242168547025e14fc7da8e9d0ed6016a13ed057081a21aa0e7c5b100ae168c3ce9057039a1abc04a835108c2164c13e81ce86a31abc2cc8351081a164c38a8227038a13f42a3853f0b7e1dcc40645b180ae168c3ce9057039a1abc04a90db17a24c9c2fc435190a226ea0e7c745145d015e0e6929b0812168c3ce86f90d5e16641a885b10e7e073c0e3863510ba0a0412a84fd00ad16c62d1879d20ae0254230d27515fd0d460e6840906de1abc2958fe7033a04a41c58389077218d440c80010a8e1dec96a80950b621f343b684611f223eac7d68f5f06a2208a3bdc0950ef5215e1f4885690d711a4526485d9096213242bc3e314812156234899890a329346888afe909f2a5c4408bd0909b2b9c4408a4c909702545698485147d211e57890dd182d208646d89210186255a168c82113c907860f082d08fab1f544c742c586360b1221ac3ff0869009e279802680470a4c0114359873a0d62401c3231005198e33286628f1313d4475461789ea185a1afc36106bd0176181805c88871024221461587f21e222efc05f0c2909ae208826a8063177c01842b387b20aca421c3e911f521061ec895c86f30f6c1bc454387f2210a0f8c1f10a85061e1008186907f0fdc1fa8c12907b0fdc1fd83f915e907360e6854b0b751d7e3af898e905f0f6c387481f872e207a400c4e9194d073640081cd13ca16843d38757169e202e18f8cfa9003307c0e6c0951016073440085a10f4e1d5c4178b92901707344054801839a20822fcc09513b5073640081cd07f220f42d0879b0f3a1e9c82890570eae08740ce883f0bf20ac46968c131112302241fc5a10f3a415c69689e2907b20042d087a710771d5c2a841cd839a2c640e68aef10020c341fb848a900307344008c1d13c22bac2d0879b20a2437460893430a8a0e9c603821d106706744444813a1b62f0a400c1cd0b421e6c8288801161e100c10e8ca7033a15144448c4e900307342d0879b20a2283463b90dd161d1c965059285139d00661518018839b073461481cd10260fdc22cd23717cd073640981cd0e4a27945d38d5121b6257c3f181310eae4a6c3c084588e4b204c0e6872510020fdc09885a30f3a1e9c82b875721b60ac45dc472587ee274c17f888c88b30ac441e8c04839b073422c8833156629ac17f8724906722f45fb8725060a2cfa22ccba7115e29e20e6c45914f227941668c33039a1e0460a83970c4a134222ccd310c761162417c30519f51bf61fb82ff0df920a604a8bf690430254517481f87b63c92409cca710234a145eb480f8a8e32ba405c0951969130e501838f13e90f0e1ec8876874b0f741d241bd8b12164c0de80cd0f7d04c62c981830786033406385bf026208921e1c5930306201426181310b7e0f0a00cc3e503f60ccc00c480587de06241084801900a185c400480792be19144c7480589ea2002401c31b17ad20061808599065644622b4cca724ee2f5a1e1d05b078615a43df47e787ba1c3a132c5910fce488a0e6c1cd04c9182603f86f288c7118c30447fb8f4617823fbc0e501c6180a3f9c3511e4d1f9e178838a8fb315948aa450f8b22488a1a1c50f06851f2e2758c5c8ef731ac3bd8ab28b3b16743e547d5964e039c61c42799ca609e414390ac84f33d8c13c8f76854f3e7c78e8f61054e3eda3e9d0010cc640d432e903a8cc71964331903682a308140a8459d8b461e6c828859d21ba301440b8c168b3b167457847d196a21e2c5a347cb93ce205c4ee47c995a2025456147b984d2073c1c547af8a8a289a369c645164d167640b8ae886af16741ab86d30f4d1ea627480948f474cd43f747778eee2c3a0e0c33b0822070439f83671ae6437a3c9c3f507ee256a3c6d14321bd1e261fd83f516151e0e1fd83f718711e061fa83f718291dfe17d81228ef7498c67047798c9e1b723bbc0e7183d1dd63ce87a70eae178a3b9cfa71f6211cc23d8f9f00763a223b5c76b0ee611cc43d47739f521204743476b9f3a3e8423d8e84810f021c48f891302ce25a230bc4e9130512a630b80af09511b261fd879b0d921e9a3b4c3fb05610d7e021835e8ecb3b144738d3d20311d8e1fd840526250f4620b83d08e8b1d1463545698ad202c20e0c1c11fbd1a0e1eb882e8c631a0c318475f89d633423a5cca90f1631323a2cc9508463382392c3dd25f91c661ce870e8e2f164c20b905b044e07140a0470b8cfa3b9a36cc4ef0b351b5e12d837a88470e4c21146d5801e00140cb44c182123ed2122c4410b3a34842604243848609142fe42c5817e18a416246c7833a3f7a361c39d0875))))) (q (q (q (ReplayFast.packedGroup 6 0x202c59e453d8e822f5229dc6af039b016c0e68cd08a631004343848e890f30ac4518c08839b166435a805700b633342cf879b209a21b43ce9057039a1d045e341cd839a14c41f6805b0b3e1e7482b879b209a16642f087410a762e944a784f50a022cf417184868a7714f45d241cd80b6167c3ce81cd20ae1d043e28bd4839b015c02d8ccd0b3e1e6c826886d0f3a415c0e68a8d21062f1a0e6c05b0b3e1e7482b8741039a0fac2d38a68839b415c02d87410df20732298c53b0a611f161fd8437254e1dee32c90cc8a770d6402d859f0f3a415c3a08adc8a63016c02b8531195610dc18f8b888a63015c02d8531163a101c04283ed17d614ec9358b8907ce1d0461687458c8a19a2298c05b0e8a14c41ac859f0f3a415c8418adc8e8b016c02b8745154d1d1e37b86f90e0241343ce87e324da45642d0474587d214ec40a407790da069403b47338fd61b3483846d792de02ec5e3464b86be18de156801c8a632aac1ac8a46883f0e741eb841e812b0ccc04a4137897614c407981370ac604741dc80cd04aa076491841978dee1bec0cb87328b270c64435453586322b4a02dc8a900b61dea1e8c15b031605ec0f5819d07a102561fe809480b71abc02d44ad907a0ac21d3c3d907ae2f02168c41d01e109f63438bc880b7166402d81e9883a1ad20cbc785095901d68919225032d016e07883a70b3201d4437805a839f068c0f6405b8d96016a04ac3990dad01d61d38075039d01de343853480eb015c04283ed0402166416884eb012a103431a81e90a020b8c7d98e8900ee01ec03a862f1f263ec40008fb703ca17443428f1d0f7a008c7ba8f6105ba0d7c96a41e989d64a144148ba6812b0b442758057010a167c3cd904d10da1e7c37a835907da08043e88409012a09f42c9833b248a35cc1b2815b06be0ab43a3912b033a07a403c88188b2713ac942854515a90b4627482d0839f0e9c2cf879d20ae073c2758c2321b6246a0e7c3a70c6e167c3cd904d10da073c13a928514d5073e2cf879d0df2073c94285930b96246a31bc05701090e9e1d384e9250a2fda2d5ccb10b361e6c8268872874f0e9c4008810890b0c5431b43a7874e0fb402b84850b5613a438d80950f364134325886d24d63052325c4e9012a0fb49358c348b5714f42748095266e2e9a29ec32501f61f12242c48509d21c6c3cd9051209a14f41ac886d0fa114f627480570a7a4cdc571453d89d2437499b8bcc890b0fb402b888709d202542428359266e2b4a242c4e90a790e9e1d385ab15650e9e44283a70e8a1034242884b064a192c43e484b8b3e1e6c82685e110da3052242c5ab090a0c948f58545150112162cf879b08b341342f08a78874f015c22c84850b3e1e7437c884d0b3e1e7482b8d19074e3422242cabd090a300222cc057109e2214274859b0f3641343ce905706b2212c23484589097166c3ce905710960c948f588571a11221e192922a910b015c2d58aae8f8b104c82d82230aca1f1243ec0fb1b72228243dc86d151d1f1625d8531038609543e2813d006e084a439c86d18ed213e6588359161d211e1dd8db888b30d644368a4286b3101c68c43518806346202bc35114420d44423887300ae0d641fa845886b325bc01c8bc680af015c423884f06a24a6c1ac487787f60fd46464873908e213c1a88057052e0f741ac88710e1e0e5c91b8bc686b309ac2a3887307f22c6c1ac8af690e721cc38c8c5c8a7f0e841ce8b5c855f0e7429f426b882208041f7826b06760cfc7ef87b9055e037c0e38367230600741b282ad06bd21ce1ec83d7176d21c61fa83f9160521569938c74909f0d445528351108e078458c929b08b20fd464241e187b60fe42cf870f03c22d2a423c46106a2329a29fc397188911861a88a2100ae118414b83510b3214fc1f686170a02211c1718e8900f22e1229fc2970c2e0a5c29f8be7251a2a9229fd337129d121e03c8e8888c30d442308617266e2f9a230c35108c2015c192840b0c5e0d4458c8057064a0d4455284870a7e321486e81a10c531c1471d83e920ae456229fd2af0fae420c5f344878b421e7483f8be6888b0c5422241cd839a29a2221c629063214fa18ec31d16690d46243861706a10bae22182eb07090d4624383508b27246c44e8948890f121c2c9826700ad1c965e5916314c91c8637c884e8a7f0f6439083af0a7d121e3928487136d214618a823f1fa51c9624388510d5e23142d0879d20ae34b4392485190aa121c42888a91429214624388510f4e1d5c203885513a64c8c506485589d2121c1a888c510a2015c3ce905708160c94317928510a9214646285a0890f121c2cc885110df13ac28086350c4a3eca428c4870c2e2142423c599108d21ae4058ac090bb0fec99148518b32121c423c5010c6a234c7d94819a50a2b02406c411221d1f469428ad6890f1c6c3ce90571a5a121a3e6c18b02f61f2607a80f90039121e243877b8e361dce3ce90570e822f5a3b6c817195d1d1638d8a9b0f3a415c23445f9a1b62992243c05708160c943178057064a16ac24384e9266e28f2243c6af090e414486e85f9255e0dc453945f986e229922d8c143028a00d406e4081860602022cec23f00a114fe44080c31bad141627284eb12fd073644e8bb680af141402b84610399141602b87fb185111863578cd080af13a402b83518c6a) (q (ReplayFast.packedGroup 6 0x6cc698858d22fe12a485c48758b8a306c61a859f16d21e6c826831f169221b45aa443b903e21d4448843b0226266a448c1cd13c921d61ed81132686278a40fc54f00ad0b46360830f103e17141688eeb22c2361407981b7011e42bc5a7481f861e1b0440f806514f1207e36082d10b2a06142cf87a70eae279440f8c1490e713a4552443b8a7e10ea433d23717e1113627b80f70b7e0924226479383863f3215fc3d905fe0afa2c0c057145507fe8349269019a031c0ff45138d0e1ccc43641d1860a0e5415440afa2c206cc77588dd0b2a1a44101858b0aae21d4057858103a2144a347ca7310da2992187c30f0f261a3c36089588d1f13d4191868f086e436460783f51ba23012424d23717711e4e42485c510ce251c3c9923690cf171420e8301109213d486c803907ea2e7a424c3dd07ee48dc36d89508d2b264c4368972880b3bcc6939268861f1014488841d080a0c3c34a803913911a561fb8694880b101436086ef928e1b2e36587408d831d542a844058d1e0c8c1ee84f525fa00e45d78b9d0b2a10140c28b9e8d1f0f7427a84be880b0fd436043afa26a00f401b813c86bb0fe442442898f1619f40b8835c81df31a45c882fb051203bc92b8325186e2ac45fa834b87c20a8c841823f0c4e489a1a4c68f0b6a4222160c415036b06d4912428999660a24634429187f2355c3a6874f20a2087c246821c85130a241488295887a1ad2148cc370bca2fd212ec2a30c4e0a441a4825d11210a2617d828907ae0ebc1fc8ae5159e21cc2d486270ddd0a2607783d705f610943a790570f160b04456839b052a0a245ca42c1860e2fd20dec45d03790a5652e924708490a4692f834b04a10a262fd89c684a347a416040ef81de2e42081cd7f0e9d03be5fa81030c6a360c35a832504a203bc6308c0d18e60f9c20290da81df360c31a823f1fb60e7c16c82910a9e03ba128c251224e490c784920b207a3b4c1448ff0850f3b0c76784731d7505661dc815882071abc081428590ce0a14143829d1d3d0a167f782851d990a4645b829505220a4c76642959d620a5480b48b79fb63f8c14e8e96804b3a347b28fbb1f8600942f8802281df04bc09d80ee90cf405c75882891fd9040e17d8103115a219c634487390e62b92456cc69073a32ca455c06f03a5219e4558cce81232b944398afc800f001c433408d8122023400e48ab9966109c3a7905724e9229e0a7910c914b1844610830916e9159e64e913483ff06dc2b38565044e08941e080f70b7e07fc0ac45fd81d603a42fe488d882612ec111888d0285227e89c8f09027922661f2927091230c0c9304855862a215212dcc3704b62e42217c413085d22360e182489117003c00291c8910f17846504885872e0aa243ec17703f121ce11f8ace90e30f74437c38f2471040e6678e2d0205215e0bf821290ab08fc7ea42a987f6418a081ccb305b218946738103087a2c9415483f91035040e42b861107ba21546a78103247121ae56783951611215e1fc8611103521566e88b248c43022c00e4353867623220c2c41521821cfc6c986aa82ef05dc0c2801c85530c7c5c8422f87d20ccc0af867706a619ec1da837b055208ba308c31f061a2d4a250c4a10c7e1884154861084672f740618a9c846308c41198742909f0fa41f38998895f3cfc257923c909b3db486d484b80a20d3c28f483f8c8a12d2414c30d0606273a40cca2f14061a1c51548059ae64bd2400c3ef19ee05e43e2c255042d0f3617f838f06660f323a2c38f08691c2618c832312090c3e18789e10646241a187c30d061e2432202c4050e890b6651686b305b114f629e80bf017a266229ec8ff01862412017c3e3005d0b6616c8a2c82e7052c0b942d98d5a0b6451d8a15144e0f7468487e30eae15444f6853d07f226ec90a89171aa2276a29ed23713b50b665068709141a28841ee83fb0c4a342491b881b0fae0bec186904d13921f1416c82970a790b661fd923707ba34243eb862510360bec18687c5139a0b644d547c593921f1495789aa8e131c2451047c593ca48544ec47098c4a0fec248881b063e240a29ec70910da14f45034709946e48544f4453da42a277a16cc3dd1c0e34b2157c7411749044e15782d9039a016c02b853b0a7a044c21dc691083616548b090f91dd634ec64e8709015a34c2089c1130f8a21c421d86c1872e1f9a21dcd191605044e6448cab163a044c1ee8118855f015c40082d900b614ec1578c45189a0f7440242af810a0abc0d2843b0eaa1a0a21dc9770b3e1e7c37a86c116e10abe63a896f055e10ea402c2af267920060e688010b2a099c16c81cd00b61abc65382af107e1f9a400c2d9039a016c40286af0f8a21c41578800902306940d18b02900b31149938af690030f5c38747c590aa2c3216cc1cd0a7a1f1416c83ef0d22348c44488251a620bb46c9453fa2c212ec77581c304aa121e40285be85b314ec3e2853d039a016c02b8d310c762004408859f0f361e743d3872f20ae1d5c3a5853f0b2a099c77580e105b2121a408c1370b3e1e7482b8ca70a7f4a9c29f843b11a520060428c5f026e205c66947d1a26212123e2c05700b6073466686af0b3e1e7482b874115ba167c3cd905100b64c24653453d80b614ec29e8a990b3e1e9c3ab880b14a914f602d853b0b3e1e7482b853d0f3a415c3d387572106) (ReplayFast.packedGroup 6 0x415c30d87870b1a1a1c99989728f0f167c3ce90570f0e1d044a544e1a1fa0b3652b82cd09c22cfa31bc6371ad523be08988c5103f168440f879c91db1e7437c886891d313a427a890e90ff1c446cb4875926e21b44a2422b8456265a413c3eb082e10b21a8c2f11a610b364a082cd123108ae48184e11379060e27a898e824b105c0c187bb028248cc11540e9802608241b5812506a21abc43f810d10ea23a43fd882701d226a2474c7fb137522d6513837113b521fe35788e910fe102419d88b50d7521fe474887f20a21e6c46685a091d3240402689ba916b414470b8de3122d21fe6868de312151f5674c836886a30dac10483510fa9148629088f68fab049400982090d5e167c3ce90570ff61d0457347738e822b82353c74115ad04961b5820900261a9c1a888290d4e049436046f1a46e2752360c6cb139d1a9e157859f0f3a1e9c82b87571aae1d0456c440f940239fc513436b84121b04378836b09561a9c31a808509d21ea438d879d20ae0dc4600862508d2103c7d98a6f209604e493446a78956016c1b889d686d7004c10486c10de22c8c3b983eb0faa2fac353836b016649a455347738026082436086f10ee62c8a41fd25701091dce3b987d58faa2fcc1f5836b87ca0a8c20181fd21061f5c3ef87e10e861cb482283310cea0dac10647d5810a495c55747798e5a2262378c54f0d821de43ea820900ae495c08686af0de1201e3a3820c8de3167c3cd879d209a1bc4403932710391bc61f584090676385c3788ab2903b17845174807916a03a454747d58d82082400986af080624e494487d5100e20723bcc54f0ef11fde04786208ef724ac01c8ade8ef31b0410480130ef21abc02b92570ff626ec52693330a8e2caa3bcc6af0ff61de457346a785460c0c35387408ef31fec01c8930848b49a45ed80b30c5a09142ae8ca48ee7044c51242fd85460bf492d42cf859e10da15fc0b3057d1b0610486c10ee51b6646991f88c6313a458c45bb8e8228f229dc62707ce20fa29bc645032903a62018b4b2512167c02980e90f3a415c29b429185760a4229bd083091110ee1848b72855f0c341818ad8841f13d449542098252302a03ec09300f904a629b80130ef223bc478812907d2082410782af0aae2ea49a1843b1855083e1048129041e155c5d4420f87d6083a104c12907d21e8c157926d041214ec9a18ba48a770fa499b8657102908260948209055e101c1f485bb0e8e21a437080b302b614ec2ae905117461e6c36c45bb82520824157843b880e0fa431390830e8e2de43eb86e1016641440ad853a855f2ebc45d855d184d082615787a3087649b438685f7080e0fa4104887f128e13d43a3863d0b424ba46b788690dc223a4311802902c223b43fb8630855f4a444af412994f23bcc15781290aba16ea157cbaf06e230c2094c5a10f361e7482890571a520abc0ce92850a9e04a43bd48f195a622ec2ae8aec91df1abc3bc48ed973e34144ad48eb8cbe199425a41a987fe167c5a592890f3a06a437c8489014221a23bcc01315de307c1fc9237174d0ad61fc879b0f3a414437c82b489cb1de495e42b5a082087c82192ef02de0584008424589ca0912107c3e703fa167c948879d0df2415c378820f0d360cc419d82b512b60ffc1da417380a605cc106477b975634345cf453b87d6087410f819d01c207e41b3808b011e0f248b387108a6f302c009877b13ca1abc577853b0b3e14dc474c79d0f360fac204833b0b4e385c53e453b8a76495c993859f0f36414421d8d29033a04a44ad88e580722e7a29bd3270b3e14dc5cf907f0f391dee3bd89e490bf169c879477b8026217c3bd859f0f4e1d5c60f849311230e845a7477b95d62bd41ee883d086e1dec40a485f80262bbc2cf879b0f3a414482b885f1112067482087411741217e2cf87a70eae4c9c608880b16911bbe01c8ad28a6f28fc9938a768877258c01c8bae870b217c1c242d187b20c6489b401385a210ec0098537181607fc2e2854f183e1abc53c8c35174e305495b8c3880270b4421d85371816004c47286af1121004e4f28ba700ca29e4377801318661c062cf85090f391bbe38087e30e8114de29b843b0dde171c47488370f3a1be48438ba691d300e453048e593c2016c60e453788760b4460f40818546020222ec53724550b5e09b845d02f6088c846813e84c3098416b48e38072298a470d2911771237e89186d521c9236e98891bb14c5236686191ca91ab1a7c7ac48d1a1da3c2413f48cfa2a234c2270c4f509c110ee21d82d10d5e1dce3b9859e91972f0c0098c789193344c2cf48c7a6862742461c0391331230613f90ed1a6a4b2a3c3c59f034a1e6c3ce878720ae41c448f908312a522f69488bf0917713bc99b48b792f200e45eb487d881a412c8e580f301ee04bc43e42d5971a0b545f848ada0d2159420291aa90271e6c3ce904d20ae21b44098c748ad315a44bc4875945e495c0e692570bc21fa440fd0571442436c4e947ab8e822412230c1cb08c1186e3a0891a8397162c8e681cb042d163682b83e926661a6c3138bfc8a13415c37c83e910d21b8434d80b302b618743d5443b8ff610ea254d29b196110ee3658bf6861f186c31985090dda3b92168c2d10d82302a168c6c1061e0b4440f843b03fe1664254887514f112a62ab81ff04061a442ca8eeb22c2))) (q (q (ReplayFast.packedGroup 6 0x224c15a8172817b0fa4365803f0b3e1e7437c820d02b602f492a8bd6817b1ffc4a681a911ee252a01fc03914d600e40e0859f0f3a1e6c086811103b60784042803f0676172c2088e1717bd00fe2cf879b20a234343ce905711da2f4405e84f5074646ec1f485d9007d07862a7802283b7070401c81110d5e2f5a0e0c10d01b61dea0c7cd29002215820c1c68724f505de0d6854281ff0c8c4994009a27642bc03681db04e600247b340db81fe10f406d4119914206e40d982670ae2111c07d8417011e06dc15e863681ff008c06d817d0046036c775840501b6008c2cc80fd01fe05dc2a78d310aba233c17482f10f12140c13f81191cd61d920bec1f522c1046649d8b3b2522294a06dc0f1082e008c82582a50d5e008c92a88ad004649543ca859902fa185c28080db0c6a168476e8fb30f3a234c82b81830232063c2fc8a8c831f02f436b418390421d045f7417d804649543ca818302322a3c0be90f2830749540c185a10f3a415c0c7817da0ae1be401192550b32216c37088690c3a056c059836923e61ac426d41198a620212052c1ad09d2146201fc1fd0b3e1e6c828879d080e433424785611a52224c30785f70d0214b43198ee5014a1bb2011c023007e05f408981190d820fe41ee9237118d05f6357803f004603d408c834701d2102c08988b51cfe05f419d8e170d7505f620783711399046608989b506e226aa01fc119007e0194103403f82fa07842cc81191de2070499381790f760fbc100834701d200fc2cf879b0f3a414482b8741179a4c245e1403f807e0ab400e82690457209435a41c1868e03a408c817d03c209ac032932703822f0c08fc11f129507860f0811924ae081e46685a10f3a07ae82b874113a507860f0817d0046167c993879d20ae1d042908bc883c3046492b817d068e03a413593271792070601c897082fb008c3658ade823304640e08023136e274c15d8a0c8233070408c817d03c208ac5338a6f07f22a8c98441e183c24ccc365870117b105f601186cb147a167c999879d0a122b8208cc1c1040e05f40f5822b14ce29cc1ee83f902322a8c820883314c908ae3a087e30eae20d454d41eb83c24ccc407417d840e07040be822b14ce07ac21b422b880e48dc54d417d868e03a40f093330a8e05f45ec8411067613543a041c18d5e07044e98023136e28bc1a380e90816213c3a080390fae415c22d891114060c9417b41c187d608ac0e086cb047229cc2cf93270f3a169c5e8423986b229bc126815b11ee4c9c5e641c184561b2c0e08a732666151c5fe41c1868e03a40e08547047109361f48806847308e49938a6484734ccc5e581a121ba18a428c422b87d6008c11586cb10be28f20e0c3eb0a8e0702115c023040e1b2c5718ad70a622b9a103c0230a8e29249998b2083d70c7c527417d8b3e1e6c3ce87a720a21be43ab90dd02fa20d4392417d91962a2a07cca0121b6273207ac1130b0102c615680f5094e0324058408d89ee02340a2814701f20922093c7411581040617282690a4900fe19d88651019008e011834701d210f41a380e9004649540784025a51e0832011c1270046347c012832f00460d1c074859907d6432c01f81411dd60d1c07480230b3200fc2a383eb219605041038417235615f42b88d3b03ae035403692a123ba0f24080402583d6008c1a380e90b3200fc0128793045500962cc8023007e161c1a380e904720eec01281410a1a05f43ea4239868e03a40118599007e432c115c2830d69063e3a08a72807f113c0c7803f0aaa140c8de420787d6105c101833b243223dc1b28d730c9507ae1a3882701d104960898124824f044c474881e824b04944ed4023804623ba092c113250a289a091d0b12311009620b8db90445008e1a380e90b32008c19d9219031a009435a85951dd620941789222804b0cec20b820307d623dc6b9836521be010c175822280470d1c07480230b2a061c1a380e9087a3bac07086af06a20cbc460802480470d1c07485990046012692a86b480470d1c07484170046396402482230afa03fc2284049813a152c9664023868e03a420b88f100920214011822301c203fc172818d215e08ac2c684f50599008e4788049068e03a420b832f07d6008c8ee83c9067a327425e81410203422c17c4049868e03a419781250e2a038417290af004b1384115402391e20cbc1f582fb068e03a41268085193a34ec012804901fe01bc0114049831a21fa012c5990abd008e1a380e9082e416c2b885651a763274164846f0046173c2dc85b50b6e1f94225820709be138c00080b301aa168c0c6879b009201b482690af10ea048c08085f10c1a00943da8f9110563dba080cfa91f7a04047bb4025a58e1ef43da8f791a823dca011c34701d2105c82d8d3b193a06741f5889b04a60f2438884bd22760da417c804902b6437c31d859f00021e6c3d0879f209a1b9c36786f510ea13d401186850d122db2011d0930166049c2378025092e3e4c98a8fb11f6e008c7b04025a27612ac3ec84e3024e00947ca8f911eb607ac11c4025804a19b48a985d10f6e1ef43ae8f5710623dc2126c34701d21c5c126834701d20cbc092871501c20b9416f82e9215e1294115833f0f120b3219fc33f08c6037a478c599068e03a488a86b488a34b2c7a0424d88a209323c3c9cd10da276a2c6c59f0f3a) (ReplayFast.packedGroup 6 0x2fcc02c8ba702e62f2402c801307ae2fdc0e88b3e825300640b980590026035c0948197035a32420cbc05901ae30d2094c17300b2004c116850702520bfc15181ad190a212c1d2412982e60164094801282e7194c25d84130aca15fc1dc83410f8904a61eb831918720aa460a405984ce228407d85650ae206e40d9825500b2215c00e4119807229b2041c0091ba22ec41fa86da8033046404188bd010600644c44119955a020e00c8083023e00244b3800911c102b60048c6a8107002440b8a8080bb081c3ce40198032020c02e841d0569020e00c8083087a04a2041c0191dd6038421e80131ba208e453c405d80323bac8b081b30836374421e86910406002469880ad22fe0d141f883d28033020c009811907c2017494c81bb082600642cf879d0df208340ad81f9025e117200cc05d0232020c00c8caf03f630cc94c80e117e21bf43a6874f0e5e0aca02ec119010600640b9879519ba006408c8ce100ba332c64784010d0e21b422f8c230fd1017600c8083023205cc02e811882e705cc6578013032e0e3c6474197a52a0fcc4174173802632bc0fd817319d6325c5fc83cd187505ce6708c8f10da411c341411980322ab2041c01900121b7c08c88a101f6111c0ce81b9036605cc041832518ca051409e84e30166168484d85ae810700240418c650352325c6698bf9196e1a340cb41a9995e06a42cf879b0f3a413437c886d25de2f2c0618c8683532ff464d8cd707ea065e1c787128107092409f813d09c60bec2d0879b0f4e41343ab819707b64bf40418c6c832f32ec0d48c7881071a0c0418c9a82e72a0c55c8a91156a0ccc1bf839114b104a6009811fa51e415200cc019102e004a00cc11901f6047c00c81e1032e0c94152814520aa138c3754019823e22840d981b90dbe111c07d811902520064129859f02e61e741fd83f50e41094e43b817387b6167c86a879d05f61be4978813c82530024124813f027a138c17d85a102e61e7475286f907f60fd482a8c4a823f002408f82531501047e45081b303721b7c22380fb02320024094811f150104a60048249027e04f427182fb0252168215ac6af195d0ab6826886d191d0aa61c782a8854b1e54139c00918cd065e0cb826b82e221820cbc0090026046445080fb088e0c940ce814509c6065c2898c46832f00245e0928518c500660cb8cb504e612a4004826b194e2f5c3b18c770032307a139c6df196109ae00986df18a1065e0048c4f02e2141c0fd826b194e2f5c0cb921684d7166c3ce8ca717ae1be490b4253823203ec192814509c600ca08fcaaf10e6166c3cd87a7209a1d5c08f887b152e2a7c1c783f506d90916004896680bb09141358ce104a64a6407085e10fda1cc402e8bf084a7094c670426b848a0784009879502e2170428f850719c9094e2f087ed0e620b54647424583c230cc0f080130f2a05c44308c34847329ac3c587d70e5e2a3c1fe82fd14ad081e82b878a83c3046445080fb064a06e40d98249027906b617f92ba82e716ac0b941a990da32c20b9c00918aa2ddc63e8bdf066605c41ef823f07220d5a094ca9b0f361e9c8268757023e0f6409483fb084221ec2f7412994be2a5c54483f50b2d047e3478a6e81f31e6c3ce904d20ae21b407c408d8162023206dc86523c5013e27a8950805b0f9c02740098d9600b41a380090026036c3578ad907ba04a41fb92e521a9036e01683470012004c573834700121fec094402d805a047c06d81a8805b047c06d8347004605cc0c083ef001204a4201836b0a5624e45a5859f035a1e9c3ab86fd03c215ec46b835300590786922896c823f047c1a380090252100c1b58b4b033a06b44448bc8823f036c1a3802302e606041f780090252100c49c859f0f3607849348367018e033408f833d0c4107864ab82cf1299036e01181730d5e0d4c36580da83530d1c004812908060dac5a5859f033a06b43d388890eae1bf463b41738b3e1e743268347001204a4201817303523fac44441a982e606a407841db88da169a0d4c59f08120fac19d879b0f3a385c2d38a7282e7036c1a3800902520dac35784031696167c0d687a710762f0a06dc34700120dac09484031d2a1fec5e8403f8aaa1e22004c0db0012008c01f81a90302235c0b986cb11522b720b9c03f004606a40c088d724aa043406d800902e60dc456c41a98352036c0048023007e0d4c0ed859f0f3a1e9c82b875726460fd435341db92462b5c27a83f5064643620d4c0db0012008c01f81db15b200e4493411f9fd607e2016c1a9005a047c63e41a9804632ac1228cb6823f0ffc74a402d9026167a004c023007e00240f08353005a0b44011818111ae047c011818111ae06a44548bc683530fe474a411f91522faa016c00905a200fc011800906a6078404283f9169606b408f40098b32008c06d803f03020fbc0d4925524d2235c2a78353018e03349178711011607e40ce80090aba00b49958b6e8353008c01f82070d5e153c04283530351081e0f086cb007e021406d802303b62f7c2038e7f16961b1c5e141db83024cfc7798d6725f20d4c04cd16f006a157404c41c18c4a2fba0d4c59f0f3641446868c7682e72c3492a892882230fe418c8b68807f1b2c01f80db15bd02f64758436807f1b2c535803f05920d1c01181dd017a0fe41f481fd0b3e4b8c5a5879d0df2)) (q (ReplayFast.packedGroup 6 0xf5c02741cb87fa0bf20d9c3ed08c106b646282d882df0fb40e5416184123032089c1dd004503a61a380e8822307740e6405b8956016a05cc1dd0225014e1fe837c8023155c008401786060d2a008c0110d962fc2008c0110d9600244a884f500a5004636580110172074400b83ed24d6495c08883e325b62e9a088c5c1174902e636580170d5e2fda008c6cb0222004408f8a6a8023002453182c707d24d0c44181fd002e00444a484f50b4235bc3ce861f0df2415c434820d11b602e405a81610a2e3b940b785610946039432840118012220c00b810d002205be3578bc080231e8c16383e9049a17843a385611a5205840b7801110d1044636581e080fb238c48e405d8c4e09ea00cc3ed24d5005e00b801917ad005e1b88019002e329a00cc8a90031014e2d0807d0f3900660048019002e2edc40b855717d1013e1fa931e80330b4400b80190e821f843be86310b35005e0278017116d013e2ab80530032013c41b80090f4e1d5c08883f900b904463ce905700122b543c58ae080fb415c5dc878b17e101765dc83232551013e029801712a6013c004805d1291013e02785a080a70b440d9401d87f61c3a00bc0530bf6005c0048caf102e313a00bc053079e0eec1ea88d702ea4aac06885fb0b16006400b83f9003a03843e4821f25d24144271874d084a0bec03e814701164904085401da2ce091400e84e30116435c17d813c802f014c2fd80190012005c56a881715c1005e00c80530bf60f3c1dd88d702ea4aac0688017022200245908af90cfa06b477340178f92005c122d1670c4204fa11cc6d315dd06ce0d9864d0e9d06ce004801903662be20a5c59f0ff61e6c8288d290f3a1be41f29303261e03040a5905103fa063e2038231031d014e2ab805283c3006456f41d180122ee20dcc39b19e905de1c78176836716a456441ad87ee2bba088c2af0a69014e0048053022206b42cf879d0df206cc5ec9055176506ce4409303195205c462641ad9536044608883f90b3e1e743d38757035a178c0d941ad8b3e1e9c3ab8019001206e49918b69063e2cd2088c053003204441228238822300240dc8ad508862bda029c0530b3e1e7437c8111035a0742088ca9b00a7078412983f9095606cc5b492e30b3e2d2c3ce80530df2410c977905502da057c0508111111e1392129c1e100322924122cadf0b3e1e743d386f90eae41542d48aca8473167c00c82078f3a415c2dd41e183c20fe42558019001206e45b492e30b3e2d2c3ce80530df2410c977814b00520284088888309c9078600c800915f107460048c4e83670fe41eb859f0e1e1e9c1cd8757036506e60048a6305a229020d9c3f92646293a0d6d055195d06a696b8411036a00720cbca7f12ca421c5da41738152095c42140af863614da041c4590e9900662ab801880b30f5c154401982e6006402c80af015a020c6e886af0c2e065c6478caf07c60fd494286db12a5065e4c28be9190e32a418b8d3682e7020c0048c64815f02bc00c8059010645840d98eeb0b7e05fc20d859521f2095499f88a9195d02be00c8059015a332c041c083003201640568dd10d5e02bc0b981970ad20f74185878121a9065e61485bd174d05ce02c80af0d5e3744041801312f2257c4a881ad12e102be00c805922c206cc77585bf011e106c2ca90f904aa1abc04180130066138c19381468107006402c843d015a185c2cd879d20ae02bc01980590d5e0024627913f0e82020a057c617032d02b6116804b015d01660d4801902e602b402c85c7195e0fec43341a9815a33820b9c0ad0032012c0b981a909d6332a0d4c0ad0032012c02c86df010a00246708c6507c6035c2d0879b0f3a413482b886d0d36321c3168bca82e70164056801900961b7c0428953130a436c3eb904d01ae1a52056c173015a01640d481b90c2e00ca06bc6530376035c2b2817f2566084a0dcc019001216643e5859b0f3a1e843d390570d9e1d5c0dc83ed209e4b5417d85010c6a208c7b0866f202a0a4c5af41b9801244fc0dc874b21b62eca0dcc00907f6435426b831c8353065c4c1855d0a09065e019824482e7153c00c8059010a141c0258013032e012c955858b238210a406583b7036e088c872805f03f105662a7808480974aac02581b30bae06da025c4170afa089c0ba804b025315bc0ac40ad825201643af8033015904a602c80190a9e162c0428507025205cc0098cb5239a065e0ad851e82e7180465a4129810a141c955858b001210741d381290ca6035c2b8801318720fdc0b98e9b12ae1ba4151878b0cfa00cc28f834f0fbe0944271872d0c3a0afc26e417380120e9c98090d4825304a43c587e30d6e3252094c009074e25ac5e08c4b062e3f7206bc65303761aa202cc01901ae01645f88cdd003201640b98ce10e820ab43eb405980320164116812900262f9c27480328253006402c801301ae04a40cb85c119c904a6094801902e60164009822d03520a8c0dc8c7707da10342168b6705f6167464241b9845a06e43438ffa83730dc466841a9803205cc02c8c150252006402c8c1f07da10340258c390a26067426791cb02fe16fa094c01902522fc40b98059002608b406b81a9192e30ec669838f074906a60b98059002608b40d48c8f05fe0f5c1c782a9074a335a0d4c3d7187e305c154831116a104a600c80d70252) (ReplayFast.packedGroup 6 0x214009802305522d6c09b808311ca020c27a8023003a0a24026803f0222004c1a381dd04120fb488d858b0ec20ec40599293054a48aa041c01d0512095a00ec023009a004c15482b50ed21d3c37c889d010600fc0118111026e013400982a905a20f3c1ea801d183d0b461548023026e0134009895f09ea168c3d387570ed2307a011c13700450b3e09b8a78856b04dc60f42a9826e0ad2052c757014904de3fd8136847306ec1c54057837a015a0d9c795036504de0268013057e0aa411c804d002600fc15f81110b1604dc8e6815b0b3e1e7c37a845517250b1e01c8bf68473013400982bf04720aa601f8c5b156508e601f82bf022204dc92b898e826f0afc0268013026e083a104c40d0b160fb484991cd0f22237a074c5471471013600882c705a208244d6804d18b628fa026c2c7002203a457c82d505520b1c026803f04720a24587423987ae0e7411c8e40858f0b4410483e300460b3c02682d105520b5453c8407051208241638c1e85ab008c168c7fb0553004407482a907d20afc16682cf82ce0092154c03f05522aca166c03f18d50b1e1eb871880670a2401942a9809a0044074803f05520afc635803f0eaa12b215fc011007e28ba154c289041f00fc65a404d841e0aa415f804d0ddd0afe154803f164d083e154803f124a24c42f087ef0efa083c2d140f1807e03c2154c2a904ae00e45d342bd8df20f8498e88930cfd0ad601f8c38855324e412b4283807e2aca12bc95f0ff607ae4c7803f801200fc2cf879d20ae1d045dc41cf80722ee205cc01113e900fe05c8c5b055202e41ce8307007e29aa05cc01104ae02e406e828324c607ac51440b981720a0c0e782af80222442154c6af007e2a6a12bc011136e02e412b8283802200fc4d242578eea167a0e7c4f5064617542d040b98d5e0a0c2ab8a0c807f00fc00c81cf102e02e42ca856d04ce30cc1fb88668173073c05c839d04ae151c15486bf0fcd0aa60e780b9073a1cdc2cf87a70eae164c2134257902e2c8405c81cf073a0fe43f340b9807e006400881cf0d5e02e42ca856d04ce008c1fb88290e161bc20f5c547145502e60e7826b07f248dc00881cf137a0e6c3f3403f839e00fc36182af0022073c384803f1a6218ec4e984f5005900fe0e782af002224441ce82a9017216541eb83470d5e16642cf879d0f3e1e9c82b86f50eae1a6434d84270c3a0c041e881eb0aaa00fc12b85030fe63d82154c30705510abe15781cf00220ad415e826b041e0e7421c42bd92020eac49142b58022073c15a8709119a211215ac7370567151c04242af839e0abc1358817073a0c1c57042af87ae0fe436d92370553205c4a941cf839e151c14141cf855200640088599039e165420d856d04ce458477590f911ae053c0eb827b069211342af41cf85061abc65886af002228342cf879d0f3e415c37a87410d5e2b6459c839f039e01fc2aa8bd285071abc3b641eb83d6034c157817b05050abe29485550aee140c83e42ad8eee25e2154c6af116d0a96070877e852700444d5422f87fa08ba144d257003109ae00889b6843344e4907821884a71be42d742458b122cb2109c6fb0dea11520f5c5552041076689c920f0425052e85a920700d6088a09bc39d07ee1f9a06ec01101ba00244fa40dd8032004409281370ada235c0ad80dc826f04dc09280110d5e283209bc125087a004409b826b134904de0088a290022279414484ef026d0496092801924ae03c209bc555142d04960928011026e09ac0a5803303b207ac4e98619140507ae0088a3513b622ec2aa8a1e83b3006400880f5035a13dc4ea88bb143106b619282670ae2159445080b1097648ac0e181d90776092422781912116137a0a5c01113ca20740f587e8826f00444d24125802226945178253096203e632f843681eb03ec192888c814b1da454d401d873a007202bc3cf076e235c06882d68067004450640238022279200cc0190d5e015a00cc01101ea004401180b900ae00cc07c8325081600644f989fb014a1c6c4f782db0f35006605c80110f5e015c07c8019006602e4008810d0a8a268c0a589d081f3004401180b901f227cc4fd87a9041103e605c80110f5e004405c8033052603e429d89d081f3004405c87a90525015e00880b9141a004402b8023017222a44f94057802202e401983d70a8a06b445f89c28067004405c89b7006603e4192805681f300cc3578011017206b412282930b421e6c82685e10f5d00ce00880b9136e004401180b913ea0a94154843d002202e40d68581024a168407c813700650aa605c8011048a0aa400880b9048a0f5c0d6829307ee20a486b42a58022008c05c82a513e226744f983db26850a9600880b9054a0aa62a28a0a854b004405c82a5035a16843ce87a70eae15148828427063e270a152c54513450a4e2a289e285130f5c25f4253984a28ba019c0b9035a00cc05c81ad04a500ce05c8033144509ee2ca922284a700cc94289d481bb218451440578032004405c805724aa27d202bc8a101f6004402b859904a6327469d80dd0b6204f424e84fc84a7004405c83470c6a06b407d922b0776227c0c8863b0172094c13d89c3062a00b213dc62510a22712129c0b913a509160748013135d08363228c1e83c30f5c182924a817b0f7421b80bd093235ba0e8c62510dd07361f08288809f)))) (q (q (q (ReplayFast.packedGroup 6 0x2400980d7003a009c6c18033254e039e00487e30eae26045fa40a5801202943a740e3862e18b405f884121b503760048ae5065e06e456740bd80120f5c0bb8c928027156c009401f9eda1a62009c009002602dc00f80268173002400f40b7801231a2056d1af044e021e1db8d548027156c0048013186d013e0048cde803300245fa40138032004c20e86b507ee02b46e88eeb01c2021c1858039009e1d343978d310c7644b42fa80af80122fb2043c00907ee0f8c4c38975061a0742009c0090032016c35a82150026021c011886d0fd2029682b92b0810f002465085c11931004e1f6904f00264a6202dc0090d5e32ca01cc009192500ce0048b248033155c0198aef0032016c185803300721ab441e841d07c6021c259832b0da60424705825d15bd021e3a6874f209a415c3c585e11655016e00c803300721ab402d4039801235245948af3125e19f418592c910b100ce2ab83e3003200cc45c83f9064610943a790570f1630ca019c55b001200644c889610f1600e43f140258012039c61b401980661acc60f80330d66006401986ad004a2c4a00cc0330d66006401986ad1a9a32d203ec6270c4a2f5202dc92d0b8224c200cc0330d6600cc0128018806700240198b1115e608543578b290b822cc2019c0090066308410a86af187a31043c587d7209a21b460c83291059013631383e3016e141c16291d90766090c0d38163029900ce0048033042a32ca019c009009a039c1f1801d0d5e00cc3c587d720a2413496f8887081220b417d805a806700240198cec80b7002420181fd0fae1f8c828904d0e5e08840ce82d30e920a8c2f08c02809b00241f1897b12c208543578991132a19f491085e0807f002461b40398eae07844a14033801202bc5fd402780122632012c30106561a740838109041a0ab478840238012339a00ec00919650066356897c8027194c2b2876110c608e2008c3b7044d00260048013003a009c14b802304e600cc01283e900460074013801300720a5c00888c9003200fc29888150c4e2eec0d68bb08023004406e89f680730094019804d0071009e0118af9004e009401983e903f600740868013059209343a3816502ba21a403a86ba809b12c407c8b86804f008c05c401d809a01f413a805b0046007427a8d050b420e8c5db879d0f42187437c87710dc221a40ad80b3015210fc2248197004e2cd203ec02312cd016e0268023003a167c3ce86f90dc20044043929117764ccc4e5404d8046007403e40398046313a019c01d00462a02012c03f18d6008e0098023009a009402d803303f60f842cf879b0f3a1be444e8039064a02942008333219a1d0c31d82a1032209aa052c011007e26c40928297140900e62cf879d0df2415444e8011007e02f488281250626283c2a38a108067016c012804d0046007400980390a6200cc14b80a4806700745574025809a008c019810d004a038c0868025080e004400e8013133e167c866928907c61e6c364863b01c20ddc4d082a1243900960fe801305920f84012859f02da057c3cd879d00ea094a071c01d264e2a3a019c04d002200fc01983e1023e00942cf81670f36282451a90511a1a03a2026c023003200440868013059200fc02d804d03f60f842cf879b0f3a1be444e85af263a41540b6815f00ea038c1358125052e06b451840e380260b2408681fb07c21e6c3ce86f90b5e4c740b6815f00ea2274008803f017a04944298271142102f613889b280eb41440c7404d8026008c00c8011007e16640268075017a03d414b84f7035a157a05ec01d014b081c2cf40758026008c026832500b64abc35d404d809a016c00e859f014a1e9a026c0110099016e0198c5b002200fc2cf879d20ae420c4ed404d803a269201cc01d151d008e011801d009a00e41f0859f0f3a1be444e85af263a02cc0ad88150a7a187402d929102e6274202dd0570df222743d54039807e013401183e30b3e1e7482b805b00ea044434c879f0dea00e434b839f00f211541aa8555013a3a4a01cc01d0072293a03ac01d1185016e00e861a809b155c0114033803a0a0a011c01d0b3e1e7437c8023113a4c7482a8011010e421c4ea4023803a205c08c891e803b00cc02d83fb004600740898848806700cc144804c80b7008c00e81130599013600e81130046313a019c023003a044c0e78023003a044c4b3402380461074078402387c6007440b804d01e200cc01f81110b3e20543ce90570d3219ec33b8023107e06cc02d85470ee5016e2cf879b209a41440ee805b03fa101c2b08d2924da1c3411880e3033e17dc307830e8047008c01f801d022203c4019859f0f3e1bd4026858b16b6473401c815b08aa2cda011c03f003a04440788023107e151c03a402381e2013403a85550072004c01f801d022203c4019859f0f3a415c1f1804d0f3641442ba807500461a643cf86f507da0a242c5811303ba2b6c03d8219024e02741cf845506aa3a4a03ac01d07da004c205803f0222162c08981dd239a1e4403a4083873e3d6a026c0f10512167c3ce90570e822542019c20f006600fc1634033851207aa00ec011003a00e44e9402387da173200ec013055e0044011801d136e0a5c5154023857e0abc008828901ba00744d983fb246e0a4a00ec2bf017a00cc1574013804601340098c5b059e0074144804d0366) (ReplayFast.packedGroup 6 0x2da034c00b010a069408b91cb081a020411385650ec2448403488d904ee03c412d80791ce9020601e800b010a004c13b83ed0ba60b8c040811702ee00e401180f10d0e0e6403c8eb280bb083402e826a822f002c053c277004d020601e800b010a004c775916100ce03f416f8c9d02a2075a01ec11722c209dc01e83df2396038400580a702c609c40408356814f09dc00c8277022e4584011831b022e472c01e916104ee0f7c0708195007d00f608b91cb081a089c2b28761014e133c01e83ed0282054416f922a822f002c042801307da072487581c90386172431a81c30392172413b83a30016072408d81c30b9209dc74685011dfe3ecc08b80268237002c0428013038607242e482d904ee046c99f9145074618d4090cf971d1a0794790411b82360a6c0e48247001602140e185c904ee18d41d18ee11b663ecc8928271067e0c141f38507095d046e0e4800b0386172413b850080170fb400581550236085c2b291ab026648aa005c00b03be472a005c00b018e033492b8277036e077c8d58eeb0aca47340a7812103ae01b421781390ba510be0a2832502120f7c1d186351fe20f4e12d803883bf002c09585d2801710341f68211042e15948d5822701e6002c0bf8c9c8237103413b83ed0976055410882170aca194c8d5822701e6046c0ef803701de051a0aac3ed019a031c2bc842e82a310341f6820102a246ac113815500160f4c2b591cc82a310341f685650ae605448e64443807205dc1c980b688733cdc7d4852f05a110de1f78b808867082418c821883a30744219818e88630b041a882c70c4a0024218440f8c4a3ce2202c6630fa6197c333903c88030b3423482c6832f18940cb43ff872207321fec3dd24710fc61678d0d061d0f960d185f2801300246a443e380122ada1efc0092485096e004825a87a3002445240ef801203ba1e6c00910d50f26004861085b3002416c4233801208ca165c00905950ece00484c8874f002496143a580124a921d1c0091b050dfe00487c086fb002469c4379801245ca1bbc00923090dc60048d6486db00246a7436b801226e21adc00911290d6600489d886af00244b0435580122eb21a8c00915e50d3e00489ea868f002447e43458012333a19fc009130d0ca60048ce8863b002460c431780122a52189c00918910c460048c8a861f002463d430b80123282182c00913210bfe0048cd485fb002459442f7801228ca175c00919310b6e0048cb885af002461e42d5801233b2169c00917fd0b460048ce2859f002465e42cd8012292a163c009163d0b160048afc8583002458842bf8012284a15ac00919590abe0048bbe855b002463042a9801227e2152c00918dd0a4e0048c52851b00246394289801228da141c009140d09d60048a3a84e700244d3427180122552135c009179d09860048ae484af00245ee425380122fea126c009138d09160048b96848700245b0422180122d4a10cc0091689083e0048ace841b00245b5420980122dd2103c00914e107ae0048a9c83c3002455f41d180122aa20e7c009150d06e60048b9a836700245ca41ad801229720d4c0091715067e00489428337002448a4197801230ba0c7c00914f506060048c2082ef0024516417380122cc20b2c00919b5058e004899482b30024620414d8012300a09bc58f20de2d34147412780123772092c55725c103e62c28cf681d7139c0cd40c581f20072051c3dd21e24c341bc84d10e9a1d3c33b867b0c3e189439782310df21b840af816d069a1d0c05180c50dba193c35c860701d60c34321826081f300242ad8c690012156c077811f001204945388a5d01f20c64313839b1dd90496004801905764b2425c411f801204642ad8c69001210f477580e11ba203bc0048d4f0aae184477486e91c92379a08cc55b0d69044e0048bcf0d0e2ffa088c0091662178457940f9801229740dc8a7081eb002455840f180122e42074c25d0a35021e0098085252e021c94a40e78066039c072c009256231a206bc009177e1ba45fd40918012024204cc0091989007e0ac8013803e004c83485650132105c202905a8133007c9348ef325f2359c1a98181013102961fa804d8cfa1e62025c8d3051a24fa00fc55b001231a4026801300960fb4205821525aa1abc31782fb014a02f406b858b21264734059815b003e038c313872a81c7002464c878b0c4e1f4200fc00907c62dac5ca801f1735035e00482fb0c6a360c06b823f24063f6c1c88c8a81af00245b58b9b109a2e2a05ec00907c62f3c5fd8c03003f19f400f404d8026012c1f68215105a4b5417d80a50d5e035c00c804d017a002411f8d8301bb18d47b2404d80120f8c41682fb081608545678b95173621e43c58627080e1f5c3ef84b520a2413439686410c7a1a8434092d7036a17245c5804d0356039498d40bda1264aac06581a8814b00241f689911286255411f83df0cfa1e2c31382510fba1f7c1d987350e5a0d6c92c82c28097029400e80dd0012004c071804b1aca02f41918b09071e1ba42ab8b2881c700240748ccf00124a2c07140e98012360c1f18bcf06460e3c1fa923881bb029400e800912ea0fd41c7895506321ba42ab8990814b004c208801d01d2009c35a82c125ae0ec405282c125ae0ec406b91c1241e0372052c3f9003226043a69051014a0874235824481d3)) (q (ReplayFast.packedGroup 6 0x3d401180ed01e1011e2ad8101008e0164024810880b3011c08080590ab60324047805d081a1e5492a887d02960f7c0f98e6b0225023e045808f03ea07dc09a812f021d0326023918100b9011e080855b01de011c04781f503ee1ad420691cb085a089c09485be808f011c02ec1010231011e2ad80ef0202016420687950296011c27e80bf028a03ec1ef8109205a3b2423d9036808f01642ad8795081a052c0778101008e033c06481b72396089c450812d0b7e15942b883df02124b3c2ab81b5022648fc299805d080a08ea023c0590ab61e54206814b01de040409e814701e603ec1ef8109008e06dc2df8113099a10342ab91e1036a14cc02e80e301ba08ea023c0590ab60404077813d01f604241ef8795081a052c0898047008a413c0fc83d5037614cc071827f06ee037412182191fee382c12e4113850e044c23d8475204d044e8188481203904060be843d1ba236142ad86af020209fc0784101887a0c9a07fc24909f9038e1aa822110aa058206ec3090606086205fc4e706890246356809880b3026435680ff0132024432280e300b2067405f80dd13fe15242a98a1b14321a94343873281bb037407f809901220fdc18683dd0202473c210410181ba026404880e307ee0e5c91b8bc481ff2f940718c8301ba02fc25b8a1e81c703746638099082641bc0708091061a1a4c1d4850a80b3037407180990b1e089407b82270826331c07f85851002152462b8c7f00b2330a07fc0bf0132163c2a9822708260fcc63f8aa1198213c450b40e38132024418680dd81321acc65140bf8ab6026204ec31f1aa50036006858f0b0a0e0c0bf85bf0f7d02463598077a42a01dc2a98c3280ef01dc2a49215186901de35680910a0e156c90a89e518721e0c4518077181630542f38a7911220dca048d215183d0206313801880870fe46e3821e80631a7420e803114d60fbc048808103fe019468f82d9013a1ad490a8511173e2eac0d28042813b0f742854043973e2eac5d48687008502061f783dd0d3a1074042850b0d6a163c2c28511010222cc0c38d54812300c453583dd07f61074048826115c649fc4d5850b15a602744918323092249ec56e86870f762b5c20890c1065e2b04783807907423a8204ec26124fe26ac1f783fb079e2b7401e8d2d0fc6206c3ab8592812300c453583ef07ba0fec2858091013a124c212876f05f602fc1a983cf05b203745d58ba50aea1c0c69640dda55e1f5c6968b3c817f02fc1698e7f04d502fe1f7927f079e075431a82d9072e2f345e381a3081d02761ee850b07de0fec3a6874f20a2413482b821d249a34b40ce809d1fbe044c93f83cf17d6204416c409d879e2e92048c3dd0a1600c4535869d083a0214009809d04be1d34828904d0aea1e1c04889c880630f741fd8031017e038c56f80dd013a1092071c0bf15be0f7428583fb01ba10943b782fb1666086495786f70fae1b844348d2d10b6056c0598b3d0c3a0da48f984f909b5037619d874d03b61d3a05fcbf3017e0c7c59b8e7f158102fe13e927a810310741808183173d00c60408031017e485400c40bf8bc22e9a018c3fb0102021492686a30d021a1431e81fb07ba0fec20e832f013a097c773881b0e9a1d3c312862304621be430386e10eb6056c018836923e63dfa04ec31f01fd02061ee83fb0d3a1fa43f890570eae216c2a884250cca0c7c32c83231266020490a821881030d5404084f9098102461e3825e8107059c10986e080871ccc9264021807e02ec078801900420c9417d80b900860aa43138d05039e004c3a080850fbe1b3c906854d0595010e01080b9008608fc7ad8391017e020c68280f48107020c048828281070854041809d01c502fe1d180dc813b02cc05f9093267e0ab417f831102b60ada048c00b0856102c16c82a906d6189c84987910166121435787270e5a09d4828904d0fbe38a4203926d0f1618ec17b813322360402041c3250026162c04291cd02ea1ee42e44071801603d2010c3250086054405c8021058a0244041402183ba0c94021913b0856102c038809d004101c68e582e504f100860ee92cd04f2080c17282dd00e200820a8c1dd02a202762a5809d2275054610d81dd010a068c000827922760b9c04e8e5900c611bc24e849b092a45e40e982a70872196c79d414182020be205dc0bb007d04ce17c9281071502ee1928026808704cc21592d5008602ec784920f047a189c1d18207055e1a5c12981cd0cfa39cc0b8829d1e5102ee313821880870504099925d0856483c7848121017649746da8f09241e010c10c8359050a07e498c82dd004102ee96a8f0924ba08f417d8151050a02ec0d64151a4ba36d496a8f09241e010c98c82dd004234140fc827282830c940a0862704e105060998325033e3c24907925d00860a1498c82dd1b6a10ac090802103f2066a099c325023702e401340bb81760b0c39687df2105045e1ef84b4814f16d46f540818c4e18945d240698c4e070201ec6250c4e2b72005c00b04ee00f409880ef0ba500f6053800b04ee05bc1d18635021a14048928fb2801709dc0058085002605dc040800b010a00f4034819d04ee045c01c408180160214009803d00d234ec040840d04ee350c2ca802280d3002c042801304ee046c0348176823700f413b8038822f1a1c5ad886d0fd61b34838804f1a3e) (ReplayFast.packedGroup 6 0x64a0d5d0af01e104be2a386ad0a9e046c01a810f012206d4097833d221a06aa0dac10f0a9e151c04884150e7e071c45381aba3a21daa097cdef0d5a164409783b706c21ecc13c80f0825f1e344028540821f1ab4050810380ca046a050c6ad0236153c35684fd0122056c35780350a8e1af4087813302f2062408180bb218a0282081c4fd012202fc96986350746408c81a84811d8d028605f8103107202841ba8038821f0b64218810f07f2074482183db0df21d3c097842482530c7c18c830d166501ee03d8090821710143e981290fa6196c330900a802b0184846907703a5003e00a800f021504e62738090813702e401386b5111214ac01a85c3045601b4894800101361f6c9118565213a06d40d587a5027239ac05d41b5837a05f41d0814a81373c547be81e51d02026c24d846f1efe1b147c541ab8172009c01a81a3035614ac35a81b5037e0754911822b0ade01b489487d50abd06fe0488f3b1e6e197432a865b1e5a3ce479a84cd0276029c232876a836b1ad40da80b9004e13dc35a852b006a07542e1922304563834036912924ce0da20dec17d07ba1fe20d5c1a30172009c01a852b0d6a06ac0dac889035b0dfc79741ab83aa2094036912900da1d9c3ed8369027a346c0a141a7a13a4624179419f86360c8410c408394d60864157808306b1035682d8227075a035414d893481ab34ec64e80d4833b47cc1b2407f80fe0242061c16101860afa0cbc283071e0aa205dc49f0176024204cc4410123026435980911945028e0fd9105014502460488197198d066e1978e80832f0fec91b8be082e30e64621416182c20e841cf829282c308241ce824281bb058413982a902e20bda050c0dd1eaa3d342398f508087437401c4029834200e2001c3f903fa0f74021848b084a372c40d8ee70e9a1d3c30f905104621be410e88690356069c050802900061224301866b11720aac37683b50e4619cc1a68338832b485401a4191867610241c2418f87d62c520c3c2410cf218ac128418381e202dc11f801882ff08cc15a417d83d60ad4457825682df0f741f3825680cf45840338eea82c7058c14983db039d058e1eb83e103d50096012803282c30f8c05b413387de080419d84150dc6143c8da83890c0a04cc6c3415189f2149c26d40dd81ba11f423b8f4a825b068c0d28b048253401c32b900881630c94208862f01621acc07a40b1864a02c493583bb2436038420883b9071206740c8812d02524c6c382905721061acc00c41298d6604a2096c6b3006502c619284110c5e1fd493583b9070e0e24178889f02a202c43598161075e04b40b1816f055e0c5446a416f873e3d6c78b823f02ce29aa0b1c2a9088a0d620b0c1bf036a1fdc09e41518d6605420aac6270c4a2cf20a8c0f1064a49ac31a83a30fea10441dc838705e2227c7b28f8705163e5a0a5c219035a22bc0d4413385da46d2096c219049a06b47308242823f02e405b41038206047c81c84712051047e23b84732049040e817901f08fa40ca074c3230da1035e1cb839d0625031614982db08460c3a046d26304e6108c18b4071852607ac93182da806b023401a83f7008f48dc00c4035818a01c401a8355008e063c0ff834f096e0c7429f86b4808f01c41aa923700e20d5484187e1208a031401a836d0b8a0d3c8b1804705ad031601a807107a20314074810306b20d5412b82af07ee0e7427f80d714d606f41d1863502a9040e01a801d0206189c01a80c500e20f4494d811f096e0c4a08fd29b06da0f9c09941038c4e03a401a80c500e20f4415f834f05524a6c1fb8871050503a6062803511ba1ad2062c11f006a01c41e8814b018a03a40818181052607ac1a582088207189c096818f039e0e7408183c281d30f9c1a7827305520afc1fb81fb01d1052e08f862702a2052c01a807107a208b446b9161046a327413d834902a9047e0a8814b006a01c41e8835504ae0abc1fb811f045a15b41ac839d01ad047e1578257023e29ac6a9835882ab03bc7c341518c6a0e8c077803500e20f447c3412f861a065c097414b806a1ad2099c39d247104be1ee869b0fc61d5c2a8880b044104b61ee869b0f861f8c0b387570aa20582061c2a907360932046c035003901c601a8294808f1554023403580e20064046803500710236046803f01863bac07092b50e5e072c07840c3807e0f7c0118dfd2569023614b843d05a24adc0114035a1061f8482283e9025a008401f91eb087a228422380b7006a070c0bb8167011a082c0618344825b420c3eb904d0bc204a63578022823319149378e3b1e1e12343f4411394ae2e345c789c516e6141c265410f83d60ad416d862502d21f0a080c3a101e103fe24a918c81f7149c45340eb898627f44f840e38b860e3205dc0bb0eca239c45840dd9eaa3d4c2388f4e819f0fe46e540c987ba03aa05dc765017611fc2388ec081773ae423c901a80b316fc8d74047808e0162047c433063e0c5412b4049855e05341ac82d316b609aa01ac08f009203bc35a80fb008e228401a840d108e10b201ac8a101f612ec0e18035028a03fc09e40358976099c2b8856501f6103491583bb0136486c179803500761f9484284670286137c27e408f809204241ef80ef1f12037401f405d8c4e1f0a02cc01d02ee006407883a1060d012608686b5081a002c82580bb0032))) (q (q (ReplayFast.packedGroup 6 0x9841ac835d05a505fe03d81ec805300d4014803281df023408f80ef00f6059c0f3810d034a0aca046c08d04e60bdc93182a8811b013c0468313039e047c37280270dee00d482890dd05890236046804e82e3009c28181271f2504ce7d38f9f02663ec20a5c6b302ed04f651781398d5a05da092c1831eb10326064830f07260a4a077c393073e0832076cf911f2604f474140e780b6039c5b1839316b1039e4fe817081b70b1468683128027004c04240bf86420c8c1044005800a115a057c6b3005902a613681251a65015603f86f2808f0aec0018bf2805b03bc023805506a602bc05482fb074600b40a5855d0fbe0244367866f02720d1202ac055015e006405482d9074618d401680351b6a1f7c3f0872d208a458c05f8009246d02fe0778047015e00641ec833b05f6104406d80f4815f006405483a3006a03bc02383e70d361f7c39680bf06a602bc929817f01ce14ec35781651132078205fc0a9074601541f3869b0fc241143ef872d0c6a36d4077804706760bec05f8021030203b420880db87de036a05fc0a9074601541f3869b0fbe1cb401a80ef008e0cec28a82c90cea494c11e80bf02fe0fac073818f0296222c2018669032206ac31d850f225102fe07783ef01520e8c1f3869b0fbe1cb433a823d01d6011a028c0070045011e0288047017e00d416040bf808e02fc01a83cc823309ac1ca8218817f011c05482fb006a00f41b883fc808f0144023801c80a302a401080350232039a015c3e70546100c0fe81ad0a76436c02887b103720d1c18581870fae19a4015872f09421d0c32180be835b1cb43ef90da81cf039c20082c7059a09843bc87de8233006402a80a9074603c417d802105460f9c34d87df0e5a1ec433a802b03fa100c3eb87430e5e08c40c386690c7e190c01c80bf83960cd419b85fc8153020408c80af017e02a401a869b0fae41340d6825704c249bc357814c835b04640578035035a0de420186af058106b605780bf015204640d6801c83571f8482287d7209a06ac334864503c2456c13a41ad8d361f5c82682c9006a1abc0d583df0cd106ae107926f0371046605780bf006a043417d81ab0c4e04620d5c35b04c20a445354119815e0fdc17d881a815f02bc08c804787f2011a08cc021003903b60f5915b057d02fe03280ee8137095c13582d304c210d4535405580aa001c04d80210a8e04aa054c3e907ce29aa04dc19700ab015401a809b0aae02fc16d409b80aa026c01a83b303aa06b202ac6af004203bc1f5809b006a04341bc812b1a3e155c1d380a9047a0d9419880ed029a01540f040ed87661bfc107826101da0b3204dc03501de026c01086af023204ae01a825305fa14ec16a41198aae1482054c0a914d60b340f086750e5249ba054cb8306b6053408c8260813703bc01a82fb064e04ac20880a905b60b3c160855701360afa054c0bf0aae03d405483f9041e09841b583a1097102fe05f825281530f7421287510dea1d4c38f874f0df2206c37088690c3a056c0598369047a47cc054855505b2052c03f83a1053e44040f6412b81de0bec68f835302560b6c0d982f702de0e8416d82fd06ba0ca20d3c2d106ba00ca095c413097620042b2822720b6070c0958486832f001c35a40918c1602420c9c48101210616279809082eb11fc048414388fa024209ec479012104ee23b8090826f11d4048413388e60242097c4710121043e241809081f742c40d340eb86760d92073c00b0065037e0c58136801b05d400640578bf6015a06bc1f301f501de03b8034818b043400f40a58742028e1ce839716ad016e26180eb137d01362e19134800f1ab42a3805b009a028c20d8d31000e1abc94a8eeb25360324013832305de3df2051c05b009a009c00380e6814302841624071874618d41958f86809b001c357804d0146151c03840a3806a00cc1fc8007021a013405b86af02c6028c2cb84330849028e1fc874f01ea48dc05140a186d62024166404d800e028435780350a8e153c06280c9014a02dc1b880d704d6013417540d78846013a052c0c905520d6417b80a50505032606b8196818b031415f40a18142466c32385910c92106400380ef0f7203243dc81c704aa03bc2a5834301be043c1dc838705e204f40a1917b238213f2087c3cf25aa084431a91df0bd5032620c838904ca0ee41a08255027a050c5be8210815f00d401940a1807e016c00385510e9e415c2a380e4805b0e8c95340078d5a046c01685910d560edc00383c106cd00b6057802d01421ab41e440af8d5a00b42a785910d5e0614193923506fe0f4c7f2402d8142153c35680070d5e152c8cd80910a8e18ec04783dd019200b41ac80af04a6086421b8a6b07421822016c035005a02fe15d82fc805b189c1ee869b005a1f8405f9045086e05dc8b180f481431ab402d405587d208dc84140078a961ab4003800f806a046a003c54f000e466c00782e70d5e1ab48538547012201543dc8fdf026645dc04788a70f8d003e00386ad23361abc20c80910d3a2094007854f00ab023c1bf8ff30c16006e104820f05760862007c2c90a560b84174854f06fe3be46cd80011ede3e641af85ff00aa19c434587cf0e3a09e413140078d5a153c050811b006a043c2a38def025e429c8d390b30b6a00fc00381ab003643dc09d8135014e136a003c007001e) (ReplayFast.packedGroup 6 0x34007858b00be00443c892090852032c14783c1006e06342d6819d009646bc03580ba809701bc05d4037801a162c008800f08521e4490480cb053200dc8d781050aa61b5201bc55322450046006800f00be163c2c583b707760efc11490f9044e00441d880cf254607140a984c700ee03ec05d40118b5a0fbc00691c1076e163c113814f015e08a41dd800f00be162c005854900c1003e01684f901a20f3c02b822d11ae051c1db8639006e0a3a006c00f0096163c2c28087001a419421480cd018e06dc008404b801e031400ac035004d003e025800f009603e40bc818900aa00b409885bf00b200542d6814480ab01dc02580f90312179c1f792090b0a002c1008055015a03644e08d99015614e2025c2d90096019c039855900f501de005832e80e7043402f800b1006066a038c0a501cd019e005804b021a019c16c816100e201e489e8e8280e30b6400581610096043472781a88097019c16c804b00e200d489c80cd005a002c04c838100e601dc7be4071809601fa02ac301223e22ca025c00b00e201540138073009501c602a807300ce002c89c913b16e60654094405580ce0b64038819501320f2402a4099a272033400585850702034c7418077a276028c0734071804e017c005804a80cf002c03b806700be012c038807700ff002c19786d880e3019c03b805f05b2002c401832f0c6a3a047c3807902a9019e03b82d90016058401388030d6a3bac033800701c2021403f88a30132158c07e807080ff0584121829300fe0ab204cc1b305b60bfc03fc07909da1b4203bc035005a0b642c78585241241943df81d9076e03dc079828f023a00dc022814709f618d415c80771d023dfc03f809880ef002c0ca8077025210ea069c5df045246bc0f884288097161440182fb03b218d402540ad8b0a163c05640cf8b0a163c06983b1098a0e040a781c50e7a035204ccb3d01322d02057d0bf0a46037a030c4d91b5e02ec197812280bf017c030811521c6419202fc58f235e089c02f83b721d501960a681b9047e0a3202ec027018a05da02ac00b003900f60b380f480630f9c96d402d805a154c01e80e3015e32c402a810100622c8409c80e3007a040409b832d00ba0e84566405d81c600f40808ae307b20bec210874f20ae1ba486d8afb00ca2c72018c02d00ba0fe4071803d05f61ab42ed803118010176071803d18ce01741d5813680bb04bc1fc813701c600f401682fb177a05ac1ce841f0ea21bd40f7805d1685015609a812107ba038c01e8137020200b40678b21159a156402a40cf82420fe409a8137007a038c17d9237019e05a45fc413581c600f4557412f81c600f466e4121807a02bc65880e38a9200b2053ce8502863a2a03ec0a700fa05d40a18eae814f40347568193202501f6755810f201d01a67aa81751e9d01762ac807e807b14ac09b82fb007a017409c813501c601f40349309006241441ec80a681c7038c01685590aa6017409a8635026e00f40d1852b020204bc0ee8f390b86437c090412f826e0774080802d01f20a040bc8f39115604ba071c02d0ab204d431a8137007a068c29581dd020204fc0718f38827f04d409c805d007a14ac09b807d00d24c2401890510e9a217209ac13500ba019401e813705f604cc09c8137007a02bc54d8caf07ca101c65a405d85f604dc01e802d0266154c02e41358aa600b2099d30907ba4144053c74d1f95017602e80af189d017602e88a3026d01760578cae807b01740808a49026a04dc08082fb0266029c01e813f07f60ff41d0839d158904fe0808139164d029e099802d0b0a14ac09b810109f2034446b86ad014e2bfc57385e511462bd459087cd15a2076468e813e814f040456f82fb026e00b409983dd110a235c0688141014e05420a0c13702022c844518af8814f029c01683cf07760edc35688d70202062c0bd90ab160a179457787cd028104d602e8101015e00b40ab8ad9148a189c2c280651002419c1f38635161a04d43568b13109a4b6c5808aeb04d20a14563415780ba055c19d815b020229220adc101005a0bec0328d1f01f20fbc833803d1642056c0598507254e1f743ef87850e5a14741b2823d05862b742ac809882af040409b802d05f6055c032803d0d5a185440d415787ba290c44286ad14990176099813707d2040401685530ab22c840b4805500ba2b0209cc6ad005904de016855b027204dc08089b6827302bc50641378576274a099c101015e2c3a097ce8d1f4604dc7d5405587420152080c195015e0c9a03ec0af00f9027605791ea808f04cc0238fa1025e3ea2023c14302763e72004c01d0012001c1b78dd100360c7c07a80470065002607a8177003a0024013811f0646354a004c01d001205dc003810102c603d40ca8161027202dc04e820e827343c43a786f90ff2227415241018012046c0ca802d000e03d40bb88251112006c13481d32252055c047869f1efa3c547ac83a102d247cc0be852905b50026004817701ea001c09c811b006a04040c341398186002607a8009003a00d4013837d084e1d3c37c86e10272059e0b3811e8013060c07a800703020b0400480a083030dbc0c084b9007e0c3400180cf0512059c1524181857e06041498d07059d060e07a811b000e00d40c182bf030f060416782c125ba1c1482b908304ad060e1f484b907a2)) (q (ReplayFast.packedGroup 6 0xb4009801b0012003c91f802f0fca042a006c00d003a17b4009801b23c2004410181d5077a0f2c1b18d791aba363c3fe8d9a801b08141e283cb0406004400e800d03a601b41c3400d878a0f2c1c440058022006c00980048007004400e8003003600c48ce800723c210fc89d81128007006c0448031002e00cc1008003001a00942e184570b72441c0114033a3c2035c0d883ef01d5005e00880330062467400d91e1003a32740ea8453247e0034003801701ae0da4005c00b01d900ce018801b008247bc22b85b9220e0224008803509a600840194035840600ce00e81d48047008c2694031a692011a015c02b00d2064c0878f4c805f00540078456800b42d423285b5000900ae73c8e77028639ea001c5e9000500a61478002804f48240014025a0ca000a011c5a5000500862c78002803f160c001401d8ab6000a00dc5530005006600c801b1d96050c768401b832605d481c4019a0523af40879024802f4d3c26d40158b5a000a009c559000500462a48002801701c402d40098d5a000a003c6b30007002c0018027000e02c435780130022000c0138009005203d404083a5043a1c1482b885a8023000c0138015000f001c00e400b800e007400c800b002e0d4435781590036004407a401b87ce189c0fe80090006420c5bc87c30fae03040ae8074802f1abc00c80170a76008a00bc0190606002c0018027005a05cc31386451f0e184c7c44011807e000c013925700321abc00980110a760592008c0130006009c01680190d5e0fb4915801100620c2a008c003004e00b492b83a30c6a006418186af07da48ac00481dd001606b40d08f472286004468f802b0255004618182a30012077401b80b30f61001e0f4841d0012002c003801704c20b4c0b780110ff1005e00582bb006500260bb800900364aac7798017011e000c013802d049e049200dc0170006009c01683a30c6a03c404790070122024c754829d1fe9005e0048003004e005692b83ed24d61abc31a83a302120f7c7e04009802a002407a8003004e02c4357809d00360a340ac814d002e06e200dc003004e1abc058800b0036044485482608037000c013802d24560f5435780b100360d543138116803714ec00c4015806a05dc07a8003004e005400d86af24aa008400f8003004e00b4106826b0626234498c8444803f155c00f80248043000c013802d0042091498c88d0803f4adc00f402580ca06e414683ff05a9007e05e82ae8037009400e4015802a0f4400f40158036000c013802d002a234413f83eb2096024c04583c119e5005613780a90b6a0fac00a904a803703d4005801b0d5e00ba01ac54f02ed00be10c822103720fa490840258016009408c82bb07990096005837101ea146c04d40218006009c016824505a61114152400980121ad200fc00301ea1ad4003800b003e00cc1aa825706b60a4200fc00b21061f5c828801f07e20b0200fc00b06e248da00ac3c11135004e0058032801f00b401d801e80170054001c00301ea341400c4003833e000c086803500161abc317840b020e009408483df1e21000e00e80b9016e107408686b50006003c01c841d032e043401086b50d3a04f400980f5010a0f6c1c78f250e9e415c37c874d0e720fd419981fb2376216c68286e110d208c41da86770cf6187c0b6815f016a00bc0d782bd0c0616cc155868900a500be0b6867b0cee0ccc1ed83f503f60ed43c7822f0d121772010c02f0436008408680030d6900be010801d004202e4086802f112e1d3c82b86b5000600f42aa88970ea21bd403d818502fe2f8c074403d81720392017c1dd01920e7400782c4804302e401781dd00420c6c357804f00910086086802f0086012c0108085006602e40ee803d1e2a003c2b38f2d034a00e2010c6af00420b240258043023e03d4086802f010a227437b904d0e7204442f0800f0616069404a81b8809702e4021811f007a03d4086802f010a077410d81a3033e012c683802080973cb40268f14808702e401781dd001600d402183b303aa3cb418d86af009100be0cb802f001e077405c800b011a03d401c855501dd00be019802f0096013e02180f5007a02043e1404b817204340b0854b02e1010e01a882c805f014405c81fd03ba101c6a68039008600fc22180b703420ccc382870720a238ec39d874d0c760dec1588259003a008420582f5054200ba01ac6b3006900de99f8fcf2245000e0018027017e009c05c80c502ee001c042801d02660b141ee839d000e069a001c027033e009c05c8163001203d40038085003a0dc4212874d0e9e414437c80db20aa000c59085570141000e3a28d05000500d601681490041007e020814680230e8410c400f801e1abc007800d0011003e00786b50022007c0ca800b0236020c013401f8016007c07a40118d6a002c07a8011003f00d4682802680230d540a686b5001603d401a85e102361fa415786f9113a052c007c557001a004400780350236027c06e811b01863c5a008c4130376088c94d8035004e003c08d80c5001206ec0088035010a009c0cf81bb0472092c1728f811e5a14bc0004011804e067c50e83df02124a8c0cc81f90aba049c281838b0f5a4012007c00b006a03d4027802724c6047a006c00d001e040c00780350016003c01388030022058466c401180ba003e006800f003e) (ReplayFast.packedGroup 3 0xa80010026001405d93490056000c00980110002001400e813d0d3a02ec3cb801907162062002c0010026004407f8046800701f40f180a71d11000600a8009003a004400080030042003c0028c9d044a089c20b8a1c800b006c00e801100260034000801700060084007800523c2001c22b923f06d21f9400587590656042a005c0970015005e010808923c2011435e8457247e16e400b91e509a5005e00f919f00520edc97f8027013d000e00080130042104c0018226800300740078011010a004c00280030002005c2978f911f4e3ea41ba810f1d0e00ec04b8063071604b450140179e663cdc09d8f34801f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27856 : (runProg 6 (evenMask 217) (s27856,get4 s27856 0) p27856).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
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
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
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
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4283 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4341 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4481 := (m.poolC true [26, 38] [16] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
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
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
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
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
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
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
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
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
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
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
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
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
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
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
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
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [12] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [12] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [12] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [12] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 53] [12] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 54] [12] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 54] [12] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h39 h46 h47 h56 h62 h80 h84 h86 h103 h108 h124 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u123 := (R u128 (R u124 (R u108 Z3084 108) 124) 128)
  have u122 := (R u128 (R u124 (R u108 Z3090 108) 124) 128)
  have u116 := (R u128 (R u124 (R u108 Z3095 108) 124) 128)
  have u92 := (R u128 (R u124 (R u108 Z3097 108) 124) 128)
  have u61 := (R u62 (R u45 (R u29 Z3115 29) 45) 62)
  have u64 := (R u128 Z3264 128)
  have good : Claims4 f s27856 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3990 u86 86),(R Z7661 u116 116),(R u1 Z3 1)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4993,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1566 29),(R Z5498 u86 86),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2591 49),Z6460,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z162,(R Z4314 u86 86),Z162,Z162⟩,⟨Z995,(R (R Z5119 u39 39) u103 103),Z995,Z995⟩,⟨Z1834,Z5666,Z1834,Z1834⟩,⟨Z3011,(R (R Z6781 u16 16) u80 80),Z3011,Z3011⟩⟩,⟨⟨Z347,Z4734,Z347,Z347⟩,⟨Z1204,Z5247,Z1204,Z1204⟩,⟨(R (R Z2080 u103 103) u120 120),(R Z5986 u92 92),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨Z3458,(R (R Z7078 u16 16) u80 80),Z3458,Z3458⟩⟩,⟨⟨Z497,Z4863,Z497,Z497⟩,⟨Z1400,(R Z5377 u84 84),Z1400,Z1400⟩,⟨(R u109 Z2328 109),Z6254,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3707,(R (R Z7425 u16 16) u80 80),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4091 u39 39) u103 103),(R Z7742 u116 116),(R u1 Z36 1)⟩,⟨(R Z750 u47 47),(R (R Z5021 u39 39) u103 103),(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R Z1628 u64 64),Z5537,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R u56 Z2737 56),(R Z6516 u92 92),(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨(R u1 Z195 1),Z4423,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1042,(R (R Z5149 u39 39) u103 103),Z1042,Z1042⟩,⟨(R u45 Z1879 45),Z5701,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),(R Z6818 u92 92),(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z372,Z4767,Z372,Z372⟩,⟨(R u56 Z1220 56),(R (R Z5285 u39 39) u103 103),(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨(R u108 Z2164 108),Z6034,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3517,(R (R Z7197 u16 16) u80 80),Z3517,Z3517⟩⟩,⟨⟨Z518,Z4910,Z518,Z518⟩,⟨Z1430,(R Z5420 u86 86),Z1430,Z1430⟩,⟨(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64),(R (R Z6310 u16 16) u80 80),(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64),(R (R (R (R Z2459 u16 16) u46 46) u47 47) u64 64)⟩,⟨Z3761,(R (R (R Z7447 u16 16) u80 80) u116 116),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4191 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z896,Z5060,Z896,Z896⟩,⟨Z1723,Z5580,Z1723,Z1723⟩,⟨(R u56 Z2792 56),Z6570,(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨Z264,Z4520,Z264,Z264⟩,⟨Z1117,(R (R Z5193 u84 84) u86 86),Z1117,Z1117⟩,⟨(R Z1950 u46 46),(R (R Z5761 u39 39) u103 103),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z3323,(R Z6850 u116 116),Z3323,Z3323⟩⟩,⟨⟨Z402,(R Z4792 u84 84),Z402,Z402⟩,⟨(R u93 Z1292 93),(R (R Z5320 u84 84) u86 86),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2241 u123 123),Z6106,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z3585,Z7311,Z3585,Z3585⟩⟩,⟨⟨Z548,(R Z4942 u84 84),Z548,Z548⟩,⟨(R u93 Z1489 93),(R Z5442 u86 86),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2512 113),(R (R (R Z6342 u16 16) u80 80) u123 123),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3827,(R (R Z7479 u16 16) u80 80),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4260 u84 84),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z955,(R Z5088 u86 86),Z955,Z955⟩,⟨(R Z1791 u39 39),Z5620,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u56 Z2852 56),(R Z6658 u116 116),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z300,Z4604,Z300,Z300⟩,⟨Z1178,(R Z5215 u86 86),Z1178,Z1178⟩,⟨Z1976,(R (R Z5822 u39 39) u103 103),Z1976,Z1976⟩,⟨Z3382,(R (R Z6941 u16 16) u80 80),Z3382,Z3382⟩⟩,⟨⟨Z466,Z4821,Z466,Z466⟩,⟨Z1350,(R Z5347 u84 84),Z1350,Z1350⟩,⟨(R u45 Z2306 45),Z6180,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3637,(R (R Z7403 u16 16) u80 80),Z3637,Z3637⟩⟩,⟨⟨Z568,Z4968,Z568,Z568⟩,⟨(R u29 Z1506 29),(R (R (R Z5465 u39 39) u86 86) u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u49 Z2531 49),(R Z6408 u92 92),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3878,(R Z7533 u116 116),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4016,(R Z7674 u116 116),(R u65 Z21 65)⟩,⟨Z671,Z5001,Z671,Z671⟩,⟨(R u93 Z1580 93),Z5512,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2626 u116 116) u123 123),(R Z6472 u116 116),(R (R Z2626 u116 116) u123 123),(R (R Z2626 u116 116) u123 123)⟩⟩,⟨⟨Z167,(R Z4336 u86 86),Z167,Z167⟩,⟨Z999,Z5126,Z999,Z999⟩,⟨(R Z1844 u44 44),Z5674,(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z3019,(R (R Z6785 u16 16) u80 80),Z3019,Z3019⟩⟩,⟨⟨(R Z351 u103 103),Z4738,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R u56 Z1208 56),Z5253,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z2107,Z5994,Z2107,Z2107⟩,⟨Z3465,Z7085,Z3465,Z3465⟩⟩,⟨⟨Z502,(R (R Z4876 u39 39) u103 103),Z502,Z502⟩,⟨(R (R Z1409 u92 92) u123 123),(R Z5384 u84 84),(R (R Z1409 u92 92) u123 123),(R (R Z1409 u92 92) u123 123)⟩,⟨(R u109 Z2362 109),(R Z6272 u116 116),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3718,(R (R Z7430 u16 16) u80 80),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4124,(R (R Z7757 u116 116) u123 123),(R u1 Z40 1)⟩,⟨(R Z774 u80 80),(R (R Z5029 u39 39) u103 103),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R Z1632 u16 16) u64 64),(R (R Z5551 u39 39) u103 103),(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u56 Z2750 56),Z6534,(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4440 u39 39) u103 103),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u29 Z1057 29),Z5160,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨(R Z1920 u103 103),Z5718,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u128 Z3246 128),Z6824,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨Z380,Z4775,Z380,Z380⟩,⟨(R (R (R Z1250 u84 84) u86 86) u120 120),Z5293,(R (R (R Z1250 u84 84) u86 86) u120 120),(R (R (R Z1250 u84 84) u86 86) u120 120)⟩,⟨(R Z2187 u122 122),Z6046,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3528,(R (R Z7280 u116 116) u122 122),Z3528,Z3528⟩⟩,⟨⟨Z529,Z4920,Z529,Z529⟩,⟨(R u29 Z1470 29),(R Z5424 u86 86),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u128 (R u108 Z2473 108) 128),(R (R Z6316 u16 16) u80 80),(R u128 (R u108 Z2473 108) 128),(R u128 (R u108 Z2473 108) 128)⟩,⟨Z3765,(R (R (R Z7455 u16 16) u80 80) u116 116),Z3765,Z3765⟩⟩⟩,⟨⟨⟨Z88,Z4208,Z88,Z88⟩,⟨Z906,(R (R Z5065 u39 39) u103 103),Z906,Z906⟩,⟨Z1749,Z5593,Z1749,Z1749⟩,⟨Z2831,Z6586,Z2831,Z2831⟩⟩,⟨⟨Z277,(R (R Z4558 u39 39) u103 103),Z277,Z277⟩,⟨Z1148,(R (R (R Z5200 u39 39) u84 84) u103 103),Z1148,Z1148⟩,⟨Z1960,Z5773,Z1960,Z1960⟩,⟨Z3328,Z6859,Z3328,Z3328⟩⟩,⟨⟨Z406,(R Z4800 u86 86),Z406,Z406⟩,⟨Z1309,(R Z5328 u84 84),Z1309,Z1309⟩,⟨(R u124 (R u108 Z2274 108) 124),Z6118,(R u124 (R u108 Z2274 108) 124),(R u124 (R u108 Z2274 108) 124)⟩,⟨Z3596,(R Z7341 u123 123),Z3596,Z3596⟩⟩,⟨⟨Z555,(R Z4952 u86 86),Z555,Z555⟩,⟨(R u93 Z1493 93),(R (R (R Z5446 u39 39) u86 86) u103 103),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2516 113),Z6356,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3848,(R (R (R (R Z7486 u16 16) u80 80) u122 122) u123 123),Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4276 u84 84),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z979,(R Z5093 u86 86),Z979,Z979⟩,⟨(R Z1814 u103 103),(R (R Z5627 u39 39) u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R (R u56 Z2862 56) u64 64),(R Z6680 u122 122),(R (R u56 Z2862 56) u64 64),(R (R u56 Z2862 56) u64 64)⟩⟩,⟨⟨Z314,(R (R Z4627 u39 39) u103 103),Z314,Z314⟩,⟨Z1184,Z5222,Z1184,Z1184⟩,⟨(R u56 Z2044 56),Z5838,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3397,Z6949,Z3397,Z3397⟩⟩,⟨⟨Z472,Z4831,Z472,Z472⟩,⟨(R (R Z1357 u92 92) u122 122),(R Z5356 u84 84),(R (R Z1357 u92 92) u122 122),(R (R Z1357 u92 92) u122 122)⟩,⟨(R u109 Z2315 109),Z6200,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3644,(R (R (R Z7408 u16 16) u80 80) u122 122),Z3644,Z3644⟩⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4973,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R u62 (R u29 Z1510 29) 62),(R Z5474 u86 86),(R u62 (R u29 Z1510 29) 62),(R u62 (R u29 Z1510 29) 62)⟩,⟨(R u113 Z2558 113),Z6416,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3882,(R Z7576 u123 123),Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4024,(R Z7697 u92 92),(R u65 Z26 65)⟩,⟨(R Z718 u80 80),Z5006,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1590 93),Z5521,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2705 u61 61),(R Z6484 u122 122),(R Z2705 u61 61),(R Z2705 u61 61)⟩⟩,⟨⟨Z180,(R Z4343 u86 86),Z180,Z180⟩,⟨Z1003,Z5131,Z1003,Z1003⟩,⟨(R u108 Z1849 108),(R (R Z5681 u39 39) u103 103),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6793,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z356,(R (R Z4743 u39 39) u103 103),Z356,Z356⟩,⟨Z1212,Z5263,Z1212,Z1212⟩,⟨(R u109 Z2122 109),(R Z6006 u116 116),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3495,Z7114,Z3495,Z3495⟩⟩,⟨⟨Z506,Z4884,Z506,Z506⟩,⟨Z1415,(R (R (R Z5392 u39 39) u84 84) u103 103),Z1415,Z1415⟩,⟨(R u109 Z2420 109),(R (R Z6296 u16 16) u80 80),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3735,(R (R (R Z7435 u16 16) u80 80) u92 92),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4134,(R Z7783 u116 116),(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z5036,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5558,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R (R Z2782 u86 86) u120 120) u126 126),(R Z6546 u116 116),(R (R (R Z2782 u86 86) u120 120) u126 126),(R (R (R Z2782 u86 86) u120 120) u126 126)⟩⟩,⟨⟨Z244,Z4472,Z244,Z244⟩,⟨(R Z1091 u86 86),(R (R Z5167 u39 39) u103 103),(R Z1091 u86 86),(R Z1091 u86 86)⟩,⟨Z1934,(R (R Z5726 u39 39) u103 103),Z1934,Z1934⟩,⟨(R u128 Z3300 128),(R Z6834 u92 92),(R u128 Z3300 128),(R u128 Z3300 128)⟩⟩,⟨⟨Z386,Z4783,Z386,Z386⟩,⟨Z1254,Z5306,Z1254,Z1254⟩,⟨(R (R Z2210 u44 44) u47 47),Z6066,(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,⟨Z3540,(R (R Z7297 u16 16) u80 80),Z3540,Z3540⟩⟩,⟨⟨Z536,Z4925,Z536,Z536⟩,⟨(R u29 Z1475 29),(R Z5431 u86 86),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u49 Z2496 49),(R (R (R Z6328 u16 16) u80 80) u116 116),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3773,(R (R (R Z7462 u16 16) u80 80) u116 116),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4223 u39 39) u103 103),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z931 u84 84) u86 86),(R Z5074 u84 84),(R (R Z931 u84 84) u86 86),(R (R Z931 u84 84) u86 86)⟩,⟨Z1757,Z5602,Z1757,Z1757⟩,⟨(R (R Z2837 u103 103) u120 120),(R Z6596 u123 123),(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z288,(R (R Z4591 u39 39) u103 103),Z288,Z288⟩,⟨Z1167,(R Z5207 u84 84),Z1167,Z1167⟩,⟨Z1966,(R (R Z5795 u39 39) u103 103),Z1966,Z1966⟩,⟨Z3337,(R (R Z6872 u116 116) u123 123),Z3337,Z3337⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4805 u39 39) u86 86) u103 103),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1322,(R Z5333 u84 84),Z1322,Z1322⟩,⟨(R u108 Z2279 108),Z6138,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3616,Z7362,Z3616,Z3616⟩⟩,⟨⟨Z559,(R Z4957 u86 86),Z559,Z559⟩,⟨(R u93 Z1497 93),(R Z5453 u86 86),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2523 49),Z6366,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3861,(R Z7501 u92 92),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z4283 u39 39) u84 84) u103 103),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z985 u84 84),(R Z5097 u86 86),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1819,Z5642,Z1819,Z1819⟩,⟨(R u49 Z2895 49),(R (R Z6704 u122 122) u123 123),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z323 u39 39),(R (R Z4647 u39 39) u103 103),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1193,Z5228,Z1193,Z1193⟩,⟨Z2048,Z5956,Z2048,Z2048⟩,⟨Z3422,Z7054,Z3422,Z3422⟩⟩,⟨⟨Z478,(R (R Z4841 u39 39) u103 103),Z478,Z478⟩,⟨Z1368,(R Z5364 u84 84),Z1368,Z1368⟩,⟨(R u109 Z2319 109),Z6216,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3656,(R (R Z7413 u16 16) u80 80),Z3656,Z3656⟩⟩,⟨⟨Z593,Z4980,Z593,Z593⟩,⟨(R (R Z1552 u86 86) u126 126),(R (R (R Z5481 u39 39) u86 86) u103 103),(R (R Z1552 u86 86) u126 126),(R (R Z1552 u86 86) u126 126)⟩,⟨(R u49 Z2577 49),(R Z6428 u116 116),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3886,Z7623,Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4060 u84 84),Z7733,(R u65 Z31 65)⟩,⟨Z722,Z5014,Z722,Z722⟩,⟨(R u93 Z1594 93),Z5527,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2720 113),(R Z6500 u92 92),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4351 u86 86),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1007,Z5139,Z1007,Z1007⟩,⟨Z1857,Z5688,Z1857,Z1857⟩,⟨(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),Z6806,(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3181 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z363,(R Z4752 u84 84),Z363,Z363⟩,⟨(R u56 Z1216 56),(R (R Z5277 u39 39) u103 103),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2156,Z6016,Z2156,Z2156⟩,⟨Z3503,(R (R Z7192 u16 16) u80 80),Z3503,Z3503⟩⟩,⟨⟨Z510,(R Z4906 u86 86),Z510,Z510⟩,⟨Z1421,(R Z5407 u84 84),Z1421,Z1421⟩,⟨Z2435,(R (R Z6304 u16 16) u80 80),Z2435,Z2435⟩,⟨Z3756,(R (R (R (R Z7441 u16 16) u80 80) u92 92) u122 122),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4156,(R (R Z7806 u116 116) u123 123),(R u65 Z64 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z5046,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5565 u39 39) u103 103),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R (R Z2786 u86 86) u120 120) u126 126),Z6556,(R (R (R Z2786 u86 86) u120 120) u126 126),(R (R (R Z2786 u86 86) u120 120) u126 126)⟩⟩,⟨⟨Z258,(R (R Z4484 u39 39) u103 103),Z258,Z258⟩,⟨Z1108,Z5177,Z1108,Z1108⟩,⟨Z1943,Z5733,Z1943,Z1943⟩,⟨Z3318,(R Z6842 u116 116),Z3318,Z3318⟩⟩,⟨⟨Z395,(R Z4788 u84 84),Z395,Z395⟩,⟨Z1278,(R (R Z5316 u84 84) u86 86),Z1278,Z1278⟩,⟨(R u108 Z2219 108),Z6086,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3572,(R (R Z7302 u16 16) u80 80),Z3572,Z3572⟩⟩,⟨⟨Z543,Z4932,Z543,Z543⟩,⟨(R u93 Z1485 93),(R (R (R Z5435 u39 39) u86 86) u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2508 113),(R (R Z6333 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3799,(R (R (R Z7466 u16 16) u80 80) u123 123),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4232,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z936,(R Z5081 u84 84),Z936,Z936⟩,⟨Z1763,Z5612,Z1763,Z1763⟩,⟨(R u56 Z2844 56),Z6614,(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R Z296 u86 86),Z4599,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1172,(R Z5211 u86 86),Z1172,Z1172⟩,⟨Z1972,Z5802,Z1972,Z1972⟩,⟨Z3357,(R (R Z6934 u16 16) u80 80),Z3357,Z3357⟩⟩,⟨⟨Z455,Z4813,Z455,Z455⟩,⟨Z1330,(R Z5341 u84 84),Z1330,Z1330⟩,⟨(R u124 (R u108 Z2285 108) 124),(R Z6164 u123 123),(R u124 (R u108 Z2285 108) 124),(R u124 (R u108 Z2285 108) 124)⟩,⟨Z3620,(R (R Z7399 u16 16) u80 80),Z3620,Z3620⟩⟩,⟨⟨Z563,(R Z4961 u86 86),Z563,Z563⟩,⟨(R u29 Z1502 29),(R Z5457 u86 86),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2527 49),(R Z6392 u122 122),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3874,(R (R Z7516 u92 92) u116 116),Z3874,Z3874⟩⟩⟩,⟨⟨⟨Z158,(R Z4293 u84 84),Z158,Z158⟩,⟨Z991,(R (R Z5107 u39 39) u103 103),Z991,Z991⟩,⟨Z1825,Z5656,Z1825,Z1825⟩,⟨(R u62 Z2963 62),Z6771,(R u62 Z2963 62),(R u62 Z2963 62)⟩⟩,⟨⟨Z332,Z4671,Z332,Z332⟩,⟨Z1200,(R (R Z5239 u39 39) u103 103),Z1200,Z1200⟩,⟨Z2071,(R (R Z5972 u16 16) u80 80),Z2071,Z2071⟩,⟨Z3452,(R (R (R Z7071 u16 16) u80 80) u92 92),Z3452,Z3452⟩⟩,⟨⟨Z491,(R (R Z4851 u39 39) u103 103),Z491,Z491⟩,⟨Z1380,(R Z5373 u84 84),Z1380,Z1380⟩,⟨(R u109 Z2323 109),(R (R Z6234 u16 16) u80 80),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3672,(R (R Z7419 u16 16) u80 80),Z3672,Z3672⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z4986,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R u29 Z1556 29),(R Z5488 u86 86),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2587 49),(R Z6444 u123 123),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3984,(R (R Z7641 u92 92) u123 123),Z3984,Z3984⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z3991 u86 86),Z7662,(R u1 Z18 1)⟩,⟨(R u109 (R u93 Z660 93) 109),(R (R Z4994 u39 39) u103 103),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1567 29),(R Z5502 u86 86),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2613 113),Z6462,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z164,(R Z4317 u86 86),Z164,Z164⟩,⟨Z996,Z5120,Z996,Z996⟩,⟨Z1837,Z5671,Z1837,Z1837⟩,⟨Z3012,(R (R (R Z6782 u16 16) u80 80) u92 92),Z3012,Z3012⟩⟩,⟨⟨(R Z348 u103 103),(R Z4735 u84 84),(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u56 Z1205 56),Z5249,(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R (R Z2081 u103 103) u120 120),(R Z5988 u92 92),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨Z3460,(R (R (R Z7080 u16 16) u80 80) u123 123),Z3460,Z3460⟩⟩,⟨⟨Z498,(R (R Z4868 u39 39) u103 103),Z498,Z498⟩,⟨Z1403,(R Z5381 u84 84),Z1403,Z1403⟩,⟨(R u109 Z2357 109),Z6258,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3708,(R (R Z7426 u16 16) u80 80),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4092 u39 39) u103 103),Z7743,(R u1 Z37 1)⟩,⟨(R Z771 u80 80),Z5022,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5543 u39 39) u103 103),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u62 (R u56 Z2745 56) 62),(R Z6520 u92 92),(R u62 (R u56 Z2745 56) 62),(R u62 (R u56 Z2745 56) 62)⟩⟩,⟨⟨(R u1 Z200 1),Z4428,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u29 Z1044 29),Z5156,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1894 u39 39),(R (R Z5709 u39 39) u103 103),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),Z6819,(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R Z377 u16 16),(R Z4769 u86 86),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u56 Z1221 56),(R (R Z5286 u39 39) u103 103),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z2171,Z6038,Z2171,Z2171⟩,⟨Z3521,(R (R (R Z7200 u16 16) u80 80) u123 123),Z3521,Z3521⟩⟩,⟨⟨Z519,Z4912,Z519,Z519⟩,⟨(R Z1435 u60 60),(R Z5421 u86 86),(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),(R (R Z6312 u16 16) u80 80),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3762,(R (R Z7448 u16 16) u80 80),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4192 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z900,Z5061,Z900,Z900⟩,⟨Z1735,Z5587,Z1735,Z1735⟩,⟨(R u56 Z2794 56),Z6572,(R u56 Z2794 56),(R u56 Z2794 56)⟩⟩,⟨⟨Z267,(R (R Z4523 u39 39) u103 103),Z267,Z267⟩,⟨Z1118,(R Z5194 u84 84),Z1118,Z1118⟩,⟨Z1951,(R (R Z5762 u39 39) u103 103),Z1951,Z1951⟩,⟨Z3325,Z6852,Z3325,Z3325⟩⟩,⟨⟨(R Z403 u80 80),(R Z4794 u84 84),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u93 Z1293 93),(R (R Z5321 u84 84) u86 86),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u108 Z2269 108),(R (R Z6110 u16 16) u80 80),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3589,Z7320,Z3589,Z3589⟩⟩,⟨⟨Z550,(R Z4943 u84 84),Z550,Z550⟩,⟨(R u93 Z1490 93),(R Z5443 u86 86),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2513 113),(R (R (R Z6344 u16 16) u80 80) u123 123),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3829,(R (R (R Z7480 u16 16) u80 80) u122 122),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4265 u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z959,(R Z5089 u86 86),Z959,Z959⟩,⟨Z1799,Z5624,Z1799,Z1799⟩,⟨(R u56 Z2853 56),(R Z6660 u116 116),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z302,Z4619,Z302,Z302⟩,⟨Z1179,(R Z5216 u86 86),Z1179,Z1179⟩,⟨Z2030,(R (R Z5823 u39 39) u103 103),Z2030,Z2030⟩,⟨Z3385,(R (R (R Z6944 u16 16) u80 80) u123 123),Z3385,Z3385⟩⟩,⟨⟨Z469,Z4825,Z469,Z469⟩,⟨(R Z1354 u92 92),(R Z5352 u84 84),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R (R (R (R u45 Z2312 45) u46 46) u47 47) u61 61),(R Z6192 u92 92),(R (R (R (R u45 Z2312 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2312 45) u46 46) u47 47) u61 61)⟩,⟨Z3639,(R (R (R Z7405 u16 16) u80 80) u116 116),Z3639,Z3639⟩⟩,⟨⟨Z573,Z4970,Z573,Z573⟩,⟨(R u62 (R u29 Z1507 29) 62),(R Z5468 u86 86),(R u62 (R u29 Z1507 29) 62),(R u62 (R u29 Z1507 29) 62)⟩,⟨(R u49 Z2532 49),Z6410,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3879,(R Z7552 u116 116),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4019 u39 39) u103 103),Z7678,(R u65 Z23 65)⟩,⟨(R Z692 u16 16),Z5003,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1581 93),(R (R Z5513 u39 39) u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u56 Z2647 56),Z6477,(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨Z172,(R (R (R Z4339 u39 39) u86 86) u103 103),Z172,Z172⟩,⟨Z1000,Z5127,Z1000,Z1000⟩,⟨Z1845,Z5675,Z1845,Z1845⟩,⟨(R Z3020 u60 60),(R (R (R Z6787 u16 16) u80 80) u116 116),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R Z352 u103 103),Z4739,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1209,Z5257,Z1209,Z1209⟩,⟨(R u109 Z2110 109),Z5996,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z3488,Z7086,Z3488,Z3488⟩⟩,⟨⟨Z503,(R (R Z4877 u39 39) u103 103),Z503,Z503⟩,⟨(R (R Z1410 u92 92) u123 123),(R Z5385 u84 84),(R (R Z1410 u92 92) u123 123),(R (R Z1410 u92 92) u123 123)⟩,⟨(R u109 Z2364 109),Z6280,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3719,(R (R (R Z7431 u16 16) u80 80) u122 122),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4126 u84 84),(R Z7770 u116 116),(R u1 Z41 1)⟩,⟨Z776,(R (R Z5030 u39 39) u103 103),Z776,Z776⟩,⟨(R u128 Z1647 128),Z5552,(R u128 Z1647 128),(R u128 Z1647 128)⟩,⟨(R u62 Z2752 62),Z6536,(R u62 Z2752 62),(R u62 Z2752 62)⟩⟩,⟨⟨(R u65 Z227 65),Z4447,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1065,Z5164,Z1065,Z1065⟩,⟨Z1924,Z5719,Z1924,Z1924⟩,⟨(R Z3263 u123 123),(R Z6829 u92 92),(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨Z382,(R (R Z4776 u39 39) u103 103),Z382,Z382⟩,⟨(R (R Z1251 u86 86) u120 120),Z5297,(R (R Z1251 u86 86) u120 120),(R (R Z1251 u86 86) u120 120)⟩,⟨Z2189,Z6050,Z2189,Z2189⟩,⟨Z3530,(R (R Z7293 u16 16) u80 80),Z3530,Z3530⟩⟩,⟨⟨Z530,(R Z4922 u86 86),Z530,Z530⟩,⟨(R u29 Z1471 29),(R Z5425 u86 86),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u128 Z2475 128),(R (R Z6318 u16 16) u80 80),(R u128 Z2475 128),(R u128 Z2475 128)⟩,⟨Z3767,(R (R Z7456 u16 16) u80 80),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4211,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z907,Z5068,Z907,Z907⟩,⟨Z1750,Z5597,Z1750,Z1750⟩,⟨(R (R Z2834 u103 103) u120 120),Z6588,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z282,(R (R Z4559 u39 39) u103 103),Z282,Z282⟩,⟨Z1154,(R Z5201 u84 84),Z1154,Z1154⟩,⟨Z1961,(R (R Z5789 u39 39) u103 103),Z1961,Z1961⟩,⟨Z3331,(R Z6861 u123 123),Z3331,Z3331⟩⟩,⟨⟨(R u1 Z408 1),(R Z4801 u86 86),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1311,(R Z5329 u84 84),Z1311,Z1311⟩,⟨(R u124 (R u108 Z2276 108) 124),Z6122,(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩,⟨Z3613,Z7353,Z3613,Z3613⟩⟩,⟨⟨Z556,(R Z4953 u86 86),Z556,Z556⟩,⟨(R u93 Z1494 93),(R Z5447 u86 86),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2518 113),(R Z6358 u92 92),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3854,(R Z7490 u92 92),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4278 u84 84),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z980,(R (R (R Z5094 u39 39) u86 86) u103 103),Z980,Z980⟩,⟨Z1815,(R (R Z5631 u39 39) u103 103),Z1815,Z1815⟩,⟨(R (R u56 Z2864 56) u64 64),(R Z6690 u122 122),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨Z317,(R (R Z4628 u39 39) u103 103),Z317,Z317⟩,⟨Z1186,Z5224,Z1186,Z1186⟩,⟨Z2045,Z5842,Z2045,Z2045⟩,⟨Z3399,Z6950,Z3399,Z3399⟩⟩,⟨⟨Z475,Z4837,Z475,Z475⟩,⟨(R Z1358 u122 122),(R Z5358 u84 84),(R Z1358 u122 122),(R Z1358 u122 122)⟩,⟨(R u109 Z2316 109),Z6202,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3645,(R (R (R Z7409 u16 16) u80 80) u123 123),Z3645,Z3645⟩⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4974,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u93 Z1527 93),(R Z5475 u86 86),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R (R Z2574 u116 116) u122 122),Z6418,(R (R Z2574 u116 116) u122 122),(R (R Z2574 u116 116) u122 122)⟩,⟨Z3883,(R (R Z7582 u92 92) u116 116),Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4027,(R (R Z7706 u92 92) u116 116),(R u65 Z27 65)⟩,⟨(R Z719 u80 80),Z5007,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1591 93),Z5523,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u113 Z2708 113),(R Z6488 u123 123),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z185,(R Z4344 u86 86),Z185,Z185⟩,⟨Z1004,Z5132,Z1004,Z1004⟩,⟨Z1851,(R (R Z5682 u39 39) u103 103),Z1851,Z1851⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6795 u92 92),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z357,Z4744,Z357,Z357⟩,⟨Z1213,Z5267,Z1213,Z1213⟩,⟨Z2133,(R Z6008 u116 116),Z2133,Z2133⟩,⟨Z3496,(R (R Z7188 u16 16) u80 80),Z3496,Z3496⟩⟩,⟨⟨Z507,Z4888,Z507,Z507⟩,⟨Z1416,(R (R (R Z5396 u39 39) u84 84) u103 103),Z1416,Z1416⟩,⟨(R u109 Z2421 109),(R (R Z6298 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3737,(R (R (R Z7436 u16 16) u80 80) u92 92),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4144,(R (R Z7785 u116 116) u123 123),(R u1 Z45 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z5037,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5559 u39 39) u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2783 u86 86) u120 120),(R Z6548 u116 116),(R (R Z2783 u86 86) u120 120),(R (R Z2783 u86 86) u120 120)⟩⟩,⟨⟨Z247,Z4476,Z247,Z247⟩,⟨Z1101,(R (R Z5171 u39 39) u103 103),Z1101,Z1101⟩,⟨Z1936,(R (R Z5727 u39 39) u103 103),Z1936,Z1936⟩,⟨(R u128 (R u124 Z3309 124) 128),(R (R Z6837 u92 92) u123 123),(R u128 (R u124 Z3309 124) 128),(R u128 (R u124 Z3309 124) 128)⟩⟩,⟨⟨Z389,(R (R Z4784 u84 84) u86 86),Z389,Z389⟩,⟨(R u29 Z1255 29),(R (R Z5313 u84 84) u86 86),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R Z2211 u44 44) u47 47),Z6070,(R (R Z2211 u44 44) u47 47),(R (R Z2211 u44 44) u47 47)⟩,⟨Z3559,(R (R Z7298 u16 16) u80 80),Z3559,Z3559⟩⟩,⟨⟨Z539,Z4926,Z539,Z539⟩,⟨(R u29 Z1477 29),(R Z5432 u86 86),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u49 Z2505 49),(R (R Z6329 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3774,(R (R Z7463 u16 16) u80 80),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4224 u39 39) u103 103),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R Z932 u84 84) u86 86),(R Z5078 u84 84),(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨Z1760,Z5603,Z1760,Z1760⟩,⟨(R (R Z2838 u103 103) u120 120),(R Z6606 u116 116),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z291,(R (R Z4592 u39 39) u103 103),Z291,Z291⟩,⟨Z1169,(R Z5208 u86 86),Z1169,Z1169⟩,⟨Z1968,Z5796,Z1968,Z1968⟩,⟨Z3339,Z6874,Z3339,Z3339⟩⟩,⟨⟨(R u65 Z441 65),(R Z4806 u86 86),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1323,(R Z5335 u84 84),Z1323,Z1323⟩,⟨(R u124 (R u108 Z2280 108) 124),(R Z6146 u116 116),(R u124 (R u108 Z2280 108) 124),(R u124 (R u108 Z2280 108) 124)⟩,⟨Z3617,(R Z7364 u116 116),Z3617,Z3617⟩⟩,⟨⟨Z560,(R (R (R Z4958 u39 39) u86 86) u103 103),Z560,Z560⟩,⟨(R u93 Z1499 93),(R Z5454 u86 86),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2524 49),Z6368,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3866,Z7507,Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z141,(R (R (R Z4284 u39 39) u84 84) u103 103),Z141,Z141⟩,⟨(R Z986 u84 84),(R Z5101 u86 86),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1821,Z5646,Z1821,Z1821⟩,⟨(R u49 Z2913 49),(R Z6761 u122 122),(R u49 Z2913 49),(R u49 Z2913 49)⟩⟩,⟨⟨Z328,Z4651,Z328,Z328⟩,⟨Z1195,Z5230,Z1195,Z1195⟩,⟨(R u56 Z2049 56),Z5960,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨Z3433,(R (R Z7068 u16 16) u80 80),Z3433,Z3433⟩⟩,⟨⟨Z483,Z4842,Z483,Z483⟩,⟨Z1369,(R (R (R Z5365 u39 39) u84 84) u103 103),Z1369,Z1369⟩,⟨(R u109 Z2320 109),Z6218,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3665,(R (R Z7414 u16 16) u80 80),Z3665,Z3665⟩⟩,⟨⟨(R u108 Z595 108),Z4982,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1553,(R (R (R Z5482 u39 39) u86 86) u103 103),Z1553,Z1553⟩,⟨(R u49 Z2578 49),Z6432,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3975,(R (R Z7637 u92 92) u116 116),Z3975,Z3975⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4064 u86 86),(R Z7735 u116 116),(R u65 Z32 65)⟩,⟨Z724,Z5015,Z724,Z724⟩,⟨(R u93 Z1595 93),Z5531,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2731,(R Z6502 u92 92),Z2731,Z2731⟩⟩,⟨⟨(R Z191 u84 84),(R Z4352 u86 86),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1008,(R (R Z5140 u39 39) u103 103),Z1008,Z1008⟩,⟨(R u108 Z1859 108),Z5692,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R Z6807 u92 92),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64)⟩⟩,⟨⟨Z365,(R Z4753 u86 86),Z365,Z365⟩,⟨(R u56 Z1217 56),Z5278,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z6020 u122 122),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨Z3505,(R (R Z7193 u16 16) u80 80),Z3505,Z3505⟩⟩,⟨⟨Z511,Z4907,Z511,Z511⟩,⟨Z1424,(R Z5411 u84 84),Z1424,Z1424⟩,⟨(R (R (R (R Z2456 u44 44) u46 46) u47 47) u64 64),(R (R (R Z6306 u16 16) u80 80) u92 92),(R (R (R (R Z2456 u44 44) u46 46) u47 47) u64 64),(R (R (R (R Z2456 u44 44) u46 46) u47 47) u64 64)⟩,⟨Z3758,(R (R (R (R Z7442 u16 16) u80 80) u92 92) u123 123),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4159 u39 39) u103 103),Z7808,(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5050,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5566,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2787,(R Z6558 u122 122),Z2787,Z2787⟩⟩,⟨⟨Z261,Z4487,Z261,Z261⟩,⟨Z1111,Z5178,Z1111,Z1111⟩,⟨(R Z1945 u46 46),Z5737,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z3319,Z6844,Z3319,Z3319⟩⟩,⟨⟨Z398,(R Z4789 u84 84),Z398,Z398⟩,⟨(R u93 Z1281 93),(R (R Z5317 u84 84) u86 86),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u108 Z2220 108),(R Z6090 u122 122),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3575,(R (R Z7303 u16 16) u80 80),Z3575,Z3575⟩⟩,⟨⟨Z544,Z4936,Z544,Z544⟩,⟨(R u93 Z1486 93),(R Z5436 u86 86),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2509 113),(R (R Z6334 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3801,(R (R (R Z7474 u16 16) u80 80) u116 116),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4254 u84 84) u86 86),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z941,(R Z5082 u84 84),Z941,Z941⟩,⟨Z1765,Z5616,Z1765,Z1765⟩,⟨(R u56 Z2846 56),Z6616,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R Z297 u86 86),Z4600,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1173,(R Z5212 u86 86),Z1173,Z1173⟩,⟨Z1973,Z5810,Z1973,Z1973⟩,⟨Z3359,(R (R Z6936 u16 16) u80 80),Z3359,Z3359⟩⟩,⟨⟨Z459,Z4814,Z459,Z459⟩,⟨Z1332,(R Z5342 u84 84),Z1332,Z1332⟩,⟨(R u124 (R u108 Z2287 108) 124),(R (R Z6173 u16 16) u80 80),(R u124 (R u108 Z2287 108) 124),(R u124 (R u108 Z2287 108) 124)⟩,⟨Z3632,(R (R (R Z7400 u16 16) u80 80) u92 92),Z3632,Z3632⟩⟩,⟨⟨Z564,(R Z4965 u86 86),Z564,Z564⟩,⟨(R u29 Z1503 29),(R Z5458 u86 86),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2528 49),(R Z6396 u123 123),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3875,(R Z7517 u92 92),Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z159,(R Z4296 u84 84),Z159,Z159⟩,⟨Z992,Z5110,Z992,Z992⟩,⟨Z1828,Z5658,Z1828,Z1828⟩,⟨(R u62 Z2964 62),(R Z6773 u116 116),(R u62 Z2964 62),(R u62 Z2964 62)⟩⟩,⟨⟨Z334,Z4676,Z334,Z334⟩,⟨Z1201,Z5241,Z1201,Z1201⟩,⟨Z2074,Z5974,Z2074,Z2074⟩,⟨Z3454,(R (R Z7074 u16 16) u80 80),Z3454,Z3454⟩⟩,⟨⟨Z492,Z4854,Z492,Z492⟩,⟨Z1381,(R (R (R Z5374 u39 39) u84 84) u103 103),Z1381,Z1381⟩,⟨(R u109 Z2324 109),(R (R Z6236 u16 16) u80 80),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3675,(R (R (R Z7421 u16 16) u80 80) u123 123),Z3675,Z3675⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4990,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1557 29),(R Z5489 u86 86),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2588 49),(R Z6452 u92 92),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨(R Z3986 u84 84),Z7643,(R Z3986 u84 84),(R Z3986 u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z3992 u86 86),Z7663,(R u65 Z19 65)⟩,⟨(R u109 (R u93 Z663 93) 109),Z4996,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1568 29),Z5509,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2614 113),Z6464,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z165,(R Z4319 u86 86),Z165,Z165⟩,⟨Z997,Z5121,Z997,Z997⟩,⟨(R Z1840 u44 44),(R (R Z5672 u39 39) u103 103),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨Z3016,(R (R Z6783 u16 16) u80 80),Z3016,Z3016⟩⟩,⟨⟨(R Z349 u103 103),(R Z4736 u86 86),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1206,(R (R Z5250 u39 39) u103 103),Z1206,Z1206⟩,⟨(R Z2082 u120 120),Z5990,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨Z3462,Z7082,Z3462,Z3462⟩⟩,⟨⟨Z499,Z4869,Z499,Z499⟩,⟨(R Z1407 u92 92),(R (R (R Z5382 u39 39) u84 84) u103 103),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2359 109),Z6262,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3710,(R (R (R Z7428 u16 16) u80 80) u116 116),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4104,(R Z7746 u123 123),(R u1 Z38 1)⟩,⟨(R Z772 u80 80),Z5023,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R Z1630 u16 16) u64 64),Z5546,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u62 (R u56 Z2748 56) 62),(R (R Z6524 u92 92) u122 122),(R u62 (R u56 Z2748 56) 62),(R u62 (R u56 Z2748 56) 62)⟩⟩,⟨⟨(R u1 Z207 1),Z4435,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u29 Z1050 29),(R (R Z5157 u39 39) u103 103),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u109 Z1905 109),Z5711,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R Z3237 u47 47) u61 61),Z6820,(R (R Z3237 u47 47) u61 61),(R (R Z3237 u47 47) u61 61)⟩⟩,⟨⟨(R Z378 u16 16),Z4770,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1235,(R (R Z5287 u39 39) u103 103),Z1235,Z1235⟩,⟨(R u108 Z2173 108),Z6040,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3524,(R Z7209 u116 116),Z3524,Z3524⟩⟩,⟨⟨Z522,(R (R Z4913 u39 39) u103 103),Z522,Z522⟩,⟨(R Z1437 u60 60),(R Z5422 u86 86),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u128 (R u108 Z2467 108) 128),(R (R Z6313 u16 16) u80 80),(R u128 (R u108 Z2467 108) 128),(R u128 (R u108 Z2467 108) 128)⟩,⟨Z3763,(R (R (R Z7451 u16 16) u80 80) u123 123),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4196 u86 86),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z901,Z5062,Z901,Z901⟩,⟨Z1736,Z5589,Z1736,Z1736⟩,⟨(R u56 Z2796 56),(R Z6578 u116 116),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z270,(R (R Z4524 u39 39) u103 103),Z270,Z270⟩,⟨Z1119,(R Z5195 u84 84),Z1119,Z1119⟩,⟨Z1954,(R (R Z5763 u39 39) u103 103),Z1954,Z1954⟩,⟨Z3326,(R Z6857 u116 116),Z3326,Z3326⟩⟩,⟨⟨(R Z404 u80 80),(R Z4798 u84 84),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1304,(R (R Z5322 u84 84) u86 86),Z1304,Z1304⟩,⟨(R u108 Z2270 108),(R (R Z6112 u16 16) u80 80),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3591,(R Z7332 u92 92),Z3591,Z3591⟩⟩,⟨⟨Z551,(R (R (R Z4944 u39 39) u84 84) u103 103),Z551,Z551⟩,⟨(R u93 Z1491 93),(R Z5444 u86 86),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2514 113),Z6350,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3830,(R (R (R Z7481 u16 16) u80 80) u123 123),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4268 u84 84),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z960,(R Z5090 u86 86),Z960,Z960⟩,⟨(R Z1812 u103 103),(R (R Z5625 u39 39) u103 103),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u56 Z2856 56),(R (R Z6664 u116 116) u122 122),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨Z305,(R (R Z4623 u39 39) u103 103),Z305,Z305⟩,⟨Z1180,(R Z5217 u86 86),Z1180,Z1180⟩,⟨Z2041,(R (R Z5827 u39 39) u103 103),Z2041,Z2041⟩,⟨Z3393,Z6946,Z3393,Z3393⟩⟩,⟨⟨Z470,Z4828,Z470,Z470⟩,⟨(R (R Z1355 u92 92) u122 122),(R Z5353 u84 84),(R (R Z1355 u92 92) u122 122),(R (R Z1355 u92 92) u122 122)⟩,⟨(R u109 Z2313 109),Z6194,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3641,(R (R Z7406 u16 16) u80 80),Z3641,Z3641⟩⟩,⟨⟨Z579,(R (R Z4971 u39 39) u103 103),Z579,Z579⟩,⟨(R u29 Z1508 29),(R Z5472 u86 86),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2554 113),Z6412,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3880,(R Z7567 u92 92),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4020 u39 39) u103 103),(R Z7689 u92 92),(R u65 Z24 65)⟩,⟨(R (R Z694 u16 16) u46 46),(R (R Z5004 u39 39) u103 103),(R (R Z694 u16 16) u46 46),(R (R Z694 u16 16) u46 46)⟩,⟨(R u93 Z1582 93),Z5516,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R Z2652 u60 60),Z6478,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z174,(R (R (R Z4340 u39 39) u86 86) u103 103),Z174,Z174⟩,⟨Z1001,Z5129,Z1001,Z1001⟩,⟨(R u108 Z1846 108),Z5679,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R Z3022 u60 60),(R (R Z6788 u16 16) u80 80),(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨Z353,Z4740,Z353,Z353⟩,⟨(R u56 Z1210 56),Z5259,(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u109 Z2116 109),Z5998,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z3489,(R Z7089 u116 116),Z3489,Z3489⟩⟩,⟨⟨Z504,(R (R Z4878 u39 39) u103 103),Z504,Z504⟩,⟨(R (R Z1411 u92 92) u123 123),(R (R (R Z5390 u39 39) u84 84) u103 103),(R (R Z1411 u92 92) u123 123),(R (R Z1411 u92 92) u123 123)⟩,⟨(R Z2381 u126 126),(R (R Z6293 u16 16) u80 80),(R Z2381 u126 126),(R Z2381 u126 126)⟩,⟨Z3722,(R (R (R Z7432 u16 16) u80 80) u123 123),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4128 u84 84),Z7772,(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z5031 u39 39) u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1653 u80 80) u92 92),Z5553,(R (R Z1653 u80 80) u92 92),(R (R Z1653 u80 80) u92 92)⟩,⟨(R u62 Z2754 62),Z6538,(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨(R u65 Z232 65),Z4451,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1082 93),(R (R Z5165 u39 39) u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1925,Z5720,Z1925,Z1925⟩,⟨(R u128 (R u124 Z3296 124) 128),(R Z6831 u92 92),(R u128 (R u124 Z3296 124) 128),(R u128 (R u124 Z3296 124) 128)⟩⟩,⟨⟨Z383,Z4777,Z383,Z383⟩,⟨(R (R Z1252 u84 84) u120 120),Z5298,(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,⟨Z2205,Z6054,Z2205,Z2205⟩,⟨Z3531,(R (R Z7295 u16 16) u80 80),Z3531,Z3531⟩⟩,⟨⟨Z531,Z4923,Z531,Z531⟩,⟨(R u29 Z1473 29),(R Z5426 u86 86),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u128 (R u108 Z2478 108) 128),(R (R Z6320 u16 16) u80 80),(R u128 (R u108 Z2478 108) 128),(R u128 (R u108 Z2478 108) 128)⟩,⟨Z3769,(R (R (R Z7458 u16 16) u80 80) u122 122),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4215,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z929,Z5072,Z929,Z929⟩,⟨Z1751,Z5599,Z1751,Z1751⟩,⟨(R Z2835 u120 120),(R Z6592 u122 122),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z284,(R (R Z4560 u39 39) u103 103),Z284,Z284⟩,⟨Z1155,(R Z5202 u84 84),Z1155,Z1155⟩,⟨Z1962,(R (R Z5790 u39 39) u103 103),Z1962,Z1962⟩,⟨Z3333,(R Z6869 u116 116),Z3333,Z3333⟩⟩,⟨⟨Z429,(R Z4802 u86 86),Z429,Z429⟩,⟨Z1317,(R Z5330 u84 84),Z1317,Z1317⟩,⟨(R u108 Z2277 108),Z6130,(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨Z3614,Z7354,Z3614,Z3614⟩⟩,⟨⟨Z557,(R Z4954 u86 86),Z557,Z557⟩,⟨(R u93 Z1495 93),(R Z5448 u86 86),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2521 113),(R Z6360 u92 92),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3856,(R Z7495 u116 116),Z3856,Z3856⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4280 u84 84),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z983 u84 84),(R Z5095 u86 86),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R Z1817 u103 103),Z5637,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R (R u56 Z2865 56) u64 64),(R Z6692 u122 122),(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨Z321,(R (R Z4631 u39 39) u103 103),Z321,Z321⟩,⟨Z1187,Z5225,Z1187,Z1187⟩,⟨(R u56 Z2046 56),Z5846,(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨Z3401,Z6951,Z3401,Z3401⟩⟩,⟨⟨Z476,Z4838,Z476,Z476⟩,⟨(R (R Z1359 u92 92) u122 122),(R Z5362 u84 84),(R (R Z1359 u92 92) u122 122),(R (R Z1359 u92 92) u122 122)⟩,⟨(R u109 Z2317 109),Z6204,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3649,(R (R Z7411 u16 16) u80 80),Z3649,Z3649⟩⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4978,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u93 Z1529 93),(R Z5476 u86 86),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨Z2575,Z6420,Z2575,Z2575⟩,⟨Z3884,(R Z7583 u92 92),Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4032,(R Z7707 u92 92),(R u65 Z28 65)⟩,⟨(R Z720 u80 80),Z5011,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1592 93),(R (R Z5524 u39 39) u103 103),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u113 Z2714 113),(R Z6496 u92 92),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z188 u84 84),(R Z4349 u86 86),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1005,Z5133,Z1005,Z1005⟩,⟨(R u108 Z1853 108),(R (R Z5686 u39 39) u103 103),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6800 u116 116),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z359,Z4746,Z359,Z359⟩,⟨(R u56 Z1214 56),(R (R Z5269 u39 39) u103 103),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z2136,Z6012,Z2136,Z2136⟩,⟨Z3498,(R (R Z7190 u16 16) u80 80),Z3498,Z3498⟩⟩,⟨⟨Z508,Z4897,Z508,Z508⟩,⟨Z1418,(R Z5398 u84 84),Z1418,Z1418⟩,⟨(R u109 Z2424 109),(R (R Z6300 u16 16) u80 80),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3739,(R (R (R (R Z7438 u16 16) u80 80) u92 92) u116 116),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4148,(R Z7803 u116 116),(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z5041,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5560 u39 39) u103 103),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R (R Z2784 u86 86) u120 120) u126 126),Z6552,(R (R (R Z2784 u86 86) u120 120) u126 126),(R (R (R Z2784 u86 86) u120 120) u126 126)⟩⟩,⟨⟨Z249,(R (R Z4481 u39 39) u103 103),Z249,Z249⟩,⟨Z1105,Z5172,Z1105,Z1105⟩,⟨Z1937,(R (R Z5731 u39 39) u103 103),Z1937,Z1937⟩,⟨(R u128 (R (R Z3314 u120 120) u126 126) 128),Z6839,(R u128 (R (R Z3314 u120 120) u126 126) 128),(R u128 (R (R Z3314 u120 120) u126 126) 128)⟩⟩,⟨⟨Z391,(R Z4785 u84 84),Z391,Z391⟩,⟨(R u29 Z1266 29),(R (R Z5314 u84 84) u86 86),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R (R Z2212 u44 44) u47 47),(R Z6078 u116 116),(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨Z3566,(R (R Z7299 u16 16) u80 80),Z3566,Z3566⟩⟩,⟨⟨Z541,Z4928,Z541,Z541⟩,⟨(R (R u29 Z1483 29) u61 61),(R Z5433 u86 86),(R (R u29 Z1483 29) u61 61),(R (R u29 Z1483 29) u61 61)⟩,⟨(R u113 Z2506 113),(R (R Z6330 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3793,(R (R Z7464 u16 16) u80 80),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4227,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z933 u84 84),(R Z5079 u84 84),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1761,Z5607,Z1761,Z1761⟩,⟨(R u56 Z2841 56),(R Z6608 u116 116),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R Z294 u86 86),Z4595,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1170,(R Z5209 u86 86),Z1170,Z1170⟩,⟨Z1969,Z5797,Z1969,Z1969⟩,⟨Z3351,Z6887,Z3351,Z3351⟩⟩,⟨⟨(R u65 Z446 65),(R Z4808 u86 86),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1327,(R Z5339 u84 84),Z1327,Z1327⟩,⟨(R u124 (R u108 Z2282 108) 124),Z6154,(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩,⟨Z3618,(R Z7371 u116 116),Z3618,Z3618⟩⟩,⟨⟨Z561,(R Z4959 u86 86),Z561,Z561⟩,⟨Z1500,(R Z5455 u86 86),Z1500,Z1500⟩,⟨(R u49 Z2525 49),(R Z6378 u116 116),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3868,Z7508,Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z146,(R Z4288 u84 84),Z146,Z146⟩,⟨Z988,Z5102,Z988,Z988⟩,⟨Z1822,Z5654,Z1822,Z1822⟩,⟨(R (R Z2942 u122 122) u123 123),Z6766,(R (R Z2942 u122 122) u123 123),(R (R Z2942 u122 122) u123 123)⟩⟩,⟨⟨Z329,Z4655,Z329,Z329⟩,⟨Z1196,Z5234,Z1196,Z1196⟩,⟨(R u56 Z2050 56),Z5968,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨Z3434,(R (R Z7069 u16 16) u80 80),Z3434,Z3434⟩⟩,⟨⟨Z486,Z4844,Z486,Z486⟩,⟨Z1370,(R Z5368 u84 84),Z1370,Z1370⟩,⟨(R u109 Z2321 109),Z6220,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3670,(R (R Z7415 u16 16) u80 80),Z3670,Z3670⟩⟩,⟨⟨(R u108 Z600 108),(R (R Z4983 u39 39) u103 103),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u29 Z1554 29),(R (R (R Z5483 u39 39) u86 86) u103 103),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2579 49),Z6434,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3976,(R Z7638 u92 92),Z3976,Z3976⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4084,Z7737,(R u65 Z34 65)⟩,⟨(R (R Z747 u16 16) u47 47),Z5016,(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨Z1606,Z5533,Z1606,Z1606⟩,⟨Z2734,(R (R Z6510 u92 92) u116 116),Z2734,Z2734⟩⟩,⟨⟨(R Z192 u84 84),Z4386,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1009,Z5143,Z1009,Z1009⟩,⟨(R u108 Z1862 108),Z5693,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z3211,(R Z6812 u116 116),Z3211,Z3211⟩⟩,⟨⟨Z366,Z4755,Z366,Z366⟩,⟨Z1218,Z5279,Z1218,Z1218⟩,⟨(R (R Z2158 u44 44) u46 46),(R Z6024 u123 123),(R (R Z2158 u44 44) u46 46),(R (R Z2158 u44 44) u46 46)⟩,⟨Z3506,(R (R Z7194 u16 16) u80 80),Z3506,Z3506⟩⟩,⟨⟨Z512,Z4908,Z512,Z512⟩,⟨Z1425,(R Z5418 u86 86),Z1425,Z1425⟩,⟨(R (R (R (R Z2457 u16 16) u44 44) u46 46) u47 47),(R (R (R Z6308 u16 16) u80 80) u92 92),(R (R (R (R Z2457 u16 16) u44 44) u46 46) u47 47),(R (R (R (R Z2457 u16 16) u44 44) u46 46) u47 47)⟩,⟨Z3759,(R (R Z7444 u16 16) u80 80),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4160 u39 39) u103 103),(R Z7833 u116 116),(R u65 Z66 65)⟩,⟨Z883,(R Z5058 u86 86),Z883,Z883⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5567,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u56 Z2789 56),(R Z6560 u122 122),(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨Z262,Z4492,Z262,Z262⟩,⟨Z1114,Z5182,Z1114,Z1114⟩,⟨(R Z1946 u46 46),Z5738,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z3320,(R Z6846 u123 123),Z3320,Z3320⟩⟩,⟨⟨(R Z400 u80 80),(R Z4790 u84 84),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u93 Z1286 93),(R (R Z5318 u84 84) u86 86),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u108 Z2222 108),(R Z6092 u122 122),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3581,(R (R (R Z7305 u16 16) u80 80) u123 123),Z3581,Z3581⟩⟩,⟨⟨Z545,(R (R Z4937 u84 84) u86 86),Z545,Z545⟩,⟨(R u93 Z1487 93),(R Z5437 u86 86),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2510 113),(R (R Z6336 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3823,(R (R (R Z7475 u16 16) u80 80) u116 116),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4256 u84 84) u86 86),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z953,(R Z5083 u84 84),Z953,Z953⟩,⟨(R Z1788 u39 39),(R (R Z5617 u39 39) u103 103),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u56 Z2847 56),(R Z6620 u122 122),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨(R Z298 u86 86),Z4602,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1175,(R Z5213 u86 86),Z1175,Z1175⟩,⟨Z1974,(R (R Z5817 u39 39) u103 103),Z1974,Z1974⟩,⟨Z3372,(R (R Z6938 u16 16) u80 80),Z3372,Z3372⟩⟩,⟨⟨Z460,Z4815,Z460,Z460⟩,⟨Z1333,(R Z5343 u84 84),Z1333,Z1333⟩,⟨(R u124 (R u108 Z2288 108) 124),(R (R Z6174 u16 16) u80 80),(R u124 (R u108 Z2288 108) 124),(R u124 (R u108 Z2288 108) 124)⟩,⟨Z3633,(R (R Z7401 u16 16) u80 80),Z3633,Z3633⟩⟩,⟨⟨Z565,Z4966,Z565,Z565⟩,⟨(R u62 (R u29 Z1504 29) 62),(R Z5459 u86 86),(R u62 (R u29 Z1504 29) 62),(R u62 (R u29 Z1504 29) 62)⟩,⟨(R u49 Z2529 49),Z6402,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3876,Z7522,Z3876,Z3876⟩⟩⟩,⟨⟨⟨Z160,(R Z4312 u84 84),Z160,Z160⟩,⟨Z993,Z5114,Z993,Z993⟩,⟨Z1830,Z5662,Z1830,Z1830⟩,⟨(R u62 Z2965 62),(R (R Z6779 u16 16) u80 80),(R u62 Z2965 62),(R u62 Z2965 62)⟩⟩,⟨⟨Z340,Z4705,Z340,Z340⟩,⟨Z1202,Z5242,Z1202,Z1202⟩,⟨(R (R Z2077 u103 103) u120 120),Z5980,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨Z3455,(R (R (R Z7076 u16 16) u80 80) u116 116),Z3455,Z3455⟩⟩,⟨⟨Z495,Z4858,Z495,Z495⟩,⟨Z1382,(R Z5375 u84 84),Z1382,Z1382⟩,⟨(R u109 Z2325 109),Z6238,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3677,(R (R (R Z7423 u16 16) u80 80) u92 92),Z3677,Z3677⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4991,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1564 29),(R Z5493 u86 86),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2589 49),Z6454,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨(R Z3988 u84 84),(R Z7646 u116 116),(R Z3988 u84 84),(R Z3988 u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4003,(R Z7673 u116 116),(R u65 Z20 65)⟩,⟨(R u109 (R u93 Z664 93) 109),Z4997,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1569 29),Z5510,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2617 113),(R Z6470 u116 116),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z166,(R Z4335 u86 86),Z166,Z166⟩,⟨Z998,Z5122,Z998,Z998⟩,⟨Z1841,Z5673,Z1841,Z1841⟩,⟨Z3018,(R (R Z6784 u16 16) u80 80),Z3018,Z3018⟩⟩,⟨⟨(R Z350 u103 103),Z4737,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1207,Z5252,Z1207,Z1207⟩,⟨(R u45 Z2084 45),Z5992,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z3463,(R Z7084 u92 92),Z3463,Z3463⟩⟩,⟨⟨Z501,Z4871,Z501,Z501⟩,⟨(R (R Z1408 u92 92) u123 123),(R Z5383 u84 84),(R (R Z1408 u92 92) u123 123),(R (R Z1408 u92 92) u123 123)⟩,⟨(R u109 Z2360 109),(R Z6270 u116 116),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3716,(R (R Z7429 u16 16) u80 80),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4117,(R Z7755 u116 116),(R u1 Z39 1)⟩,⟨(R Z773 u80 80),Z5028,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R Z1631 u16 16) u64 64),Z5550,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u62 (R u56 Z2749 56) 62),(R (R Z6528 u92 92) u123 123),(R u62 (R u56 Z2749 56) 62),(R u62 (R u56 Z2749 56) 62)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4439 u39 39) u103 103),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u29 Z1051 29),Z5159,(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u109 Z1906 109),(R (R Z5717 u39 39) u103 103),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u128 Z3245 128),(R Z6823 u116 116),(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨(R Z379 u16 16),Z4773,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R (R (R Z1249 u84 84) u86 86) u120 120),(R (R Z5291 u39 39) u103 103),(R (R (R Z1249 u84 84) u86 86) u120 120),(R (R (R Z1249 u84 84) u86 86) u120 120)⟩,⟨(R u108 Z2177 108),(R (R Z6042 u16 16) u80 80),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3527,(R Z7240 u92 92),Z3527,Z3527⟩⟩,⟨⟨Z525,Z4916,Z525,Z525⟩,⟨(R u29 Z1468 29),(R (R (R Z5423 u39 39) u86 86) u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u128 Z2469 128),(R (R Z6314 u16 16) u80 80),(R u128 Z2469 128),(R u128 Z2469 128)⟩,⟨Z3764,(R (R Z7453 u16 16) u80 80),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4203,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z905,Z5064,Z905,Z905⟩,⟨Z1737,(R (R Z5590 u39 39) u103 103),Z1737,Z1737⟩,⟨Z2828,Z6584,Z2828,Z2828⟩⟩,⟨⟨Z275,Z4528,Z275,Z275⟩,⟨Z1121,(R Z5197 u84 84),Z1121,Z1121⟩,⟨Z1957,(R (R Z5767 u39 39) u103 103),Z1957,Z1957⟩,⟨Z3327,Z6858,Z3327,Z3327⟩⟩,⟨⟨(R Z405 u80 80),(R Z4799 u86 86),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1307,(R Z5327 u84 84),Z1307,Z1307⟩,⟨(R u124 (R u108 Z2271 108) 124),Z6114,(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,⟨Z3595,Z7338,Z3595,Z3595⟩⟩,⟨⟨Z554,(R Z4947 u84 84),Z554,Z554⟩,⟨(R u93 Z1492 93),(R Z5445 u86 86),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2515 113),Z6354,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3842,(R (R (R Z7484 u16 16) u80 80) u123 123),Z3842,Z3842⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4274 u84 84),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z962,(R Z5091 u86 86),Z962,Z962⟩,⟨(R Z1813 u103 103),(R (R Z5626 u39 39) u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u56 Z2859 56),(R (R Z6666 u116 116) u123 123),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z308,(R (R Z4624 u39 39) u103 103),Z308,Z308⟩,⟨Z1181,(R Z5221 u86 86),Z1181,Z1181⟩,⟨(R u56 Z2042 56),(R (R Z5831 u39 39) u103 103),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z3395,(R Z6948 u92 92),Z3395,Z3395⟩⟩,⟨⟨Z471,(R (R Z4830 u39 39) u103 103),Z471,Z471⟩,⟨(R (R Z1356 u92 92) u122 122),(R (R (R Z5355 u39 39) u84 84) u103 103),(R (R Z1356 u92 92) u122 122),(R (R Z1356 u92 92) u122 122)⟩,⟨(R u109 Z2314 109),Z6198,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3642,(R (R Z7407 u16 16) u80 80),Z3642,Z3642⟩⟩,⟨⟨(R Z586 u16 16),Z4972,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u62 (R u29 Z1509 29) 62),(R (R (R Z5473 u39 39) u86 86) u103 103),(R u62 (R u29 Z1509 29) 62),(R u62 (R u29 Z1509 29) 62)⟩,⟨(R u113 Z2555 113),Z6414,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3881,(R Z7572 u116 116),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4023,(R (R Z7691 u92 92) u116 116),(R u65 Z25 65)⟩,⟨(R (R Z695 u16 16) u46 46),Z5005,(R (R Z695 u16 16) u46 46),(R (R Z695 u16 16) u46 46)⟩,⟨(R u93 Z1583 93),Z5520,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2682 49),Z6480,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z178,(R Z4341 u86 86),Z178,Z178⟩,⟨Z1002,(R (R Z5130 u39 39) u103 103),Z1002,Z1002⟩,⟨Z1848,(R (R Z5680 u39 39) u103 103),Z1848,Z1848⟩,⟨(R Z3024 u60 60),(R (R (R Z6791 u16 16) u80 80) u123 123),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z354,Z4742,Z354,Z354⟩,⟨(R u56 Z1211 56),(R (R Z5260 u39 39) u103 103),(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨(R u109 Z2121 109),Z6000,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3491,(R Z7107 u92 92),Z3491,Z3491⟩⟩,⟨⟨Z505,(R (R Z4882 u39 39) u103 103),Z505,Z505⟩,⟨Z1414,(R (R (R Z5391 u39 39) u84 84) u103 103),Z1414,Z1414⟩,⟨(R u109 Z2412 109),(R (R Z6294 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3733,(R (R (R Z7434 u16 16) u80 80) u92 92),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4132 u86 86),(R Z7774 u123 123),(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z5035 u39 39) u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5554,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2781 u120 120) u126 126),Z6540,(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩⟩,⟨⟨(R u65 Z233 65),Z4452,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1083 93),(R (R Z5166 u39 39) u103 103),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1928,(R (R Z5725 u39 39) u103 103),Z1928,Z1928⟩,⟨(R u128 (R u124 Z3297 124) 128),(R (R Z6833 u92 92) u116 116),(R u128 (R u124 Z3297 124) 128),(R u128 (R u124 Z3297 124) 128)⟩⟩,⟨⟨Z385,Z4779,Z385,Z385⟩,⟨(R (R (R Z1253 u84 84) u86 86) u120 120),Z5302,(R (R (R Z1253 u84 84) u86 86) u120 120),(R (R (R Z1253 u84 84) u86 86) u120 120)⟩,⟨Z2209,Z6062,Z2209,Z2209⟩,⟨Z3536,(R (R (R Z7296 u16 16) u80 80) u92 92),Z3536,Z3536⟩⟩,⟨⟨Z532,Z4924,Z532,Z532⟩,⟨(R u29 Z1474 29),(R Z5430 u86 86),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u49 Z2490 49),(R (R (R Z6326 u16 16) u80 80) u116 116),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3771,(R (R (R Z7459 u16 16) u80 80) u123 123),Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4219,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z930 u84 84) u86 86),(R (R Z5073 u84 84) u86 86),(R (R Z930 u84 84) u86 86),(R (R Z930 u84 84) u86 86)⟩,⟨Z1756,(R (R Z5600 u39 39) u103 103),Z1756,Z1756⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z6594 u123 123),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z286,Z4563,Z286,Z286⟩,⟨Z1158,(R Z5203 u84 84),Z1158,Z1158⟩,⟨Z1963,(R (R Z5791 u39 39) u103 103),Z1963,Z1963⟩,⟨Z3335,(R Z6870 u116 116),Z3335,Z3335⟩⟩,⟨⟨(R u65 Z434 65),(R Z4804 u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1321,(R (R (R Z5332 u39 39) u84 84) u103 103),Z1321,Z1321⟩,⟨(R u124 (R u108 Z2278 108) 124),Z6134,(R u124 (R u108 Z2278 108) 124),(R u124 (R u108 Z2278 108) 124)⟩,⟨Z3615,(R Z7356 u116 116),Z3615,Z3615⟩⟩,⟨⟨Z558,(R Z4955 u86 86),Z558,Z558⟩,⟨(R u93 Z1496 93),(R Z5449 u86 86),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2522,Z6362,Z2522,Z2522⟩,⟨Z3857,Z7496,Z3857,Z3857⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z4282 u39 39) u84 84) u103 103),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z984 u84 84),(R Z5096 u86 86),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1818,Z5638,Z1818,Z1818⟩,⟨(R (R u56 Z2866 56) u64 64),(R Z6696 u123 123),(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨(R Z322 u39 39),(R (R Z4632 u39 39) u103 103),(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1190,(R (R Z5227 u39 39) u103 103),Z1190,Z1190⟩,⟨(R u56 Z2047 56),Z5954,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3417,(R Z6953 u116 116),Z3417,Z3417⟩⟩,⟨⟨Z477,Z4840,Z477,Z477⟩,⟨Z1360,(R Z5363 u84 84),Z1360,Z1360⟩,⟨(R u109 Z2318 109),(R Z6210 u116 116),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3651,(R (R (R Z7412 u16 16) u80 80) u92 92),Z3651,Z3651⟩⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z4979,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u93 Z1532 93),(R Z5480 u86 86),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2576 49),(R Z6426 u116 116),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3885,(R Z7618 u116 116),Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4052,(R (R Z7718 u92 92) u116 116),(R u65 Z30 65)⟩,⟨(R Z721 u80 80),(R (R Z5013 u39 39) u103 103),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1593 93),Z5525,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u113 Z2719 113),(R Z6498 u92 92),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z189,(R Z4350 u86 86),Z189,Z189⟩,⟨Z1006,Z5137,Z1006,Z1006⟩,⟨(R u108 Z1855 108),Z5687,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),Z6801,(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨Z360,Z4750,Z360,Z360⟩,⟨Z1215,Z5276,Z1215,Z1215⟩,⟨Z2146,Z6014,Z2146,Z2146⟩,⟨Z3500,(R (R (R Z7191 u16 16) u80 80) u92 92),Z3500,Z3500⟩⟩,⟨⟨Z509,(R Z4905 u84 84),Z509,Z509⟩,⟨Z1419,(R Z5403 u84 84),Z1419,Z1419⟩,⟨(R Z2433 u103 103),(R (R Z6302 u16 16) u80 80),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3741,(R (R (R Z7439 u16 16) u80 80) u92 92),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4152,(R Z7804 u116 116),(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z5042,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5561 u39 39) u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2785 u86 86) u126 126),Z6554,(R (R Z2785 u86 86) u126 126),(R (R Z2785 u86 86) u126 126)⟩⟩,⟨⟨Z250,(R (R Z4483 u39 39) u103 103),Z250,Z250⟩,⟨Z1107,Z5173,Z1107,Z1107⟩,⟨Z1940,Z5732,Z1940,Z1940⟩,⟨Z3317,Z6840,Z3317,Z3317⟩⟩,⟨⟨Z392,(R Z4787 u84 84),Z392,Z392⟩,⟨(R u29 Z1267 29),(R (R Z5315 u84 84) u86 86),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u108 Z2217 108),(R Z6080 u116 116),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3570,(R (R (R Z7301 u16 16) u80 80) u116 116),Z3570,Z3570⟩⟩,⟨⟨Z542,(R (R Z4929 u39 39) u103 103),Z542,Z542⟩,⟨(R u93 Z1484 93),(R Z5434 u86 86),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2507 113),(R (R Z6332 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3794,(R (R (R Z7465 u16 16) u80 80) u122 122),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4231,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z934 u86 86),(R (R (R Z5080 u39 39) u84 84) u103 103),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1762,(R (R Z5609 u39 39) u103 103),Z1762,Z1762⟩,⟨(R u56 Z2843 56),Z6612,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z295,Z4596,Z295,Z295⟩,⟨Z1171,(R Z5210 u86 86),Z1171,Z1171⟩,⟨Z1971,Z5801,Z1971,Z1971⟩,⟨Z3352,(R (R Z6932 u16 16) u80 80),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z447 65),(R Z4812 u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1328,(R Z5340 u84 84),Z1328,Z1328⟩,⟨(R u124 (R u108 Z2284 108) 124),Z6156,(R u124 (R u108 Z2284 108) 124),(R u124 (R u108 Z2284 108) 124)⟩,⟨Z3619,(R (R Z7398 u16 16) u80 80),Z3619,Z3619⟩⟩,⟨⟨Z562,(R Z4960 u86 86),Z562,Z562⟩,⟨(R u29 Z1501 29),(R (R (R Z5456 u39 39) u86 86) u103 103),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2526 49),Z6386,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3873,(R Z7512 u92 92),Z3873,Z3873⟩⟩⟩,⟨⟨⟨Z152,(R Z4292 u84 84),Z152,Z152⟩,⟨Z990,Z5103,Z990,Z990⟩,⟨Z1824,(R (R Z5655 u39 39) u103 103),Z1824,Z1824⟩,⟨(R u62 Z2953 62),Z6769,(R u62 Z2953 62),(R u62 Z2953 62)⟩⟩,⟨⟨Z331,Z4656,Z331,Z331⟩,⟨Z1198,Z5238,Z1198,Z1198⟩,⟨Z2069,(R (R Z5970 u16 16) u80 80),Z2069,Z2069⟩,⟨Z3451,(R (R Z7070 u16 16) u80 80),Z3451,Z3451⟩⟩,⟨⟨Z488,Z4850,Z488,Z488⟩,⟨Z1376,(R Z5372 u84 84),Z1376,Z1376⟩,⟨(R u109 Z2322 109),(R Z6224 u122 122),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3671,(R (R (R Z7417 u16 16) u80 80) u116 116),Z3671,Z3671⟩⟩,⟨⟨(R u108 Z606 108),Z4985,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u29 Z1555 29),(R (R (R Z5487 u39 39) u86 86) u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2586 49),Z6436,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3983,(R Z7639 u92 92),Z3983,Z3983⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z4088,(R Z7739 u123 123),Z35⟩,⟨(R (R Z748 u16 16) u47 47),Z5020,(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨(R Z1627 u16 16),(R (R Z5534 u39 39) u103 103),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u62 (R u56 Z2736 56) 62),(R (R Z6512 u92 92) u116 116),(R u62 (R u56 Z2736 56) 62),(R u62 (R u56 Z2736 56) 62)⟩⟩,⟨⟨(R Z193 u84 84),Z4387,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1010,Z5147,Z1010,Z1010⟩,⟨(R Z1867 u116 116),Z5697,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),Z6813,(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z369,Z4761,Z369,Z369⟩,⟨(R u56 Z1219 56),Z5280,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R (R Z2159 u44 44) u46 46),Z6030,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z3512,(R (R (R Z7196 u16 16) u80 80) u116 116),Z3512,Z3512⟩⟩,⟨⟨Z513,Z4909,Z513,Z513⟩,⟨Z1427,(R Z5419 u86 86),Z1427,Z1427⟩,⟨(R (R (R (R (R Z2458 u16 16) u44 44) u46 46) u47 47) u64 64),(R (R Z6309 u16 16) u80 80),(R (R (R (R (R Z2458 u16 16) u44 44) u46 46) u47 47) u64 64),(R (R (R (R (R Z2458 u16 16) u44 44) u46 46) u47 47) u64 64)⟩,⟨Z3760,(R (R Z7445 u16 16) u80 80),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4187,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z894,Z5059,Z894,Z894⟩,⟨Z1712,Z5571,Z1712,Z1712⟩,⟨(R u56 Z2791 56),(R Z6564 u123 123),(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨Z263,Z4516,Z263,Z263⟩,⟨Z1116,Z5186,Z1116,Z1116⟩,⟨(R Z1949 u46 46),(R (R Z5753 u39 39) u103 103),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z3321,Z6848,Z3321,Z3321⟩⟩,⟨⟨(R Z401 u80 80),(R (R (R Z4791 u39 39) u84 84) u103 103),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u93 Z1287 93),(R (R (R (R Z5319 u39 39) u84 84) u86 86) u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u108 Z2224 108),Z6102,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3582,Z7310,Z3582,Z3582⟩⟩,⟨⟨Z546,(R Z4941 u84 84),Z546,Z546⟩,⟨(R u93 Z1488 93),(R Z5438 u86 86),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2511 113),(R (R (R Z6340 u16 16) u80 80) u122 122),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3826,(R (R (R (R Z7477 u16 16) u80 80) u116 116) u123 123),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4258 u84 84),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z954,(R Z5087 u84 84),Z954,Z954⟩,⟨Z1789,Z5619,Z1789,Z1789⟩,⟨(R u56 Z2850 56),(R Z6656 u116 116),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R Z299 u86 86),Z4603,(R Z299 u86 86),(R Z299 u86 86)⟩,⟨Z1177,(R (R (R Z5214 u39 39) u86 86) u103 103),Z1177,Z1177⟩,⟨Z1975,(R (R Z5818 u39 39) u103 103),Z1975,Z1975⟩,⟨Z3375,(R (R (R Z6940 u16 16) u80 80) u116 116),Z3375,Z3375⟩⟩,⟨⟨Z465,(R (R Z4818 u39 39) u103 103),Z465,Z465⟩,⟨Z1341,(R (R (R Z5344 u39 39) u84 84) u103 103),Z1341,Z1341⟩,⟨(R u108 Z2290 108),(R (R Z6176 u16 16) u80 80),(R u108 Z2290 108),(R u108 Z2290 108)⟩,⟨Z3635,(R (R Z7402 u16 16) u80 80),Z3635,Z3635⟩⟩,⟨⟨Z567,Z4967,Z567,Z567⟩,⟨(R u29 Z1505 29),(R Z5463 u86 86),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2530 49),Z6404,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3877,(R Z7525 u116 116),Z3877,Z3877⟩⟩⟩,⟨⟨⟨Z161,(R Z4313 u86 86),Z161,Z161⟩,⟨Z994,Z5117,Z994,Z994⟩,⟨Z1831,(R (R Z5664 u39 39) u103 103),Z1831,Z1831⟩,⟨(R Z2970 u60 60),(R (R Z6780 u16 16) u80 80),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z343,Z4733,Z343,Z343⟩,⟨Z1203,Z5246,Z1203,Z1203⟩,⟨(R (R Z2079 u103 103) u120 120),Z5984,(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨Z3456,(R (R Z7077 u16 16) u80 80),Z3456,Z3456⟩⟩,⟨⟨Z496,(R (R Z4860 u39 39) u103 103),Z496,Z496⟩,⟨Z1383,(R Z5376 u84 84),Z1383,Z1383⟩,⟨(R u109 Z2326 109),Z6246,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3703,(R (R Z7424 u16 16) u80 80),Z3703,Z3703⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),Z4992,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1565 29),(R Z5494 u86 86),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2590 49),Z6458,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨(R Z3989 u86 86),(R Z7654 u116 116),(R Z3989 u86 86),(R Z3989 u86 86)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27856 ok27856)
