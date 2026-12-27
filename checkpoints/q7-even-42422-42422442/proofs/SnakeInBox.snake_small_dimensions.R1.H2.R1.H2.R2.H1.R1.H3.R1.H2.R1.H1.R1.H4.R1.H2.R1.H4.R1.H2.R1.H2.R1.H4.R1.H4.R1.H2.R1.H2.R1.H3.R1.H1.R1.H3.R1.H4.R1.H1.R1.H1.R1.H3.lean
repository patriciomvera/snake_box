import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s21885 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 100067101294636) (lf 57349) (lf 57349)) (node (lf 8929043885775664726162) (lf 1130537656016338952) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1777753) (lf 9076861048134287851600) (lf 1777753) (lf 1777753)) (lf 3162391)) (node (node (lf 1006739467) (lf 14362083414) (lf 1006739467) (lf 1006739467)) (node (lf 1548459) (lf 936838890701586468) (lf 1548459) (lf 1548459)) (lf 1892547) (lf 3473761)) (node (node (lf 14429642887) (lf 954858784151945262) (lf 14429642887) (lf 14429642887)) (node (lf 127007083520135) (lf 1130531064315183192) (lf 127007083520135) (lf 127007083520135)) (lf 68726792478765) (lf 548928)) (node (node (lf 7181033515) (lf 116561655005262) (lf 7181033515) (lf 7181033515)) (node (lf 100948774286038799349235726) (lf 8707836057283482812428) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 69826975260727) (lf 13086867520))) (node (node (node (lf 1089541) (lf 11677958190) (lf 1089541) (lf 1089541)) (node (lf 134702591025301) (lf 1130533258238197772) (lf 134702591025301) (lf 134702591025301)) (lf 1827037) (lf 3391797)) (node (node (lf 1171471) (lf 810742499248603180) (lf 1171471) (lf 1171471)) (node (lf 1548469) (lf 1130534359494672422) (lf 1548469) (lf 1548469)) (lf 15638241445) (lf 3195245)) (node (node (lf 221203) (lf 109963243012148) (lf 221203) (lf 221203)) (node (lf 119311039013061) (lf 6789032397843495747592) (lf 119311039013061) (lf 119311039013061)) (lf 69826438291535) (lf 786499)) (node (node (lf 95119232770189) (lf 963882478899740748) (lf 95119232770189) (lf 95119232770189)) (node (lf 1744981) (lf 7674521155976508391444) (lf 1744981) (lf 1744981)) (lf 16577896633) (lf 116561655914580))) (node (node (node (lf 13221601413) (lf 12214599734) (lf 13221601413) (lf 13221601413)) (node (lf 93696104730989123407855638) (lf 1130494775867523092) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 8389369941) (lf 3547567)) (node (node (lf 5436219405) (lf 94566322126892) (lf 5436219405) (lf 5436219405)) (node (lf 1441187619047669808) (lf 1130522266074546232) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 7986798663) (lf 3252619)) (node (node (lf 352291) (lf 954863182198341686) (lf 352291) (lf 352291)) (node (lf 5302231115) (lf 6789149491433807593480) (lf 5302231115) (lf 5302231115)) (lf 16040730801) (lf 94566322036780)) (node (node (lf 61026184060943) (lf 8456732768) (lf 61026184060943) (lf 61026184060943)) (node (lf 134704470204565) (lf 7674674287159932289060) (lf 134704470204565) (lf 134704470204565)) (lf 1024123) (lf 116553870327843))) (node (node (node (lf 11208302727) (lf 1638524) (lf 11208302727) (lf 11208302727)) (node (lf 3825655861) (lf 1130504671606538262) (lf 3825655861) (lf 3825655861)) (lf 1585320401457348688) (lf 3457359)) (node (node (lf 12147925139) (lf 7527091332868290822190) (lf 12147925139) (lf 12147925139)) (node (lf 11953940565910645915652) (lf 1130538759554515012) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 197919140266084) (lf 3473791)) (node (node (lf 1026919682161262724) (lf 112155421147200) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 112713566560397) (lf 7969633027961332547596) (lf 112713566560397) (lf 112713566560397)) (lf 2007157) (lf 107214464319540)) (node (node (lf 8781505959233624260750) (lf 1130484879457419272) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 103367511432038939215151174) (lf 8560118009296671146032) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3187075) (lf 117656066375747)))) (node (node (node (node (lf 1106053) (lf 116559775957036) (lf 1106053) (lf 1106053)) (node (lf 64325255864341) (lf 1130484879725854732) (lf 64325255864341) (lf 64325255864341)) (node (lf 119311441764553) (lf 9076897092324469669996) (lf 119311441764553) (lf 119311441764553)) (lf 3309861)) (node (node (lf 1155085) (lf 1032288) (lf 1155085) (lf 1155085)) (node (lf 2056383) (lf 1130533259848810532) (lf 2056383) (lf 2056383)) (lf 7315726437) (lf 3162467)) (node (node (lf 1543675913) (lf 954858786836348974) (lf 1543675913) (lf 1543675913)) (node (lf 8486466154191170060422) (lf 1130538760896692312) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 13429788191944845590572) (lf 1638595)) (node (node (lf 11745452171) (lf 117661166960726) (lf 11745452171) (lf 11745452171)) (node (lf 5436465229) (lf 7674584203072756809742) (lf 5436465229) (lf 5436465229)) (lf 69826975031351) (lf 117660831105088))) (node (node (node (lf 4630585349) (lf 13423247412) (lf 4630585349) (lf 4630585349)) (node (lf 9002857885867424759972) (lf 1130500273023090702) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 1827027) (lf 3424567)) (node (node (lf 5301985295) (lf 819749698637578284) (lf 5301985295) (lf 5301985295)) (node (lf 4362592303) (lf 1130511270421233712) (lf 4362592303) (lf 4362592303)) (lf 16443547845) (lf 3211631)) (node (node (lf 1810581) (lf 918833285265195060) (lf 1810581) (lf 1810581)) (node (lf 119310502109321) (lf 6789041405042750504968) (lf 119310502109321) (lf 119310502109321)) (lf 13503584176538450182190) (lf 1597564)) (node (node (lf 130304007577765) (lf 963886874261880910) (lf 130304007577765) (lf 130304007577765)) (node (lf 48933972254741) (lf 7674638249566820237332) (lf 48933972254741) (lf 48933972254741)) (lf 16577667257) (lf 13422788675))) (node (node (node (lf 1105927) (lf 13690830912) (lf 1105927) (lf 1105927)) (node (lf 105015777091751) (lf 1130512368053829652) (lf 105015777091751) (lf 105015777091751)) (lf 1810637) (lf 3293509)) (node (node (lf 1225023082331226120) (lf 963864884700430380) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 581699) (lf 1130537659237564472) (lf 581699) (lf 581699)) (lf 16577798375) (lf 3187075)) (node (node (lf 1400995) (lf 7822338321638029361206) (lf 1400995) (lf 1400995)) (node (lf 1053954476615417994) (lf 9076590792574226530312) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 15906513073) (lf 819750793317302307)) (node (node (lf 97318524510375) (lf 137998775836694) (lf 97318524510375) (lf 97318524510375)) (node (lf 9002984002601856041108) (lf 8560226089090658467876) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 68727329366109) (lf 10939531342))) (node (node (node (lf 13355835527) (lf 117661435084876) (lf 13355835527) (lf 13355835527)) (node (lf 12416630964) (lf 1130522263792844822) (lf 12416630964) (lf 12416630964)) (lf 942181) (lf 3424599)) (node (node (lf 14295408773) (lf 109962840244270) (lf 14295408773) (lf 14295408773)) (node (lf 125908377247941) (lf 1130531063107223622) (lf 125908377247941) (lf 125908377247941)) (lf 1908967) (lf 11543085091)) (node (node (lf 10847144912192639614982) (lf 112158642372672) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 130305886822541) (lf 6789140486433576091660) (lf 130305886822541) (lf 130305886822541)) (lf 68727329300565) (lf 109963377139766)) (node (node (lf 4362477615) (lf 1130500272620437512) (lf 4362477615) (lf 4362477615)) (node (lf 122610110881991) (lf 8560262124484747264048) (lf 122610110881991) (lf 122610110881991)) (lf 3318163) (lf 117660831432790)))) (node (node (node (node (lf 1597573) (lf 11543756844) (lf 1597573) (lf 1597573)) (node (lf 93091568025198314593337364) (lf 1130504670935449612) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 119311374647496) (lf 3309863)) (node (node (lf 5167751181) (lf 783720897457799212) (lf 5167751181) (lf 5167751181)) (node (lf 1126004373065187498) (lf 1130500274633703462) (lf 1126004373065187498) (lf 1126004373065187498)) (lf 7852630117) (lf 3309923)) (node (node (lf 5972877321) (lf 95665968349230) (lf 5972877321) (lf 5972877321)) (node (lf 128106595147973) (lf 1130538761970434152) (lf 128106595147973) (lf 128106595147973)) (lf 130307900154029) (lf 639011)) (node (node (lf 24741897609229) (lf 963882476215320652) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027423944) (lf 7231952417295469838350) (lf 14027423944) (lf 14027423944)) (lf 16577880247) (lf 13087244352))) (node (node (node (lf 2483200005) (lf 117659824472116) (lf 2483200005) (lf 2483200005)) (node (lf 9002857885867424645268) (lf 1130517865209397262) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 2056403) (lf 3506491)) (node (node (lf 1006739465) (lf 918844286689706028) (lf 1006739465) (lf 1006739465)) (node (lf 8523341871) (lf 1130531061630828592) (lf 8523341871) (lf 8523341871)) (lf 1892455) (lf 3482023)) (node (node (lf 1237135) (lf 954862082686828596) (lf 1237135) (lf 1237135)) (node (lf 128107668906121) (lf 6789068426640514777096) (lf 128107668906121) (lf 128107668906121)) (lf 131407344877742) (lf 783720896249823267)) (node (node (lf 8707709976289488486564) (lf 117656066375758) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 102762974726248130400632900) (lf 7674584207470803320854) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16443580633) (lf 112155421147203))) (node (node (node (lf 1543626759) (lf 786496) (lf 1543626759) (lf 1543626759)) (node (lf 135801968320663) (lf 1130531059751780372) (lf 135801968320663) (lf 135801968320663)) (lf 8523620447) (lf 3293511)) (node (node (lf 10134659219) (lf 94566456721452) (lf 10134659219) (lf 10134659219)) (node (lf 1630403) (lf 1130517868833275972) (lf 1630403) (lf 1630403)) (lf 16040911047) (lf 3441021)) (node (node (lf 10773348927598900822020) (lf 100064014483510) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 44535388872717) (lf 7969822176946659196936) (lf 44535388872717) (lf 44535388872717)) (lf 1712305) (lf 95668451393582)) (node (node (lf 131403519221903) (lf 138001863180315) (lf 131403519221903) (lf 131403519221903)) (node (lf 48934106587207) (lf 9076734923155465437220) (lf 48934106587207) (lf 48934106587207)) (lf 14020088513050138345532) (lf 8456355907))) (node (node (node (lf 7305658333200028598407) (lf 14227767374) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1007677) (lf 1130537656955863062) (lf 1007677) (lf 1007677)) (lf 876611) (lf 3391835)) (node (node (lf 3691175955) (lf 95665833639982) (lf 3691175955) (lf 3691175955)) (node (lf 8412670172895966150788) (lf 1130538759688732742) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 15638241481) (lf 13087653934)) (node (node (lf 127005338427527) (lf 8456355904) (lf 127005338427527) (lf 127005338427527)) (node (lf 8707854109071898132620) (lf 7969786150348663422988) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16443662549) (lf 100063880175670)) (node (node (lf 11879694508) (lf 891787497707888648) (lf 11879694508) (lf 11879694508)) (node (lf 135804116164807) (lf 9076861034940148318264) (lf 135804116164807) (lf 135804116164807)) (lf 3449251) (lf 10939777120)))) (node (node (node (node (lf 1597575) (lf 13423198254) (lf 1597575) (lf 1597575)) (node (lf 103916265447589) (lf 1130517865075179532) (lf 103916265447589) (lf 103916265447589)) (lf 761883) (lf 3506477)) (node (node (lf 13758472325) (lf 783720901618548780) (lf 13758472325) (lf 13758472325)) (node (lf 4094074925) (lf 1130517866820010022) (lf 4094074925) (lf 4094074925)) (lf 7852564517) (lf 3228009)) (node (node (lf 5973155861) (lf 819754096684089396) (lf 5973155861) (lf 5973155861)) (node (lf 114912455614601) (lf 1130537662861443182) (lf 114912455614601) (lf 114912455614601)) (lf 1067481769849749676) (lf 14362001475)) (node (node (lf 59926403915789) (lf 954875277631717452) (lf 59926403915789) (lf 59926403915789)) (node (lf 16309199059) (lf 8560117990604973473806) (lf 16309199059) (lf 16309199059)) (lf 1112522164304265398) (lf 112163609141324))) (node (node (node (lf 10000343173) (lf 12214337590) (lf 10000343173) (lf 10000343173)) (node (lf 65424767508503) (lf 1130534357884059662) (lf 65424767508503) (lf 65424767508503)) (lf 6510321749) (lf 3440961)) (node (node (lf 5435940873) (lf 918828890305691692) (lf 5435940873) (lf 5435940873)) (node (lf 11806208975238779568176) (lf 1130538758212337712) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 7047274535) (lf 3309941)) (node (node (lf 1826959) (lf 954862085505450036) (lf 1826959) (lf 1826959)) (node (lf 8560262138234951729288) (lf 7674521149379438624776) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 16040960177) (lf 94564442800163)) (node (node (lf 8707709976289488437388) (lf 963886876812034132) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 134704738771141) (lf 7969822184643240591382) (lf 134704738771141) (lf 134704738771141)) (lf 1908921) (lf 112158508154947))) (node (node (node (lf 4764917767) (lf 1638478) (lf 4764917767) (lf 4764917767)) (node (lf 9076626847213796245654) (lf 1130538756333289492) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 1827031) (lf 3457357)) (node (node (lf 945853788350218387) (lf 7822230230848925761582) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 46734412128261) (lf 1130531062973005892) (lf 46734412128261) (lf 46734412128261)) (lf 15503777959) (lf 3359103)) (node (node (lf 125906229436549) (lf 100064014860342) (lf 125906229436549) (lf 125906229436549)) (node (lf 100344827939109294114947140) (lf 9076861008551869251592) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 16443662515) (lf 918833285130903604)) (node (node (lf 8781505959783715651750) (lf 138005084799003) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 65426915254295) (lf 9076861025044543668262) (lf 65426915254295) (lf 65426915254295)) (lf 14093884496544902529118) (lf 116561319788628))) (node (node (node (lf 109960357789828) (lf 117661971955796) (lf 109960357789828) (lf 109960357789828)) (node (lf 1007679) (lf 1130504672546062372) (lf 1007679) (lf 1007679)) (lf 1990885) (lf 3318163)) (node (node (lf 12282159251) (lf 918829986730311726) (lf 12282159251) (lf 12282159251)) (node (lf 12027736546106338197510) (lf 1130533262801600592) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 16040943819) (lf 12215148598)) (node (node (lf 1035927981061849222) (lf 117656200593472) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 44535523106831) (lf 7969822179145682452492) (lf 44535523106831) (lf 44535523106831)) (lf 16443416757) (lf 13423370304)) (node (node (lf 12148170899) (lf 1130522262853320712) (lf 12148170899) (lf 12148170899)) (node (lf 9076798002144061571222) (lf 8707836088069808390212) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3408145) (lf 8456732739))))) (node (node (node (node (node (lf 286725) (lf 11543248940) (lf 286725) (lf 286725)) (node (lf 1482805) (lf 1130538755527983112) (lf 1482805) (lf 1482805)) (node (lf 5973401685) (lf 9076861052532334362712) (lf 5973401685) (lf 5973401685)) (lf 3424537)) (node (node (lf 9597722763) (lf 14362312790) (lf 9597722763) (lf 9597722763)) (node (lf 2056381) (lf 1130517866685792292) (lf 2056381) (lf 2056381)) (lf 1597603) (lf 3490145)) (node (node (lf 14429905047) (lf 963865983540903982) (lf 14429905047) (lf 14429905047)) (node (lf 127008023044231) (lf 1130533263338471512) (lf 127008023044231) (lf 127008023044231)) (lf 68726792429645) (lf 1597504)) (node (node (lf 11745468587) (lf 117661166649422) (lf 11745468587) (lf 11745468587)) (node (lf 100949364644900102929465358) (lf 9076861010750892507148) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 65428660084791) (lf 116553870237760))) (node (node (node (lf 872488965) (lf 11677974574) (lf 872488965) (lf 872488965)) (node (lf 103915996881045) (lf 1130534357749841932) (lf 103915996881045) (lf 103915996881045)) (lf 1810643) (lf 3424565)) (node (node (lf 3154239499) (lf 810742499382820908) (lf 3154239499) (lf 3154239499)) (node (lf 1548461) (lf 1130537658029604902) (lf 1548461) (lf 1548461)) (lf 16443613413) (lf 3244397)) (node (node (lf 221195) (lf 954873084245606452) (lf 221195) (lf 221195)) (node (lf 128107132035269) (lf 7674476113383164837896) (lf 128107132035269) (lf 128107132035269)) (lf 69826438291503) (lf 1597536)) (node (node (lf 130303739125925) (lf 112158508318796) (lf 130303739125925) (lf 130303739125925)) (node (lf 64327135158341) (lf 7969669061156398088212) (lf 64327135158341) (lf 64327135158341)) (lf 2023657) (lf 117661166649411))) (node (node (node (lf 11074183301) (lf 12214829110) (lf 11074183301) (lf 11074183301)) (node (lf 93696104703966975552176150) (lf 1130500273425743892) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 8389369933) (lf 3178821)) (node (node (lf 5436219401) (lf 94566456344620) (lf 5436219401) (lf 5436219401)) (node (lf 1441187618913452080) (lf 1130531062167699512) (lf 1441187618913452080) (lf 1441187618913452080)) (lf 7986798631) (lf 3277175)) (node (node (lf 417827) (lf 100062001102902) (lf 417827) (lf 417827)) (node (lf 15772262603) (lf 6789194527430081380360) (lf 15772262603) (lf 15772262603)) (lf 1941737) (lf 94566456066083)) (node (node (lf 61026049777679) (lf 137997836312584) (lf 61026049777679) (lf 61026049777679)) (node (lf 9003002018649834406084) (lf 7674728330355460833316) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1040507) (lf 116559171977294))) (node (node (node (lf 13355786375) (lf 1638526) (lf 13355786375) (lf 13355786375)) (node (lf 4362543159) (lf 1130511268676403222) (lf 4362543159) (lf 4362543159)) (lf 1585320401457315920) (lf 3391829)) (node (node (lf 14295408787) (lf 819750794927980590) (lf 14295408787) (lf 14295408787)) (node (lf 117111747322053) (lf 1130517868967493702) (lf 117111747322053) (lf 117111747322053)) (lf 197919140266084) (lf 3506559)) (node (node (lf 1368103) (lf 954875276826345536) (lf 1368103) (lf 1368103)) (node (lf 121510062301381) (lf 6789068428839538032652) (lf 121510062301381) (lf 121510062301381)) (lf 68727329415253) (lf 98966986276916)) (node (node (lf 1450033) (lf 1130485978969063432) (lf 1450033) (lf 1450033)) (node (lf 103366625961301253300994070) (lf 8707691961886615994416) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (lf 3195139) (lf 117660831416406)))) (node (node (node (node (lf 1138821) (lf 117659287601196) (lf 1138821) (lf 1138821)) (node (lf 64324987297813) (lf 1130493675819008012) (lf 64324987297813) (lf 64324987297813)) (lf 14564384981) (lf 3326245)) (node (node (lf 3020005387) (lf 1032316) (lf 3020005387) (lf 3020005387)) (node (lf 1466539) (lf 1130534359360454692) (lf 1466539) (lf 1466539)) (lf 7852597349) (lf 3195235)) (node (node (lf 3825393685) (lf 954858786970566702) (lf 3825393685) (lf 3825393685)) (node (lf 1035945575395639430) (lf 1130533264412213352) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 13429720636300764741676) (lf 13690830883)) (node (node (lf 15772016811) (lf 13422788704) (lf 15772016811) (lf 15772016811)) (node (lf 6510223439) (lf 6789194530728616263694) (lf 6510223439) (lf 6510223439)) (lf 13798732086116386390070) (lf 10939531328))) (node (node (node (lf 1409392645) (lf 112162266251316) (lf 1409392645) (lf 1409392645)) (node (lf 9002857885867424759956) (lf 1130504671069667342) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 1827019) (lf 3359035)) (node (node (lf 11745222795) (lf 94563235004460) (lf 11745222795) (lf 11745222795)) (node (lf 8523358271) (lf 1130512369932877872) (lf 8523358271) (lf 8523358271)) (lf 16443547813) (lf 3244399)) (node (node (lf 1548429) (lf 7822338320538517733428) (lf 1548429) (lf 1548429)) (node (lf 128106595131529) (lf 7674485120582419595272) (lf 128106595131529) (lf 128106595131529)) (lf 13503516619794991923246) (lf 1032227)) (node (node (lf 130304812884133) (lf 116556554731598) (lf 130304812884133) (lf 130304812884133)) (node (lf 64327403610133) (lf 7674674278363839266836) (lf 64327403610133) (lf 64327403610133)) (lf 2007273) (lf 13423370364))) (node (node (node (lf 1543577607) (lf 639040) (lf 1543577607) (lf 1543577607)) (node (lf 101717107859607) (lf 1130517865612050452) (lf 101717107859607) (lf 101717107859607)) (lf 1826911) (lf 3342661)) (node (node (lf 1225023082331209736) (lf 963864886579478572) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 614467) (lf 1130538758749208632) (lf 614467) (lf 614467)) (lf 15638257863) (lf 3219847)) (node (node (lf 1466531) (lf 918834387863830582) (lf 1466531) (lf 1466531)) (node (lf 1679437) (lf 7231952413996934955016) (lf 1679437) (lf 1679437)) (lf 1908945) (lf 107214061174830)) (node (node (lf 105015240155303) (lf 137999849668635) (lf 105015240155303) (lf 105015240155303)) (node (lf 9003002017000365523092) (lf 8707800041680603316260) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 68727329366077) (lf 13087014990))) (node (node (node (lf 11208417415) (lf 13690994764) (lf 11208417415) (lf 11208417415)) (node (lf 516157) (lf 1130531059885998102) (lf 516157) (lf 516157)) (lf 827459) (lf 3490135)) (node (node (lf 14295670933) (lf 918829986595995694) (lf 14295670933) (lf 14295670933)) (node (lf 117111747289221) (lf 1130533262130511942) (lf 117111747289221) (lf 117111747289221)) (lf 15638257865) (lf 11544059948)) (node (node (lf 88859811120685952352403462) (lf 116553870327872) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8707854109071898132676) (lf 7674584201973245181964) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 68727329300533) (lf 918834384642531382)) (node (node (lf 4362477613) (lf 1130504670667014152) (lf 4362477613) (lf 4362477613)) (node (lf 135804250415303) (lf 8707836077074692112432) (lf 135804250415303) (lf 135804250415303)) (lf 3326211) (lf 8322285603)))) (node (node (node (node (lf 1138823) (lf 98967723868206) (lf 1138823) (lf 1138823)) (node (lf 101716973740181) (lf 882782497342185484) (lf 101716973740181) (lf 101716973740181)) (lf 778333) (lf 3326247)) (node (node (lf 11610988683) (lf 7527055302971760164908) (lf 11610988683) (lf 11610988683)) (node (lf 4362575925) (lf 1130504672680280102) (lf 4362575925) (lf 4362575925)) (lf 7315693637) (lf 3342691)) (node (node (lf 5973155863) (lf 819754092523339828) (lf 5973155863) (lf 5973155863)) (node (lf 110514274869385) (lf 1130534364192292972) (lf 110514274869385) (lf 110514274869385)) (lf 15906676941) (lf 1335374)) (node (node (lf 26941055082509) (lf 112156629123148) (lf 26941055082509) (lf 26941055082509)) (node (lf 5839167571) (lf 7305739393590442262542) (lf 5839167571) (lf 5839167571)) (lf 16577781975) (lf 10939777088))) (node (node (node (lf 4630683653) (lf 12080382004) (lf 4630683653) (lf 4630683653)) (node (lf 1499191) (lf 1130522263255973902) (lf 1499191) (lf 1499191)) (lf 2056395) (lf 3350935)) (node (node (lf 3288457229) (lf 109962706141228) (lf 3288457229) (lf 3288457229)) (node (lf 12819292335) (lf 1130533260654116912) (lf 12819292335) (lf 12819292335)) (lf 7449944167) (lf 3178869)) (node (node (lf 1564823) (lf 98964368638004) (lf 1564823) (lf 1564823)) (node (lf 8560262142083443769540) (lf 7674512142180183867400) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 16040960233) (lf 107213926957100)) (node (node (lf 8707655931444491223180) (lf 117656200593486) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 102762089264516544363790356) (lf 6789194535126662774806) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 16443580601) (lf 112163272900684))) (node (node (node (lf 2617368583) (lf 1015872) (lf 2617368583) (lf 2617368583)) (node (lf 7010591510958326464662) (lf 1130533258775068692) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 6376054863) (lf 3342663)) (node (node (lf 12013707411) (lf 810743594733699118) (lf 12013707411) (lf 12013707411)) (node (lf 1663171) (lf 972885277557686299) (lf 1663171) (lf 1663171)) (lf 16040911015) (lf 3473789)) (node (node (lf 99517413499013) (lf 954863185017077814) (lf 99517413499013) (lf 99517413499013)) (node (lf 59928820162573) (lf 8560117987306438590472) (lf 59928820162573) (lf 59928820162573)) (lf 1071986469257216176) (lf 95665967882286)) (node (node (lf 131403384971407) (lf 138002668584987) (lf 131403384971407) (lf 131403384971407)) (node (lf 52232775721031) (lf 9076861023945032040484) (lf 52232775721031) (lf 52232775721031)) (lf 114852565098911132447113276) (lf 13087260750))) (node (node (node (lf 1122313) (lf 786510) (lf 1122313) (lf 1122313)) (node (lf 516147) (lf 1130538756467507222) (lf 516147) (lf 516147)) (lf 942147) (lf 3440987)) (node (node (lf 5838659603) (lf 95665967857710) (lf 5838659603) (lf 5838659603)) (node (lf 1630279) (lf 972891874627551259) (lf 1630279) (lf 1630279)) (lf 15638241481) (lf 12080930868)) (node (node (lf 819750800901554310) (lf 116556688949312) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8707854107422429315212) (lf 7231952416195958210572) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16443662517) (lf 100064014393398)) (node (node (lf 1466419) (lf 1130512367248523272) (lf 1466419) (lf 1466419)) (node (lf 135804116066455) (lf 7969885260326791331908) (lf 135804116066455) (lf 135804116066455)) (lf 3482023) (lf 8456503363)))) (node (node (node (node (lf 1204363) (lf 112161863598126) (lf 1204363) (lf 1204363)) (node (lf 103916265447573) (lf 972854491231772684) (lf 103916265447573) (lf 103916265447573)) (lf 778323) (lf 3359023)) (node (node (lf 112711552835717) (lf 900818893063749676) (lf 112711552835717) (lf 112711552835717)) (node (lf 8389107765) (lf 1130522264866586662) (lf 8389107765) (lf 8389107765)) (lf 6778560549) (lf 3309929)) (node (node (lf 5973155849) (lf 918833285130879028) (lf 5973155849) (lf 5973155849)) (node (lf 128107668906183) (lf 1130538762373087342) (lf 128107668906183) (lf 128107668906183)) (lf 1957999) (lf 14362894422)) (node (node (lf 90671650296583557193433100) (lf 954875279510765644) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14295916691) (lf 7969930266636251168782) (lf 14295916691) (lf 14295916691)) (lf 2023669) (lf 112163609403468))) (node (node (node (lf 11074084997) (lf 13423263798) (lf 11074084997) (lf 11074084997)) (node (lf 65424633159703) (lf 1130537656418992142) (lf 65424633159703) (lf 65424633159703)) (lf 6510321741) (lf 3473729)) (node (node (lf 5436219407) (lf 918828890439909420) (lf 5436219407) (lf 5436219407)) (node (lf 11806208975238779568176) (lf 1130511270958104632) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 7986864231) (lf 3162487)) (node (node (lf 122058542596238) (lf 963869284625989684) (lf 122058542596238) (lf 122058542596238)) (node (lf 8560262142083443769480) (lf 7969669054559328321544) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 1958121) (lf 94568939520044)) (node (node (lf 1433647) (lf 116556689277012) (lf 1433647) (lf 1433647)) (node (lf 119311307415701) (lf 9076861016248450646038) (lf 119311307415701) (lf 119311307415701)) (lf 1777849) (lf 112163273277516))) (node (node (node (lf 4765048839) (lf 14228717652) (lf 4765048839) (lf 4765048839)) (node (lf 9076653869361651826838) (lf 1130493676490096662) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 12986944728738600517712) (lf 3490125)) (node (node (lf 1220629) (lf 810743598760230958) (lf 1220629) (lf 1220629)) (node (lf 11953940565911115702338) (lf 1130533261996294212) (lf 11953940565911115702338) (lf 11953940565911115702338)) (lf 1908841) (lf 3383707)) (node (node (lf 810742502000967812) (lf 13422411840) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 100344237589254090412032012) (lf 6493893502061884063756) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 16577880275) (lf 107214463942708)) (node (node (lf 8781442908838841073806) (lf 138005219033115) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 65426781003847) (lf 7231952435987167510576) (lf 65426781003847) (lf 65426781003847)) (lf 14093884496544902398014) (lf 116559172321364))) (node (node (node (lf 109960357789828) (lf 14227865684) (lf 109960357789828) (lf 109960357789828)) (node (lf 94905178124558540946620442) (lf 1130511269615927332) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 1876163) (lf 3375457)) (node (node (lf 14429642899) (lf 7822338317239982850094) (lf 14429642899) (lf 14429642899)) (node (lf 12027736550504384708614) (lf 1130534362313244752) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 9224444023324234301610) (lf 13087719478)) (node (node (lf 8486322024707295297670) (lf 8322285632) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 61028331806735) (lf 8560117989505461846028) (lf 61028331806735) (lf 61028331806735)) (lf 1103514964915290292) (lf 112155286855744)) (node (node (lf 16308936883) (lf 1130531058946473992) (lf 16308936883) (lf 16308936883)) (node (lf 9076770979996205891734) (lf 9076861041537218084932) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3457297) (lf 13087260796))))) (node (node (node (node (node (lf 548871) (lf 13423181868) (lf 548871) (lf 548871)) (node (lf 31339638464533) (lf 1130481581190922252) (lf 31339638464533) (lf 31339638464533)) (node (lf 6510288983) (lf 9076861061328427384936) (lf 6510288983) (lf 6510288983)) (lf 3178789)) (node (node (lf 13624270987) (lf 14362329174) (lf 13624270987) (lf 13624270987)) (node (lf 1564851) (lf 1130522264732368932) (lf 1564851) (lf 1564851)) (lf 8929278100447367282850) (lf 3514795)) (node (node (lf 118209782145159) (lf 95665833754670) (lf 118209782145159) (lf 118209782145159)) (node (lf 963880284776317062) (lf 1130534362850115672) (lf 963880284776317062) (lf 963880284776317062)) (lf 68726792233005) (lf 1638435)) (node (node (lf 11611234443) (lf 13422788686) (lf 11611234443) (lf 11611234443)) (node (lf 1712209) (lf 6789068429939049660430) (lf 1712209) (lf 1712209)) (lf 69826975162455) (lf 116561319460928))) (node (node (node (lf 1409359877) (lf 100067638165556) (lf 1409359877) (lf 1409359877)) (node (lf 134702322458773) (lf 1130537656284774412) (lf 134702322458773) (lf 134702322458773)) (lf 1810635) (lf 3359031)) (node (node (lf 5301723147) (lf 7527091331768779194412) (lf 5301723147) (lf 5301723147)) (node (lf 1564735) (lf 1130538757541249062) (lf 1564735) (lf 1564735)) (lf 15906676933) (lf 3309933)) (node (node (lf 1220749) (lf 963880283500363828) (lf 1220749) (lf 1220749)) (node (lf 114912455598217) (lf 7969624018563054534664) (lf 114912455598217) (lf 114912455598217)) (lf 69826438094895) (lf 1015843)) (node (node (lf 103915728511141) (lf 112158642536524) (lf 103915728511141) (lf 103915728511141)) (node (lf 46734814781461) (lf 7674584206371291693076) (lf 46734814781461) (lf 46734814781461)) (lf 2023641) (lf 117661167542358))) (node (node (node (lf 13221666949) (lf 12214845494) (lf 13221666949) (lf 13221666949)) (node (lf 93696104730989123407757334) (lf 1130504671472320532) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 14832804045) (lf 3195205)) (node (node (lf 1225005487863463944) (lf 954857685445673004) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 1597507) (lf 1130533261190987832) (lf 1597507) (lf 1597507)) (lf 6912794663) (lf 3342711)) (node (node (lf 1351843) (lf 100063880151094) (lf 1351843) (lf 1351843)) (node (lf 13758980235) (lf 7674638242969750470664) (lf 13758980235) (lf 13758980235)) (lf 1941713) (lf 94566456254508)) (node (node (lf 91276186993368266130636814) (lf 137998104748044) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 8117540287063797563540) (lf 7674737337554715590692) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 2056435) (lf 116553870327875))) (node (node (node (lf 10134610055) (lf 13690847308) (lf 10134610055) (lf 10134610055)) (node (lf 4362543157) (lf 1130512368188047382) (lf 4362543157) (lf 4362543157)) (lf 1585320401323098192) (lf 3424597)) (node (node (lf 117110136283283) (lf 819750798014988334) (lf 117110136283283) (lf 117110136283283)) (node (lf 125907840344261) (lf 972886377069330459) (lf 125907840344261) (lf 125907840344261)) (lf 24160051302) (lf 3539327)) (node (node (lf 10847144912193109418018) (lf 112156629106752) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 130306155323589) (lf 7969660049559096819724) (lf 130306155323589) (lf 130306155323589)) (lf 68727329415221) (lf 98964502765620)) (node (node (lf 35737416622125) (lf 1130493675550572552) (lf 35737416622125) (lf 35737416622125)) (node (lf 103367511432038939215151126) (lf 7969885249331675054128) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3219847) (lf 117658683949142)))) (node (node (node (node (lf 1204357) (lf 11543511084) (lf 1204357) (lf 1204357)) (node (lf 93089501971846011145191444) (lf 1130494775330652172) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 14564384969) (lf 3162407)) (node (node (lf 5167489035) (lf 6641611587432091074604) (lf 5167489035) (lf 5167489035)) (node (lf 2056371) (lf 1130537657895387172) (lf 2056371) (lf 2056371)) (lf 7047258181) (lf 3228003)) (node (node (lf 5972877333) (lf 963865986091106350) (lf 5972877333) (lf 5972877333)) (node (lf 114912455614661) (lf 1130534363923857512) (lf 114912455614661) (lf 114912455614661)) (lf 15906726093) (lf 13691543628)) (node (node (lf 15771984011) (lf 13422805116) (lf 15771984011) (lf 15771984011)) (node (lf 6510223437) (lf 7674638246268285353998) (lf 6510223437) (lf 6510223437)) (lf 13798700558169410289718) (lf 13087014976))) (node (node (node (lf 2483134469) (lf 12080234548) (lf 2483134469) (lf 2483134469)) (node (lf 9002839869819446395028) (lf 1130511268139532302) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 2056415) (lf 3391803)) (node (node (lf 11745222791) (lf 94564442964012) (lf 11745222791) (lf 11745222791)) (node (lf 4228309039) (lf 1130517867491098672) (lf 4228309039) (lf 4228309039)) (lf 15369543845) (lf 3285391)) (node (node (lf 1810573) (lf 918833288352202804) (lf 1810573) (lf 1810573)) (node (lf 119311039013001) (lf 7969633025762309292040) (lf 119311039013001) (lf 119311039013001)) (lf 16040943791) (lf 1335422)) (node (node (lf 130303739076749) (lf 116556688949326) (lf 130303739076749) (lf 130303739076749)) (node (lf 51132995510293) (lf 7969822183543728963604) (lf 51132995510293) (lf 51132995510293)) (lf 2007257) (lf 13423370366))) (node (node (node (lf 2617319431) (lf 14227767360) (lf 2617319431) (lf 2617319431)) (node (lf 135802102669479) (lf 972858889278283796) (lf 135802102669479) (lf 135802102669479)) (lf 6510338135) (lf 3162439)) (node (node (lf 1204243) (lf 94566322274348) (lf 1204243) (lf 1204243)) (node (lf 680003) (lf 891820483057057819) (lf 680003) (lf 680003)) (lf 15638257831) (lf 3391869)) (node (node (lf 1351717) (lf 918834387998048310) (lf 1351717) (lf 1351717)) (node (lf 59928551710789) (lf 7305739390291907379208) (lf 59928551710789) (lf 59928551710789)) (lf 1908913) (lf 109962840096803)) (node (node (lf 97318524477583) (lf 138000520839195) (lf 97318524477583) (lf 97318524477583)) (node (lf 9003002018649834291348) (lf 8781587017975575740452) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 14020088513050675347548) (lf 8322138179))) (node (node (node (lf 13355901063) (lf 13691224140) (lf 13355901063) (lf 13355901063)) (node (lf 499755) (lf 1130533258909286422) (lf 499755) (lf 499755)) (lf 843843) (lf 3539287)) (node (node (lf 954862087049461892) (lf 95662746632238) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 8412634141899923931268) (lf 1130534361642156102) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 15638257865) (lf 13087637548)) (node (node (lf 100617059360903) (lf 6443089984) (lf 100617059360903) (lf 100617059360903)) (node (lf 8117504253868195217548) (lf 6789194529629104635916) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 68727329169461) (lf 100066497658934)) (node (node (lf 1369129474381430828) (lf 882780298318929928) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 119311441649815) (lf 8781623053369664536624) (lf 119311441649815) (lf 119311441649815)) (lf 3350935) (lf 10939760736)))) (node (node (node (node (lf 1204359) (lf 100067235512366) (lf 1204359) (lf 1204359)) (node (lf 99517816152213) (lf 1130511268005314572) (lf 99517816152213) (lf 99517816152213)) (lf 761939) (lf 3391789)) (node (node (lf 13758472331) (lf 783720898397323308) (lf 13758472331) (lf 13758472331)) (node (lf 4362575917) (lf 1130511269750145062) (lf 4362575917) (lf 4362575917)) (lf 7315693605) (lf 3178857)) (node (node (lf 3825377289) (lf 7527091336166825705524) (lf 3825377289) (lf 3825377289)) (node (lf 119311039013063) (lf 1130537662727225452) (lf 119311039013063) (lf 119311039013063)) (lf 15906676909) (lf 14227767363)) (node (node (lf 59926672416805) (lf 112158508171340) (lf 59926672416805) (lf 59926672416805)) (node (lf 7718215763) (lf 7674674275065304383502) (lf 7718215763) (lf 7718215763)) (lf 16577781943) (lf 8456265792))) (node (node (node (lf 4630814725) (lf 12080611380) (lf 4630814725) (lf 4630814725)) (node (lf 31339772698647) (lf 1130531059349127182) (lf 31339772698647) (lf 31339772698647)) (lf 1126021967398977738) (lf 3375425)) (node (node (lf 5435940877) (lf 109962706518060) (lf 5435940877) (lf 5435940877)) (node (lf 1564855) (lf 1130534360165761072) (lf 1564855) (lf 1564855)) (lf 7986815079) (lf 3195253)) (node (node (lf 1826967) (lf 98964502855732) (lf 1826967) (lf 1826967)) (node (lf 7969930299079227113608) (lf 7969660047360073564168) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 1958125) (lf 918828892922937388)) (node (node (lf 8707709976289488486540) (lf 8322285646) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 102762974726248130400632852) (lf 9076590800270807924758) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16443449529) (lf 954875276826345507))) (node (node (node (lf 4764852231) (lf 1032256) (lf 4764852231) (lf 4764852231)) (node (lf 9076653869361651925158) (lf 1130534358286712852) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 8523604055) (lf 3375437)) (node (node (lf 12013723795) (lf 7527082325669036064814) (lf 12013723795) (lf 12013723795)) (node (lf 1728707) (lf 972885279906660420) (lf 1728707) (lf 1728707)) (lf 16577781959) (lf 3506557)) (node (node (lf 125906229502117) (lf 963870384271835190) (lf 125906229502117) (lf 125906229502117)) (node (lf 59929625468997) (lf 8707691939896383438856) (lf 59929625468997) (lf 59929625468997)) (lf 7986913395) (lf 107214463828020)) (node (node (lf 131403384938639) (lf 138003205521435) (lf 131403384938639) (lf 131403384938639)) (node (lf 65426915254343) (lf 7969786164642314584102) (lf 65426915254343) (lf 65426915254343)) (lf 69826975227999) (lf 116561319559252))) (node (node (node (lf 9195012228) (lf 1015886) (lf 9195012228) (lf 9195012228)) (node (lf 516139) (lf 1130494776941264932) (lf 516139) (lf 516139)) (lf 106994141370981130044981282) (lf 3473755)) (node (node (lf 5838921751) (lf 109962840358958) (lf 5838921751) (lf 5838921751)) (node (lf 47834057990151) (lf 1130522267685158992) (lf 47834057990151) (lf 47834057990151)) (lf 1908937) (lf 12080144436)) (node (node (lf 1035927981531652258) (lf 117654187327552) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 8707854109071898083468) (lf 7305739392490930634764) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16443547861) (lf 107214598553654)) (node (node (lf 3691421747) (lf 1130517864806744072) (lf 3691421747) (lf 3691421747)) (node (lf 9076798002144061571270) (lf 7969930296323065118788) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3514795) (lf 13087260768)))) (node (node (node (node (lf 1597579) (lf 117659421818926) (lf 1597579) (lf 1597579)) (node (lf 101716973625493) (lf 1130522263121756172) (lf 101716973625493) (lf 101716973625493)) (lf 778315) (lf 3457327)) (node (node (lf 13758734477) (lf 7527082324569524437036) (lf 13758734477) (lf 13758734477)) (node (lf 8389107757) (lf 1130531060959739942) (lf 8389107757) (lf 8389107757)) (lf 15906709733) (lf 3342697)) (node (node (lf 1261038683465875464) (lf 98961281515572) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 119310502125705) (lf 5239505895649074839560) (lf 119310502125705) (lf 119310502125705)) (lf 69826438324303) (lf 786467)) (node (node (lf 90673421238059478307651596) (lf 954875279644983372) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 16309215443) (lf 9076861011850404134926) (lf 16309215443) (lf 16309215443)) (lf 16577896681) (lf 13423108174))) (node (node (node (lf 13221568645) (lf 112162400469046) (lf 13221568645) (lf 13221568645)) (node (lf 93694038668630720082395158) (lf 1130485979774369812) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 8389402717) (lf 3506497)) (node (node (lf 3288440841) (lf 963864884029276204) (lf 3288440841) (lf 3288440841)) (node (lf 1441187619047702584) (lf 1130512370469748792) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 7449927751) (lf 3211639)) (node (node (lf 303139) (lf 963869284760207412) (lf 303139) (lf 303139)) (node (lf 8560262142083443753096) (lf 6789140484234552836104) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 1958097) (lf 94564442988588)) (node (node (lf 26941189316623) (lf 117656066457686) (lf 26941189316623) (lf 26941189316623)) (node (lf 134704738771093) (lf 7674593222366639472676) (lf 134704738771093) (lf 134704738771093)) (lf 1108019664322756792) (lf 112161125810252))) (node (node (node (lf 9597689991) (lf 14362935382) (lf 9597689991) (lf 9597689991)) (node (lf 1515577) (lf 1130494776001740822) (lf 1515577) (lf 1515577)) (lf 12986944728738600517712) (lf 3359055)) (node (node (lf 5704425491) (lf 810743598894448686) (lf 5704425491) (lf 5704425491)) (node (lf 11953868503918561476612) (lf 1130534361507938372) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 197919140266084) (lf 3408255)) (node (node (lf 1026919682631049378) (lf 116561655005248) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 100344827939109294114947084) (lf 6789041407241773760524) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 16577880243) (lf 98962489376803)) (node (node (lf 8781505959783715651726) (lf 1130480481410842632) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 65427317907527) (lf 7305739412282139934768) (lf 65427317907527) (lf 65427317907527)) (lf 14093884496544365527102) (lf 116556688949315))) (node (node (node (lf 13422895238) (lf 14228095060) (lf 13422895238) (lf 13422895238)) (node (lf 1564861) (lf 1130512369127571492) (lf 1564861) (lf 1564861)) (lf 1925351) (lf 3408225)) (node (node (lf 118209782145171) (lf 918829989817319470) (lf 118209782145171) (lf 118209782145171)) (node (lf 127008023060679) (lf 1130537660848177232) (lf 127008023060679) (lf 127008023060679)) (lf 1941613) (lf 524323)) (node (node (lf 1400875) (lf 8456732736) (lf 1400875) (lf 1400875)) (node (lf 61028197523471) (lf 7969876222341210996748) (lf 61028197523471) (lf 61028197523471)) (lf 2023543) (lf 112163272884288)) (node (node (lf 12282388627) (lf 1130533257969762312) (lf 12282388627) (lf 12282388627)) (node (lf 9076798002144061472918) (lf 9076861042636729712710) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3490065) (lf 95669054717996))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 112161729380396) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 64325255864357) (lf 666609712476880908) (lf 64325255864357) (lf 64325255864357)) (node (lf 6510288981) (lf 9076870070726705397868) (lf 6510288981) (lf 6510288981)) (lf 3195173)) (node (node (lf 909820592747806859) (lf 1015904) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 1564843) (lf 1130531060825522212) (lf 1564843) (lf 1564843)) (lf 1876069) (lf 3539297)) (node (node (lf 963870385950048390) (lf 95665967972398) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1035937878814244998) (lf 1130537661385048152) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 13429788191944845590604) (lf 1638467)) (node (node (lf 15772000427) (lf 13422805070) (lf 15772000427) (lf 15772000427)) (node (lf 53331750412365) (lf 6789077437138304417806) (lf 53331750412365) (lf 53331750412365)) (lf 69826975162423) (lf 117653516083264))) (node (node (node (lf 2483101701) (lf 12080119860) (lf 2483101701) (lf 2483101701)) (node (lf 6936804533563976614036) (lf 1130493675953225742) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 2056413) (lf 3408183)) (node (node (lf 5301723143) (lf 819749696624312364) (lf 5301723143) (lf 5301723143)) (node (lf 4362592311) (lf 1130504673351368752) (lf 4362592311) (lf 4362592311)) (lf 15906676901) (lf 3162479)) (node (node (lf 1548437) (lf 109963243388980) (lf 1548437) (lf 1548437)) (node (lf 128107668906181) (lf 6493893499862860808200) (lf 128107668906181) (lf 128107668906181)) (lf 13503584176538450182222) (lf 1335420)) (node (node (lf 97318390243469) (lf 112158642765900) (lf 97318390243469) (lf 97318390243469)) (node (lf 64327403610181) (lf 6789194534027151147028) (lf 64327403610181) (lf 64327403610181)) (lf 2023609) (lf 13423370336))) (node (node (node (lf 13221798021) (lf 1638464) (lf 13221798021) (lf 13221798021)) (node (lf 101717107957927) (lf 1130511268542185492) (lf 101717107957927) (lf 101717107957927)) (lf 1810645) (lf 3227973)) (node (node (lf 1225023082331226124) (lf 954857687458938924) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 565315) (lf 1130534360702631992) (lf 565315) (lf 565315)) (lf 16040927463) (lf 3449251)) (node (node (lf 1368227) (lf 918834384776822838) (lf 1368227) (lf 1368227)) (node (lf 15772246155) (lf 7969786148149640167432) (lf 15772246155) (lf 15772246155)) (lf 1941681) (lf 810743593928343587)) (node (node (lf 91277957943850287122169870) (lf 137998641618964) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 9003002018649834406036) (lf 7969930278730879074340) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 2056427) (lf 117653516173379))) (node (node (node (lf 11208351879) (lf 116561923440716) (lf 11208351879) (lf 11208351879)) (node (lf 12416639157) (lf 1130517865746268182) (lf 12416639157) (lf 12416639157)) (lf 843877) (lf 3359063)) (node (node (lf 12147925125) (lf 819750798149206062) (lf 12147925125) (lf 12147925125)) (node (lf 117111478853765) (lf 1130522267014070342) (lf 117111478853765) (lf 117111478853765)) (lf 24160051300) (lf 13086752803)) (node (node (lf 10847144907794593103878) (lf 112158508154944) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 114912724033677) (lf 6789077436038792790028) (lf 114912724033677) (lf 114912724033677)) (lf 64329148440629) (lf 107214598045750)) (node (node (lf 3288719405) (lf 1130494775062216712) (lf 3288719405) (lf 3288719405)) (node (lf 119311441748167) (lf 7969930285327948841008) (lf 119311441748167) (lf 119311441748167)) (lf 3293443) (lf 117656200593475)))) (node (node (node (node (lf 1335429) (lf 11543740460) (lf 1335429) (lf 1335429)) (node (lf 93091568025198314593337380) (lf 1130500272888872972) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 14564368585) (lf 3211559)) (node (node (lf 5167489029) (lf 6715398563727063498796) (lf 5167489029) (lf 5167489029)) (node (lf 2056363) (lf 1130538757407031332) (lf 2056363) (lf 2056363)) (lf 7047258149) (lf 3260771)) (node (node (lf 3825393673) (lf 963865986225324078) (lf 3825393673) (lf 3825393673)) (node (lf 119310502125765) (lf 1130537662458789992) (lf 119310502125765) (lf 119310502125765)) (lf 15906726061) (lf 13691805772)) (node (node (lf 1417261) (lf 954875276826361932) (lf 1417261) (lf 1417261)) (node (lf 14027432137) (lf 7969786151448175050766) (lf 14027432137) (lf 14027432137)) (lf 16577880279) (lf 8322048064))) (node (node (node (lf 4630618117) (lf 116560312827956) (lf 4630618117) (lf 4630618117)) (node (lf 9002857884217955877012) (lf 1130512367651176462) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1728715) (lf 3473723)) (node (node (lf 95667109314694) (lf 94566456229932) (lf 95667109314694) (lf 95667109314694)) (node (lf 8523341879) (lf 1130522265537675312) (lf 8523341879) (lf 8523341879)) (lf 9003074085041038983332) (lf 3309935)) (node (node (lf 120958896734348) (lf 918833288486420532) (lf 120958896734348) (lf 120958896734348)) (node (lf 128107132035209) (lf 5534689829625983565832) (lf 128107132035209) (lf 128107132035209)) (lf 16040911023) (lf 1597566)) (node (node (lf 6936768500368374268044) (lf 117654187327566) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 64327135043605) (lf 9076861015148939018260) (lf 64327135043605) (lf 64327135043605)) (lf 2007225) (lf 112161125417036))) (node (node (node (lf 4764803079) (lf 14362001472) (lf 4764803079) (lf 4764803079)) (node (lf 135801968418967) (lf 1130522263658627092) (lf 135801968418967) (lf 135801968418967)) (lf 6510338127) (lf 3211591)) (node (node (lf 1543675923) (lf 94566456492076) (lf 1543675923) (lf 1543675923)) (node (lf 1614019) (lf 1130512371275055172) (lf 1614019) (lf 1614019)) (lf 16577847527) (lf 3416479)) (node (node (lf 10773348923200854310916) (lf 100063880265782) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 59928820162629) (lf 7674674271766769500168) (lf 59928820162629) (lf 59928820162629)) (lf 15638077617) (lf 95665833664558)) (node (node (lf 131403519221927) (lf 138001057775643) (lf 131403519221927) (lf 131403519221927)) (node (lf 1761367) (lf 9002947946860493013028) (lf 1761367) (lf 1761367)) (lf 14020088513050675216444) (lf 10939777102))) (node (node (node (lf 13356032135) (lf 13691240524) (lf 13356032135) (lf 13356032135)) (node (lf 499739) (lf 1130534358420930582) (lf 499739) (lf 499739)) (lf 942187) (lf 3359067)) (node (node (lf 1237015) (lf 954858784151830574) (lf 1237015) (lf 1237015)) (node (lf 8412670170696942895236) (lf 1130537660177088582) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1908965) (lf 11678277678)) (node (node (lf 127005875364007) (lf 8322138176) (lf 127005875364007) (lf 127005875364007)) (node (lf 8707800064226900869260) (lf 7674638245168773726220) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 13724904574675183108148) (lf 107214598307894)) (node (node (lf 11879702701) (lf 1130511267736879112) (lf 11879702701) (lf 11879702701)) (node (lf 135804250415255) (lf 9076861030542101807152) (lf 135804250415255) (lf 135804250415255)) (lf 3416479) (lf 13087244384)))) (node (node (node (node (lf 1335431) (lf 11677466670) (lf 1335431) (lf 1335431)) (node (lf 134702322573461) (lf 1130512367516958732) (lf 134702322573461) (lf 134702322573461)) (lf 761931) (lf 3457325)) (node (node (lf 11610988677) (lf 783720901484331052) (lf 11610988677) (lf 11610988677)) (node (lf 8389140541) (lf 1130512369261789222) (lf 8389140541) (lf 8389140541)) (lf 7852564549) (lf 3211625)) (node (node (lf 5972860937) (lf 819754096549871668) (lf 5972860937) (lf 5972860937)) (node (lf 128107132035271) (lf 1130538762238869612) (lf 128107132035271) (lf 128107132035271)) (lf 15906480301) (lf 14228676692)) (node (node (lf 59926672416781) (lf 112158642389068) (lf 59926672416781) (lf 59926672416781)) (node (lf 14430150867) (lf 7969822180245194080270) (lf 14430150867) (lf 14430150867)) (lf 16577650871) (lf 13087260736))) (node (node (node (lf 9463472261) (lf 12080627764) (lf 9463472261) (lf 9463472261)) (node (lf 65424767508519) (lf 1130533258372415502) (lf 65424767508519) (lf 65424767508519)) (lf 1810525) (lf 3408193)) (node (node (lf 3288457225) (lf 918828887218683948) (lf 3288457225) (lf 3288457225)) (node (lf 1564847) (lf 1130537658700693552) (lf 1564847) (lf 1564847)) (lf 7047274567) (lf 3228021)) (node (node (lf 1564815) (lf 954862085371232308) (lf 1564815) (lf 1564815)) (node (lf 8560226109437932765320) (lf 6789077433839769534472) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 16040960209) (lf 94568939372588)) (node (node (lf 8707709974640019669132) (lf 8456732750) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 117112149942421) (lf 7674674279463350894614) (lf 117112149942421) (lf 117112149942421)) (lf 1908953) (lf 112163273048140))) (node (node (node (lf 2617434119) (lf 13691846732) (lf 2617434119) (lf 2617434119)) (node (lf 9076653869361651925142) (lf 1130537656821645332) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 8523604047) (lf 3391821)) (node (node (lf 14161207443) (lf 810743595673223214) (lf 14161207443) (lf 14161207443)) (node (lf 1613893) (lf 1130522266879852612) (lf 1613893) (lf 1613893)) (lf 16577781927) (lf 3539325)) (node (node (lf 125905692565637) (lf 100063880413238) (lf 125905692565637) (lf 125905692565637)) (node (lf 59928551661581) (lf 7969930263337716285448) (lf 59928551661581) (lf 59928551661581)) (lf 16577896691) (lf 109963242922036)) (node (node (lf 7010555477762724118670) (lf 138004682096667) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 48934106488855) (lf 8781623047872106397734) (lf 48934106488855) (lf 48934106488855)) (lf 69826975227967) (lf 116556554731587))) (node (node (node (lf 109960357789828) (lf 1032270) (lf 109960357789828) (lf 109960357789828)) (node (lf 516123) (lf 1130500274499485732) (lf 516123) (lf 516123)) (lf 1892581) (lf 3490139)) (node (node (lf 10256777044238822162438) (lf 109962840735790) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 12027736550504854511682) (lf 1130531063778312272) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 7449976939) (lf 13087703092)) (node (node (lf 1035923583015338118) (lf 117656066375744) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 61028331806791) (lf 7674674273965792755724) (lf 61028331806791) (lf 61028331806791)) (lf 16443547829) (lf 13422321728)) (node (node (lf 12282405043) (lf 972852292208517128) (lf 12282405043) (lf 12282405043)) (node (lf 8191327264458147414166) (lf 8560262135479863541828) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3547567) (lf 10939777148)))) (node (node (node (node (lf 7158066364012550996100) (lf 11677728814) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 134702591025317) (lf 1130531059214909452) (lf 134702591025317) (lf 134702591025317)) (lf 104576584825608356753915930) (lf 3244337)) (node (node (lf 918828891447050372) (lf 7822230229749414133804) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12685058221) (lf 1130533259983028262) (lf 12685058221) (lf 12685058221)) (lf 15638241477) (lf 3178861)) (node (node (lf 1261056277933637652) (lf 98964502741044) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 128106595147913) (lf 6493884492663606050824) (lf 128106595147913) (lf 128106595147913)) (lf 69826438324271) (lf 1335392)) (node (node (lf 97318390292645) (lf 963882478765523020) (lf 97318390292645) (lf 97318390292645)) (node (lf 14430134419) (lf 6789077440436839301140) (lf 14430134419) (lf 14430134419)) (lf 16577896665) (lf 13422411843))) (node (node (node (lf 11074117765) (lf 117659958689846) (lf 11074117765) (lf 11074117765)) (node (lf 93696104730989123407855654) (lf 1130493676355878932) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 6241820749) (lf 3522881)) (node (node (lf 5435924489) (lf 94564443078700) (lf 5435924489) (lf 5435924489)) (node (lf 1441187619047702576) (lf 1130517868027969592) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 7449927719) (lf 3228023)) (node (node (lf 319523) (lf 100060793143350) (lf 319523) (lf 319523)) (node (lf 1663051) (lf 7674584199774221926408) (lf 1663051) (lf 1663051)) (lf 1958065) (lf 107213927219244)) (node (node (lf 61026184060967) (lf 117656200904790) (lf 61026184060967) (lf 61026184060967)) (node (lf 121510330671253) (lf 7674638258362913259556) (lf 121510330671253) (lf 121510330671253)) (lf 2056315) (lf 112158642372675))) (node (node (node (lf 10134560903) (lf 1638496) (lf 10134560903) (lf 10134560903)) (node (lf 35737953558581) (lf 1130500273559961622) (lf 35737953558581) (lf 35737953558581)) (lf 1585320401457348696) (lf 3408207)) (node (node (lf 5704687637) (lf 819750793988456494) (lf 5704687637) (lf 5704687637)) (node (lf 11953940561512599404548) (lf 1130537660042870852) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 197919140266084) (lf 3441023)) (node (node (lf 1026915284114751620) (lf 13422805056) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 114912724082885) (lf 7674485122781442850828) (lf 114912724082885) (lf 114912724082885)) (lf 9224480056519836713138) (lf 98964368547892)) (node (node (lf 8781505959783715618958) (lf 1130481580922486792) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 65426780905495) (lf 7674674293757002055728) (lf 65426780905495) (lf 65426780905495)) (lf 3162371) (lf 116561319805012))) (node (node (node (lf 13422895236) (lf 14228111444) (lf 13422895236) (lf 13422895236)) (node (lf 1548467) (lf 936838887815544859) (lf 1548467) (lf 1548467)) (lf 1990887) (lf 3440993)) (node (node (lf 12282159239) (lf 918829989951537198) (lf 12282159239) (lf 12282159239)) (node (lf 118210990497927) (lf 1130538760359821392) (lf 118210990497927) (lf 118210990497927)) (lf 68726792478797) (lf 1335360)) (node (node (lf 3154485291) (lf 112163608445004) (lf 3154485291) (lf 3154485291)) (node (lf 100949364644900102929465414) (lf 7969930265536739541004) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 69826975260759) (lf 5235040320)) (node (node (lf 16308953267) (lf 1130534357481406472) (lf 16308953267) (lf 16308953267)) (node (lf 9076798001593970114710) (lf 8707836094666878156880) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3522833) (lf 98967589650476))))))
set_option maxRecDepth 524288 in
private def p21885 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4fc0b486130c661a7436284689a43045c6904d2d828e34b2698c3d705f534965e385bb1a49331e09f8cc69a5f0134697814717791b1e20f86698cd21b1c3394d2f809a012c5de8bb11a5b092c61b4d2b89723372694c48d1a4f12cc2704d25967e2f0408a8b3f1a4334845d24ce399c6198a691c48b196533ce26b8cf29a4302f40928b6a9a3f30ac65943f385a201b41f983089a3b11141e34c6988a231a2350c6cb0d411b0624b83af0add1aae36086aa9a2f065c24983571a01334e24f8cd299f7016c67d4ce1807a01da669c3bb19c118ae36d862b04f52f265e0810f167d086e10d8c8717850f365e483cd0b72334a67cc29f045d337609f8cdc99a72f04669805f17620c1c68b4cd3967e2f046698065171202c467c8b6a9a3712f41be8c969a3308d46724d11807201da345c147186d09662cb8258879b1a2c59f8bc90b722f046888d1887930f2421183cc9a332f042db8d189a07016c6814d19978e01ec01c81191749345e0898bc69a2b165c1fd4d13821a3432177c2cf05dd34461988d0f978e0464686cba51a1700e403a4cfb99ca130c1198cfb17a13426217842b07e9341e01b80749a0b00dc03b46018c861b243004cfd846a05a2675c36905e10ef6167804119f9086e1dd83bd19d62f0a109c21b04260a42681ccd9199e130e09f84c29a0313dc2854c49839a312267fc2c90476096c6728ccf999e194267ec36905d933ee1f7810699f304540928ba499ef06ec0574cd399a62f02675c497179d1a2e6758bc88c931b2c345847482f3051c0bc45e98bd2192235dc6c90d7533ae2db8bc7023633aa357c6510a5619e43574cf5810602ba64ec13f009a130e2618c9c99e709340bc4cf1858e00a41704cef879e33b6119810699c30b3c6704ceb8b722f02674c18b0521339e01486cc99c301146704ce5827e13140b44ce38d9e19f422e4ce1864e0bba66fc131171133760de816699b71944667816699b30b2426083d505f532c609f8cb089bf137c3094cd781ea0bea051c0a3000d335661c864e99a7043c5d84cd1844203b2667c6790c213336215836a999712242714cc989c6320c34a4cc7837e059a366c2c7092e0e9c17043fd85a20c4c36643fb87f610a41fe46e180de1b82662c39707f1155e2ab84a90909330e1d482e0998312a41dc8c868d130b3c3444cbb847632ea26fc6330d3a137a65fc30f09c612345e1425b89820f7c17d425984b20a1412d4cbd806e32aa63dc13d18f532ee09f84b900ae05a2183c33100f908c60348306845b08c413f822c986f01bc61b4cb9852e0a4c14a88a0813f00dc03a8013013d162e25a848b0aaa137434a86c90d76162a65bc145007e056a65ac5c1088602446398505033a1b4c30bc6b10c2d32ce25b84e2996318343268167015232621dbc3b7086932be1598252982b071c2e18c14829f04f40168199029d32b6075822a9957020c04f417b89ae05ea654c0af030a020c0db4ca7873e329622c83f48c531b1c3144ca38c9e328636586b4993f05240c2801e993b08dc0b44c9b802e121264cc4c5192f0b2417c4c958592016c17d4c93828e134c242461f8d82187a648c4e1191f059c646c63f0d29322e564820514ad32261d886d10ccb1b1c3324c87859e0ca4366c03d05dd156e24285c50ab610d22f7c6cd0bde19f422f45cd887a1732642c2c705bd320e364864c990304f40a74c7f80be01da63ec2c7091a0b7a63dc205091e00c40a84c79891a138a63bc34108760d6a636cc6d08bd31d622282e306d9315e1548c5698e70a7428285d098e30a5c21e844d18df1184636c2bf18d71a0c342863c80ff051401d84ab043e058203ec07f001201f22f2c0070bca178a634c4610bba319e36c867a8c071b1c3014c6589661392631c48f029d31860a38c608bdb0b442f64c61849605e2624c147099a05da234c58d08d2138a002c0050002312262fc1ff052131762bc85bc98b707dc12a4c59808a03b262bc297057d3156364869498a70344083430585a20c12628c39708690d8e1b183908d73313c27146a78d921a9a2f4c5e90d71313e3038696989b12b402382ec989719e432446078d96181a182c3ed062a0c12305c4cb188917b61f683150611072e2f6860a8393072c0e48290989312342718c2b05c1311e1688304988b0b4418346e185a231122e6c5c10b9919863708660988b13641834c4389ae05e2620c0e901c6007a61fc18303b930f622283c486170b441854c3b828e13640bd465d8db61972351c6c10d4530e63658644986f13640bc4c358cf6199e36d86668be717cc33046158d9e1852619cc110cf919ae342866a8be317c43344c318c9219e43044c2f800a000424682df185b138c615c6450d961a5a311c6230d8e1b42614c18303b1309e0a4814b052130960c181b4982f0a9c60b4c2398320af22fecc19057517d631e80c70bea17f245ac297052a22d2310c6cf0c41308616982d50869307e1c983e4983b07dc60dc183053e0a4260ccc110c6d305e0fa82408d1312a4177463f8d9218322fbc5f70c7d17862f0868908e9305660a85dc8dc31ac43704c158dc21876358861c8c371b6c30d4c13872e0f1a608c6cf0d991b6636d86d8981f11d434a86c90d11303615f82c38db21b6c31a42c1889e1182135c2c304d60b02232c34306d5118e232841308c5302e13182a70581) (q (ReplayFast.packedGroup 6 0x30de2468c1d985a31f260bc2330b312f3e329861302cd073e0e78b8989a605da36dc4d906111b1625c86c48d9f12e45c444c38972130a364c4bd19b51b0e14e8cb48d63171c21a42f7859e0bda356c06700f11a4e02e80748aaf0b3c2ab469180b633fa12dc2c904b51a3e02d8d188d0b04f463146838b8231ca33cc38718ed174e2e085d282a304f40a842db858e0b6a16ec2c705b9190612f8c1682d704fc0b542fb85920bea0b3c13f02cd059609f81648bb7170c2ed45d98b8617622e7c5c10b9d17462e085d08bbb170c2ee45ff8c8217fa32dc6850d0518ce342865a8bd718cc2f545e78cf2179a328c6790ca1196635886588bf71ac42fd462d8d9e18b22efc6cf0bbd195e36786568c5f1b6c31746258db61892346c6ad0d85001e364800688eb1a4c23a46758d2211d2339c68f08e919c63468474883f19cc20f466f8cea107a317c66f083d18b6338841e84f718bc13d45df8c5a09ea003c5df000d179e2f380068bd717ac0034bc7898a016c1bc8c96978b015468d4bc380b63392118c2d10461053e24a814e9783016c64c430580da0c125dec06b18c117b603685ec8abf17142af4177828e05da0bac14702e90d26169834882c305140b0415d828a05720afc14502bd05ce0a3817285e30b3c17844fb8b8e13ea184c2d1061108060a5820082b705140ad42ed859e0bb2331c06b0cc50fce26a83f29763019c624467780de30ea1e6c2cf18990bde1b382ec84370a2c1438254804b00945e2821b0cee015466f42df896e0b2466482f6804b009433b805f05be34b45e08bcf063a343a16fc677177a009416f831317860c745e3805f1a1a0f3424684b9185a2f2a0b4c4b9027e137c0b441b980c2051c0e68176836706cc14081b8974b165c2de4677804a19dc0308ba5178e2ec460e821a976300945d28bc70cee01845d88059178a307626c831d18892e96012867700c2344c5d84b6b8626311233bcbb1177a2dac5e3810d174a015c10d80250072018c03a4631883e09ec318867696d7009402b8b6a979f1364012806318892f2e01983b696d7086c18e807c8c9b1344622421b804a0f3426d821b0c9a2ec402f807d00ea00f41994a81896e2f2c62a8cb28c9b0f345e2821b178e12dc164802509b60f5c086811305f62e945e08651007219e403e80750d360ccc00a84dd09162f3c1e08cd0843716ec10d43bd894a0ef2306c13f096e0b2465986950d9218343268cd702d129fe02f8074875b0acc60e42df80fa009210dc3cd075a2f0461b8401178a12dc0128a8114fe086c2618cb3174a1a5408586c917620b7c306805f19f62f0c00686cb865201da318c6850c610eb65de83ad004a2f245d246b580c201d2322c20301d90eb60128bbd00c20f3435a83ad0c9e1b2c32285bb178e341c5b5802b076e2f0c5e8c03d00e90eb60128bcd17a201841e68bc5096e0b2417d825b079e2ec412583ac8d6b00940308bc102162ec433186b4986f00941e6848b091a2f3c6608bc28d6b2f445e08119178e0f345e284b7059200942d68bcf0916082469185550d2e1a5436586c90d6a1934360856f05f62f0c1d083cf065210425e6c06108d1184e3198612979704fc164860d0c9a05a467782fa979301846854bbf807231fa10dc21b004a0f3425b84e30d2a1b243068ceb1762017c0688cfa843700941e68487091a086a5c4c13f18ca06fc6474b3f80ba01da541c00b015d1b1609f81bf19210eb601282f9820e003403a42e1806631e461583b685bf00cc16486970d2a1b2c36486450c9a0b7c17082fb05f20eb41d28453068219a620f866907c9130e26f84c28cc7051c1288c428bc70cf46224469828e33ca1dfc67d03931b3c3314025967e00945d281c91a4a2ec21dbc2c7091a330a124c3d510b900960128bc7022e2cfa0e4c025178e044459f4127859234c2051c3bf076d00963628bbf167e0f345e58025079e0fa41f583ed17a22ec4025810f1782028c2348bbd028e01bc26c8c3702ee09240e6813a814708cc11d868b177900965e58b3f179234bc5e48bcb167e0f340938bb11a662f4425a81c9174a00940988b890b6a2f3c24584e30d2a1b2430680a309b213445de8bcd027e070c0b340a383922e9403682d1061231845de813f079a0c3c65f8bc30d2e1a54163848d0d961b2432285e30c1a0b840b380dd0145072603683cd18a608cc1258bbd027e07240b4469d858e0b82093cbc9079a049c5de84b91a662f4465d81c98c2618cc34e8cb109c5049e59f8bc917961b145df8a83028e01bc26c8c3702ee042412381c9024e2e9267ec13f02d133ae09f84b919f92f2e59f83cd178a0b2425b804f17922f2c1e78d3705f532c62458d3497972f1469c8bb119d62ef459f804f079a12dc0988b891a422f2c34a86c919612f2e1e68d2319662f3c2468bc3077201045e54ceb978a2f2469c8bb1167e013c3628bbf079a136c0a3824b00d631840b9810709a60734675800d179a2e24328837d1a4219e442c869b081e2f2c19b4d399a662f445e28bc9167e013c16483cd04b634de32886790d36348c69ac5b5179d34ce2d48bc899b704fc68d81c319b52f265e08b3f17922ec408a8ba51a4b04c45c481251a4302c45b5417b80d6051c128817a99d707340e78b891a362f325e5c2cf079a12dc6598ccb090e33ac5e546c5967e348469244698972) (ReplayFast.packedGroup 6 0x123c0158b591ab62e0c0118c0709660c541af8bfb07220d2c60e435f80562d6458b80b1173a01a4623836307220fa41f3835f086935860e68cf49abf04c45ce4d5d8222300a6adc02b16b204945d78117022a300c2dd8bf09ab32ebc6a1c02b16b204246a14d57838631ca6aac11b17e1354e18682f6999312cc1bb8cc89aa330e434b8c78878301141e042f780820bda040c49f0101331e25f8cc69a9f12846a6c21d02c135261038d489a97126c642431789960c5a6a4c49902a1351e1a184fa9a8b07dc12b431f80562d642dc8bf10b6e0c7a6a1c13117750c5e18b823099832fc418fc11b18050c460848bba843300ac5ac810f02122fc410e8bae834b069410c815a81030c44176405189b205da015c051010200ac5fe8063063a3412015c081006e014401584b7098a30145ec8331198500ae028802b060e3012015c02b17de330418f806100ba2f645ce84df18ed0c7e040803700ee3304040805100562fbc196832918022fec270831f0d2a2f6431f805b1886059c5ce81bb19e902060288d43010230026a1cb83005603045f74d4180ba020c67b431f98760c7c5c1402d805a064c6404d3f866200ec63f4cc180a212342458bfb1982302269ec0611a2134d625581609a6300d40a88c4f196533760308374997f07dc1598256996311dc6224bd1807601ea329c47702bd193e14f8c248a9f12840af43b7806a126c1db82050c96072c0a843b787521a72067c03b14fd0146601802b17de0144010803d007600e401b8bfb17a62ebc5c183a90326153a028ca7f00a22ff403180cf1a6101461db8c0300fa2eec1eb8b9d00a200ac5f78bd1180a12dc17d86530c26193c66e8bd88c9f2eec1eb8b9d00a22f4460284b705f6193c61c8061196230041928bfb1796342c5d74cb1973a00ac05d8bee97a32e740158bef065e02ec60043b7819e2e0c110c0370d25033e5dd8c0304422e741db805d019d153e24d8c8118621a721dbc221173a01745dd8c0300562fbc0608c01063232c41978d0b17fa2fec6028baf00b20f5c01784b7197e0eda273c6b90d09088601580b317dd06e62568160819f01dc01c810d175d00ae0dc8b9d17a22e0c69a802b18060206196807c805702045ec806119622fec1108baf17a22e0c01581b9173a139c60380cf17fa2f143278c39076e153c6024cb1807a0c9403c4bd181022f6418fc0611a0d0b76256815e819f02045ec84e7180e01841108baf019e2e0c01b807906260c7418f8bfb1806301425982e0819f033c18c807c819f06e469a8b9c810334f46018221175e06e45ce8081180a033c02f8bd117f600cc1d4807d065e0c7c6008bfd178e193c61c869d05ba121c24d835117a62e0c01d8bb1834e057a067cbbb04422ebc69e810d1805020625c8d3d180606e45ce805304422ebc69f8bd300762ec45f882e117f612b40af81a7170602040158a7f1776033c6584bb183722e741108baf1a7e2f4c25c805300fe302424584e30d2a18fc0b381c3176134fe25c80530062123c69f8685031e138434a863f02ce06ec0f84d3f89721ae269ec1b9173a08845d7807d06520c74196833117f62ff46008c0500662f1c3278c390c0e31f462a834b1706027c699c18f034e1a145e942219a662ff4031822118060c746884d3380721ad46998bd89a7708d40b44d3383722e7402a86c9176314fc60342218072088453f8bba844300e435a8bd904422ff4031807706260c7c18c8d331809088601c86b517b213145d8807d024e194434d86530c2606e45ce8125170634ec119826909ea08846028ce5181134ee028816b0386301c2a08d35816a30025d8c11317e11b2e02e8374837301740dc8bb117f600f43654bb183721a4c03e831d06620cb45fe8c05180212dc69a41b980ba300c69e8baf037230145d88bd917a22fec01983a90d26002c01d8bd3093601f402e831f0d3a34ec5fe4bd1807a0cac03c41b98372300c69e8baf05c22fec02e8bd09a7b017468541b9896212e40dc8bd89a7733dc3214cbd806a123c27086971872181c6428c810696063c65e4d39891e138a69bcbef03a233d269ac03718762e0a699cc0117f6123425c84e30d2e30e462a8d319a0e2e0a322c0350d3a05441d08644991b12e46464375807601d21b7c36f084a0dd2676c63f19ee2f0c00d8cec979f131402d81bf06ee2f3a67bc4c500b618fc67b81669a5f145c2a94d1f891a347c62a4b8983aa2e22695c0f9003d349615a82569a4312dc34b86951872320c63e8389192d049e02c81269a371a5c2334d1988be18b433e418b83161212689cc2b08cd343e1e180ec9a1b0d3c63e4cc99992325a675c2c30bb9015e02b8cea99ff1a5c26e4c4380a6310a646cc8d18ed33ee2468cb299e712dc64b8c830d2a31e2677c0e501b1339624584e298ab00bc62a4cdf892e1a7266dcc2b05b5335e1dd82ee99ab12343624cd180c601da667c1f901b1330e0308078997f335417d4cb5878a10bc1b644e780c2073a272c37907ae260a233c4e708ce1392658c13f046a33ac0b4860f08d6179264cc69509b90f061e0868899230d140434a7d94fa10d2646cc8d18f1323e63c848d00661a5c61c869c98ef014c6954c738972059a631c4d1061131865e08ccf178531561a88c7c979f2f3c5e04c4d8916139a624c4a505d9310e5e384c5037a2f3a61dc351005e))) (q (ReplayFast.packedGroup 6 0x3022319c5050c6536fe04880c69b7b061c6a34c23854e308a6ddc5f7057936e6151809d03691b0e14b8c310d861b5c13a85f7057d36de15a8290976300fc5d84db5885e0daa6d9c29f01d602740974db1881e03ac6d840c5814202ac05680c5003e0224073812e9b630b8c1e44daf890a16440b782548b2b158c32445918b22165424246338122067230cc6330c3134960fb8d249b5b0a7c0f78155030606c26d5c52d0a5e1212699c4491a6531a62e18c689b5312e46654d63852e358a698c49b1a6118262bc86089b3f111c6cf4da78966332a6c7c48b1ae5126624c8d8e9b23013c64b4d37870e34da60ac4571829355e0268d568c3b0abc30e4d6180ce35826a5c0631b21183601a8d4a83a3016c0e845d38882183218fc033063d0f9e14e85d284b701141f342178942058202cc05904b5034e10b80d285bb011c16e46db80de1b6a6d2c0e9025d18260fb80eb0c11187622a861c9b470a540f582b89b43114422f4d9f81d615e41e34d9d943a10d26cdc40508c5366622f8bd998ce176a5c1c1d903ba020c5c140a3808a028c5ec4d9787b618b26cac4b7091a32cc01486970d2a30e4641869d048b100c6bb4243848a09cc121452989ee14a2069c0d30ab131ce0268c729b2712346168ce69b230c6468246459872181c3224c5380be314a6c7c20b02a1332602d8cc89b1b15fc3244d8b85c60cf20b3c4df02cd072e24d81ca8d93016c36446b98d72362601a849b1901326e00c8c9a9b0f01343624d859a52313c3424d83869631f26c0c365079906b601f81ac9aff010c32546c1808e192a2f4c5e90d8106b625381ad02bd192e0d48c48839700d46a5864b039632021afc35f02c208741e3405180de01426bec46907f108d61298235102918ae315867a9af712cc61d4c4b8b6e0cd2304c267045500b624d802d093600bc62586089af30d4442b4d77809e0bea6bac2cf05a20ce26b9c4b509c535c60e188f89adf0d5c64246a58d4a312e6258c849adb01346634d6b87d6095a6b4c05b0d89143628685130909359e16a82d107ed359625284a30785358e21e8c230ba1357e22c859702060fe2314c6290c7113e62e384f9086935660a4814703ad355607d8101003d353e1cb8409078935260c481dc9a870b3c169836a9a6f10ec6044c1582fe02a460a4979889a11444bc4c1583ce0ac42928c148bff118c06385ff0d0d34ce09783c106dd337e27582fd06652d6604c812e876b10bc21583f883bf0e4c20183b483b7077c14381da8d0710ec5ac868285870b0c2ed4cd78c3607120bac4d702e933060bf81e70d8532be1cf80d8980b30143684c49894e057a2e9c5050886174a618c4430d0530261a0835c980b19941da4c0382da32ba287c5150a1e1212600c2ab0bb5183614d856d0b9d0f9630683e497fb07dc1154bfb88560dc25f7cc190b9d2f6625282ee8bfb17f42e74bd398321742311c29b0c46173a5ddc6d90bb92ed62538160975f0e5c1fb4b8380ce007a5acc6d50cb6116a335c5891769193629285dc8c47188c10846318bba19841c1461d8b12176a306c66b0dc50d2631986d486370d2421a43178da619641ae4311808a31220aec4a102b909ee01d815e848f00d46a48c310d9907462628166838f0e4c318419f81a60802045c4b9009a31cc67e81f5055a071c30e827a8057022c1238b8917b207440158c01062e301425c819e8057091c034808b00562d6405f80c31a6e2e0a0e8cbfd0116074429d8c0483a3022c1238b8917b213140e88c01033f067c5e9848f00562d64013808b048e2e245ec804d0a8213845f786970d2a181c31f8c8103ce31ca0e8c247033e2f4c247808b17122f64262802b16b2009c27080bf01861a5c5c18bef0c0e34cc0e881f0843301a4326419f8432022c0cf8bfd09a21934185840d06222ebc1f48c0900562d64045824717122f640cf8bfd0432193418d8c05091612e40218c0309c61a5c61c8ce717f612b40b0821d1aa90c6e021802b16b20c6c6a78cc0862308640cf8bfd01161344185802b16b2045c60183ed0621067e0cf8baf1a86091a18fc3af19bd067e3068c050086353c0cf831e8c1b091c3068131063d1836123860d043a3562306c2470c1a2eec66b8d589abb0ebc6474cd7843200ac5ac808b048e2e245ec804d008603440b08487150118360158b590116091c5c48bd9009a04245d780430c1908660158b590116091c5c48bd9009a0024034806517fa2eec66b8c05043218360b084870c1919be2f9866e9ab712b419082f699af091c0328bbb0012128410c81609713019c5c44bf1897231e218fc31f17e1311e25c84e2980f00fc0af40f3895a03ca5cec3ed06152c5e0218d4e8c8b126c32245598ab20802123c02b16b2091c5f780b717390fa602184ab044a05821f3c30f19ad0d8e256804705e10c7e5dd802b021e2d62123cb9d011600ac5ac80b90a8230020d2c0d1043a03b2045c08b1776067e0158b591ab62e0c0588d5e811700ac5ac8d5b17060c7c6028b170096022c5e98109021e086405880bd175e2fc45ce8bef008605840ad81a504d204dc243819f04660a440b4824717b10d7e10f816081e7011c177408b863e3014603848f096600ac5ac8d5b170602fc600835f17fa138c164813d0096008c34b86950c0e320c34282fb01e6022c2f2435f80562d646ae831f180a) (q (ReplayFast.packedGroup 6 0x12041a4c34903ee090c15982a108f708ac07380e1024a1db423d873e8edb007c6f381891c4912060fb8349052e158424087f51c6218dc60885cf0882392c3ea448183ee0a841598ce91c890d2615981471ab204c4653424381fe300a11ecb5b03e7376c428418b9ca2301c5ad818b03e60a2c1a488cd12ae25ec15381eb04c626d46d186350c7618942fd848103ae058c4e08243047a26f40778e2e89032d6c4668c07014204e471b83e783f20a340a5834b16b21edc6f34349831639441a483e716b6146c39d885103d612043fa876f0f96302c155845719d512060f58c070a5e07e40fd828b029636ac27781591bce075c29a853d090204947234481845a12b470981790d162e9c5ed8bdd17c22f7c5f18049006612dc6908cca82b3039c0ac822c87cf0d240c581f9051a0a2c0a58e51180e2d6c0ee81390262203460381dd16b60f9c0f584811bce1b0c3db448181ce08b401d8e1316862ecc0848ba687cf0774456878d12da379c5ac8dfd12c90d26603818b03f6052c5ad85770692146c6d5873b0f1a1fd43e5829d03d60aac22b8ceb1c610d262bc818b0ac2301c14581f9051a052c7288b5b03ba04e41a48bef07ce1f2c6fe87b687cf07ac14b8c0703ba15e42b08de716b21b0c4d28e3913310d260fc814b115a1e344b68de716b225941a483e6831739441508c0716b6062c3f687ef119a255c4bd82a7052a07ac1318aa71b460a4431b817d0c2a37ec5b68e0d0122039c07089a31bce2e2c05a8bdf071e262a0c5cb5b1ca2062c150822b02520494240851b0e7608a429a853d0eda12b41b78e4c8edb2d6c39f473b915a378c45388cf117e0a9c14b84570dcb1b942ee4481980e2d6c39d847b0902379239dc2a10452051411580e101ce301c5ad8de71a92076c00f806b1c660b7409d842b06e63934406418b980e0a847288ce916b615dc2b98e530a5e1cec2d685ab0a7a062c6e787a6831733a4242818b0f161db40f58263154d394e2b985770ac238d45ad8bef053a394c3c687f50faa07ac71c4e53980e394472782a119d2121472a8e4f01ce394a72ac2a116b639245ac8e4c97df22b46f188a7118a0a9c14b844117de0af2729c0e11bce35240ed8171003d394615b8c069c9f05240a381d89c9b21cc6fe886a9c970a846e180eb0bcd39261138e3d02bd391e0eb8b6f00c22c7a722c1f70aee15cc6d74ce98b8e33a2721c3970812111417183c29a5703fc6954e4196de01ac0eb4dd18b8a37425b7cb6f03b931460c48d4916df075c2698178964f11146284b1f963e2c9c05880b916dd38de71b89a296b311241508b58980f207c5ad880d180e22226f1cde3115938fe14a82be9c370ad470d47b7984211243db4e358af232b260ac579088e38d2603cc1510e5179e71e8c07044d03c605380b10bce03c408e4e3d844e12ac1154e3b80da041a6fdc2a1011204946fd4db783ee36da71cce3108822fba063c091018e0e244394e37871236fa71ac0eb182538ce11484a70e7d38c615582be9827102c6094e2f88b204ea60ccc19057d38b622c8103027538ae2188427078918c622b86309c5305c40f04dc79b8e214270fc29f02a6387a713c39d0b1e15cc2af4ca783ee094a5c6c423025d2d6e6538850964f2c9c5ad80bf17192c7e5938b1f016a2d12712c2910866021a711c215052138862c489749c3b0a7c0a980e7044d0be602f82f89c2f05bc0ec4ddf83ba075c269806102f12dc65b88b4701622e3a60dc2b7183536b628a8dac994f221c70b87230e3e2224653825d16ca384a653c2ab0e3e1c8c14b82bd0c6a18dc36c8c111c3a329c1338b64994f1c7c39181ef0306210430e8881056e07740ec8dd90d16164c653840d10bd329e0c1829f1c32329c6ef81531bcd377e0d781b1013a13f46ef85d09c3f025c0d74e1d8a36177422b8872983f100c60f4e179c2e221a70dc5970206095a6e1c4471b85385e6e38297103e0aa444482bf0c6a1b6470b45878b02161c64cc5e1193138661cb8d9e9c2f1934439417382ea19dc0b9806b07f52d960fb8e03075a17145b24e15854e098c15e424381ea16241214e1384c62102708c2970b9d2d960fb83ad0566171c6d743a5874a2d926fdcdfb0335383e26785989c1b0224048812f0892268a6ddc5170365193622b864c8dcb36ec3724e0b81e63826211842f06e5381e2a685bc9c0b052c6f04bfb88422fea0c3c5c7030e0a42701c29f02aa15dc1144e018a36154a6eec09d1bb937fe0fc8c1a9bcf02b46f34dfd98620d261a48c0896b3039c5ac4dfb829a089a6fcc38f1a5d37de1718d4e9beb06dc2a381ae99af0a7c28a8155036d315e1548c5702fe335c31a4df381c2039c00f4df185c60dba6f7c2dd079132b61508cac9813110c2828c089bdb0b946e24deb85160a040c54de985160a041144de78156007a6f2cdd905160a0439f455f83f6157a2f4c5e9063d1cfe114822b0086057a39dc73b0e7e12126f1c263114d37860fc801e9bbf110c22089989b6b11141718db5078517e632b85f89bbb11240974ddb83d620326ecc1d91bae07720c5cc2703160a426ebc06702f13756406886b1ba707ac3614dd183f60a426e7c2cf05a20cca6e6c291184e061c2424dcb80820bc26e4c01b020d371e0f4881e9b8b0cf41998063061536ce2228db29b8703ac0974dc183d2315a604c0910712) (ReplayFast.packedGroup 6 0x46c08a8a4e9baf01945404dd58232278262bc11b1535137e26f8c9c9457013434a8c8305f60f3c2a08ac70d92315c5154dcd897233926e5c3b901e5008e01184891add372629f8aa09b63043c5364d3b809a130a539c04d05a2171c2e281451ace121424384ab1b9229cc2cc83eb1b6129ce69d8a729b6312e40268d3b09c6298c5388a691b621a5a6e4c10f14d5370e5808db19872339a6d2c3eb0b31096e256825a9aeb171c6ba4da3881a0fd26ccca9900b62b8a6bac4d10a61359e2e385c5028a0b3c256848498cb12441d3834f05b5313616885c70b8a051462684850962134463c8c6515b935665898d2915b5313625384ab1a9212e46268aa29a93332c6728b149a8716b45734c77990618fc63b8aa1178a2a5a68bc48d09162b7a677c195190106f602981bd02cd067e10a819e82cf12e40b346f98052124c34e41f3843e07ca379c6f90dfe097c3794ced834e0b7264ac4c519291a961ab802f0d4a345a161c2ab08aa0b0c5ad48c988a223246004c1988a23062671c4450785077e21c844d19c6077a675c451052e0aac230867b0cfa1a1c36c8c110bee30042e782bd0afa158412e85bc995f13b41994c058ba615b46024ca78af236c2326c2b10c9918261508608893300c424c4a8180b62a0262bc06519d92e0e7278b8298a30a846f98e05045d309e203895c97770abc46f4b9b8b2e0fd25b8c4511776117a5b0c2ab05520a9c47348ad8782089a0e0c1c1115a2f521dcc3b904552c8e58f80b7016602ec5914b1d8186030458e4b2d89b21212592cb9b17cd25d65b88b25165a02f45b0436986d225d20c6c18d09f523164628b9b01862cb25cdc8c517350c2623b8308964b02cc05b8b24919323243714c1997b211825ddcbbb0cf5301e0f388ae980711446004bef83d207ac44c427d850a09f41144bed88a20aac6374be398d609aa5d4c14517512f8619b82cf05ca12125eec2ab18d12f6e21e843b10d92f5e14581f71bb12f4600681f901ca39225d9c2a11b8526961cd89a48e0716b411546f18e0607a43784ba9829206c24b1c43b0872258a5d3c43d08721f625adc2971c612d5e25385188fdb0a846f98e050fd92d260948c211be52d1615588a696432c845a180c1169d1bae37581eb0dfd27062288d98937b16bc11749b5854238141158229028a37ca4d7c44906d526960fc8cee84f7129c13d49a385ba0f2a4ccc81903d2211a4c9c29f1b99262e37781e50dd525ee0f28c5692eb12946e5496d80c62f424b2c03b167d255e09880d8917f0a2c140822e8f971f2c45f4943887a10ec4b348cf854223366138de10521232632d8460918b02dc05d8b56917f205c0f38802838307040de8bd6915b070c5f648a7852e306470847f5982230c23f7c43d087610e44cd47ed825e007c21180d88fab196c23147cb83d607a43fe43e1889a0f82009c0131b910d262b88348849f093c09d47b7824a0f2a3c5c4ab0af5093e148824f0f151e9e0b0801508f208023c5c0d50abb1574100462988ae02a4314476f854637723b6c4470546025c6d2473d88b23312108c2930421083602181ae829b036c0a6820c8e770a5c2e847398b1e164c287455b89aa156a372c17f0532177a361c5171b7118a62928382847f07d4153847b0c5208fa34fc01b002a02ba33ac2ab0dc919ae2b6844101be188a319c5650c910e0e1a08389070517d62fa826a8997132c2424619856a38b22fcc39b073208022f5c03f042d179e1c78df08a4308f42178c74890313346eb447b854e0af21f3c51b1bb106e602381b8869315d424241f3807e34d20cec2d5059e0f0a0c5cba9022e2d120bec17119350476247815081e30a540ce40dd8456010c11440c9824a179a063c037198503167098850814f10a409d408f8542023c60381f704ce090c1598b5b0e3e11ec15982670e3e07dc67487231c89023e443808f03c6301c5ad85510a8e210442888891c2609ac6ea863508922d6436c8d430c3a1c7c440834902623554052c189012a3242047c18b04ce221c0c585b90b762d6c0f98c07011e01cc406888910a20a7471886c30c6a217c36c8d750e3e2104435861d071e220419e833b1c4e0d24172868b026236ac0ed408f831616e42d385bb0b5e2d6c0f9825d011e22245ad81f304ba02941558da30d8618d431d86390db217ec3018841180e0adc150825d16b6187405384570bba146c06280ef026204740ed81dd01b62ef4145822f08ee057c5ac886a818b301c15b8e4f11020adc15084591ace0fe409d8423073e0312053c2b70f921f2c1f38993135e04c45ac8d5502023142052cb5b03e6301c3c5894312da37f44b28b59014a04c453f817d1c422d22052c78b16b607cc06380f50cd5023e5ad873d0e7222b445388cf0e7622fc14b82ab057a146c290851d08ae18d431b863b0c721b6460885fb0c0618742ed88c90b0238644628bef088215a42e884750cea178427e869f0aa6142c1c280c901960294053808f0bd6037407843e78f9626bc1a48992818f031c4b6417d8f1a0a7415b810116de05f40c48d5516b2259460486190c65031e5ad81f3180e0adc3c6897508b204ec050834912ca30242fc80c686930adc22c813b015a02ac5ac83e7003e0384657423d85c630f20c5cc0716b60a840c581f7056633a411e87ed0fde39141a4423d831608f46038b5b10a2)))) (q (q (ReplayFast.packedGroup 6 0xfa45238023021a298a011c005000e0fa452380cf022e27ba002c057096e001c2a582f31a2e001427186951906049c5318023019e09144f74023880210c421383c30046216a125c12714fe28f2002c057000e365425b8005074e28040678c7914e21a546418126800b015c68b8007080210c421383c30a960bcc42d8339019e21fc43e84b708020bcc2df842d08620fdc43c83d507ae0f4c1e88a7113923394002869719e630e416d8443068218b436e8c011099015e00384010a960bcc216842708622b6402b83c3161e0e9c42d8339019e0fdc53583d710f1015e2a58ad9000e100417985c509560fa47158a510af60ea410f885b00ae0ce2118c21f1c5615ea0d2cc2d063d015e02b80cf14d5015e0898ac2800f001c0d2823104960bd456b8ac113aa122c25b85bf19ca1a5c34a8c390c7e320c18f835d149e27e402b8bc91535015e02d805702d232545348233079e314a17ac2f5065a08c4125848b034a001c2df85a513b62b845658a0319f61a5c34a8c3919060d7217ac007070a2184431885f087a114422d867b0db23004423424b800e152c3ae8b008463001c2a5823116022c3c2cf8b108463092c24682308497069400385bf19661a5c34a8c390c7e320c17a85ad1592276456f835d140231fc538868f04950d7625b802919e2043c6bb8d91190a0e4c2298341087e19a20e8cc830c7e171c2e2870910c6121426b84cf152a2b745e0852503a10bd6584859b160d092e3158aa2834b16ec00385a716110486430885b0ada20a2003c54b05e6001c090824b1602069419c424b8b76001a0efc08f1065048600385bb0afa0bcc216843107ea048453483df10b9048656b854b1602048400341238d2e369a090c42d05e615f421883f5098231e4431885d0d2a162431f8bc31076092c54d4007898215f42a582f3059210b421889d1000e2c041fa848d09ba1a54641805914d2008c58084dd0d2e1c14431885d0afe19242a2853d160613dc5824023819e0ce2003c0070a96048463f89fb0aa2008c090cac30afa0bcc2168289051a10c453583ff04ae0f7c11c883e804704c455880b71469001e4e8848d09820e1416485bf18f21a5c34a8c391906016400389cf14c231fc4f580291aee36442f28c7d07ba0f6c21f83410c5e19ec22e88890afe151429e8ac5158e1c7427b8648800f130463c8695070a0b242df802310c61cac1c7840d081e21bc43b8889110a21fc21f82d90682113c1ed82f508ba19ec31781210246001a011c4c118f21a5c61c8695190601642468da5004617542e48385059215140ef835c8b9331fc52e435d98f21a5c24685bf138627f42e487ea83bf175c2608c790d2a320c34b8c39091a0b240148d771b22179463e811507b615fc28e86490e3a1c9437e81df06ba31c2011c5450a7a2c4c5378c7f13fe008c08a8a23024a29524e8c54b15b22b5c4e884c1070a0b242df85450a7a2b6c56e848919961a5c34a8c8300b2298c63f89ef1aee0f742e485ad15bd172627b85550c9205040a1872b0e3a1c942eb85c894bb18ac52e4dfb952a2aec6d2c05b0985069601d8ad7091a1304213843100fe0f0c58384dd0d2e1a5461c8c83063e016452781a514d135ae4fe854913d131fe01d832d18fd35360218d4c8c5700ec1968cc28b9317242e5862b08b5356e08d8aae9aa704445304d1396320fa452a4d0f89da1212658c433084e0db40d6836a8c2708ec1e6423594d62a74144828d046a2b0a23ac28f0506056c0b084a7036908ee21984270d8233b41b8423195ae16b468b416b8956129c23b848d058e0a24146823119620124036806f00c6278c4f389f913fa28044ef84b919ee27fc27b81c302d6280c2d4825319e905ae09f8555047611d4309816a8997051425084ca99ef15046fd4cf58b8a13546d24c1f8d1635ac36d4b9d824a2922596cac315762b246ae8a44954b109c21880d1173a343a4e3c0291a1916562e385c505a22cb2283c6a10b2a141a4e2c43d19d51fae2d68a008f170fbc12843b981e60eec1dc475d8b4a2c4232accfb083f30ac2f242518b8a135c128859886bb043c05e80b706ba271c09289c486bb0d04229843f091616fc20f862f0c5a17c432a867b0cbe307c1ae845d0706155427b85e1011e1d742b687ea8c231e2c54d85b5154616a45528d8f0d2e30e4308478b85a2171c219842d084e05143c58aa50ab612ac5518d1319cd1e2e24680290b8a12d46b982e10d2e290461c821d0bca1b341d0878b1545184618f8a41024a02f450645e5891a33c2046c4b9009a04fc5548029091a184455b84e3091a00a41638697187231f4678831f0742290c021821d01da03342f2808d024a283a308c48d0b8a087c255857b07421a746158c46810728a434a8c83095a0b3c25c804d19fa171c219842d084e05140988a5f197603d455c8d770ab62aaa032cc83095a28e45118d5b1aa6020c5828aed19ee049c0328a6e897f2a740268ab1161a331c30880bd143e194425f84ad1ab6354c5808ae9024e33d45354c43953a2ac42e3828f0512075c51a8531188613445744dfb8b8e0a3c14484d10432075c2984cf5953a2ac4147828903b22c343648a3500ca02f467a8a1e9be302f45584de582362c02265c5c70b8a0b442654cab807e069c6554de382362c1a540c11b150202c40328a329bc32a6c08b8a409bbb) (q (ReplayFast.packedGroup 6 0x21f202cc97f0f66343a011c5c7094e06a428c4005804601645238005024a2852002c02300b2291c021800515a232c40e88aa90c962b6c1a9853f019e2b720e8c0890496008c02c8a4707d2010c00281e308ea08740e8818f032e312456d41d183c60a3c1418ad91a2e0b7c0e888050a6a06d216fcad905e60ccc19b85a515c22f246fd4059800a008c5688cb10b8e016456d81ad094e146450a81a9042f030455441d1842e2b4202cc0db000a008c5688cb10b8e17140a284fd04962b6425b848909c21a5402c870910c2215c2828353100a28540d3855305be07446498ae106ba2a5216fc427086212ac0aa83cb02422b7a02cc02304962b6424484b7000a138434a863f01b60bcc2e28333066e0cb423b84ab00b22b8416f8a951786103460b42df81b62f343c58b2d0216298a02cc02309562b7c23b824b15b2122425b800515a2138434a8c8301b632c4141828d00b20d7416f8a63152a2e245de8a2d1c7a2cb41bc820910590cb6125800505e60cdc01d833300462b6424484b709c21a546418cb105060a340b0832d15c2016453182df06ba2a542698bbd0e050d76641863f059204fc5e18c950b0616242f0888b09fe21ba16fc489096e2b4427086950d4e1a5c1648add06ee13dc29382df0e223632196c2f3000a092c2d283328497008c0028145094213d456885c70b8a1c2424284c7042f2b7402bc37710b1008e0028cb10b8e17140a28057042e1284011834f07be215a011c2170942008c0028145049616c42d98af502322afa125c0db0b8e1714213843107962bf41ee83af0e2e343a10bc057004600cc06d80051962109c218821709560f2c12584b7065a357457e432d9a1a30ac67d424b95ee2c3c1a783af10cd085e02b8493004600cc002824b096e1384647869707520ebc61c8d0d042d092e02b849309fa008c019800519620bcc2e3828f0b8a0a0c57b834f10ae1c3c64283370c86191c01d86a302be063c6808b0d0a7e324c0da8c431a822a7202bc023000a015c57c854315ee12dc64783a9075e085e57a85ad15f9015e01180db000a0bcc2e385c5028a085c715824b09560cb41ae83a910b61c5c02b435d8b8e171458084e909ea1c24242432d886610b42138431096e0b8468f82d9960606b46ce424b8046036c10b8e2b000a0bcc12584db0666216c1d483af160d092e01180db042e38ac00282f305b2114c1d7885b0e2e0cd4199830706b9085e01182170b5a092c16c8453075e216c38b8307161628841ae803f06590c1e2e385c5028a06b42538d0f143d0b6606d8283084e0224097424b896e30ec01185ad096e35742294217800a32c41ed824b070e085a125c40f10bd085e20788588047001465884270862008c1f4824b0786085c16c835107b50b6610b802307d210c4213824b0786001465882d907d2114c21f83a1060e103c03e4307860e27f432a8b0a860f06b44ee8307143d114e58a81ad144910fe02182d9065a10b414483311a7e344420fc05d02750b661a783da842f008c1f4824b0086001414682d915ee2c5c656821685b3008c00282d904950f6e207885685b30e8416c8af9096e0fa457e849707a2138216cc3e915fa0b644fa8307883e348a125c0230086001465882f304960c1c4fa83db143210fc19b885706ae2be432580bd155910fe1f48afd0b8e17140a284a10a862be41ab83dd07bf1c3c68743db87d2001457e849719620bcc0d68af907b6312c1eec85b074e16dc57a43db85e60b2457b8337096e216c382886110ae13842b183d389fe303a183c24b060e008a04fc1a7013d0c1e00283e915fa0bcc1838af5074e216c27a8332860f0b641f483d3060e2bda1e9caf915fa125c25b8d4907a31a5c61c8339024a286219cc02f1add0b661f48afd092e010c3258aad0a862bdc16c853515f50b666b48cdd1531092e01183e904960d3c1a882d90672150c1aec4a10b8e17140a28b1514422ec4559835d090a13342638a9f179e2c4a1aec7090e2e0cc41d38b028673010c196c4a1065a06b45d889fd01862aca196c9dd1442192c0618a0e85b30d44196885b05b201f40928a1f13ba013c6908cfa865b0014179833706a2010c03a804900ba049450f8a0506f233ca17acd071441092e0028cb110d60e2c43240cf86ee2192011c00519620bcc525824b10ae033c01188670b76293c19a83a700fe295a067c0051496109c21883a1079638ac2d880cf14a1092e1a78351048b294c0d68a08819f12dc0678c3b1411033e24681ad14a60d3c66d8cca804700146588a4b019e008c52785ad000a292c141828d0456058401d803f13c202fc50440cf8506109c1468431094e12ac71e8a5314ae0f2c1a7886710da15b44154023800a0bcc141828d028a100471580230956128471e8a5706660482011c40105e6171c2e2842d0862008c1fa8a5907aa1c6c42e8057995e1212011c05707ae008c51e84c50cc6290202bc4011c560bcc2e385c5085a10c402b83f70cc629040678c9514a2194434d8bf0819f171c2e284c9090a1c5c2ce83a714ad015e38d885d090a13241994023880217141e783d7147a198c520805b0046325c630865104661a6c2cc8bf109922942011ca4b0b8e17141bb8a55099e1214384800789ea373a002c00700ae12dc00283e90046365463c82e10d2a2784641803b096e092a011c005000e) (ReplayFast.packedGroup 6 0x16a463e8cfd10c2218c58d84ff0b0d071e3458233049a2c6c25a855509ba364c34a8b050d760c542c683cf0db505ae2e384d10a6215040dd81a902b61844548415b809a059a091c08d019e00bc2448123062a056c18a84db05120a34563816b0bda307c1298a6f154220ec11c8a7282d7136426a8aa11a762c6a091c08d019e05ac25c84b51a3630e40918ac115362c24087866314d105ae017816b034f30e40e8416b824614f4582412399ce046c0f6408d819e00bc24484f7096605ac0e381a7011a077c55489e9154e0b1c091810f14be356c18a83ed10c61c141f9885d0c9215fc55c41ed95762b045648bcb07d229120efc551019d07462448cfe811b069c0e385510119073e2e284ab07d20742046c9e90352023454841a7896600bc2448005159e2aac0e78c2d0672285c0d381f3196e2bbc10e831f1491073e259848905060a3463c869718720ce450b81a7019232da0e3c0050286154455541a59872048a03cc03b085a0a2459f807900be04ea0b5c0cf02d6050c067816b096600bc24481a513de138434a863f038e2a5426c806f0352311455d831502362b5a0e3c1bf18e506a6216843109b21a2c0378d2d049a3114185831507f106960d281e309b634a434c861f0d2a1a9c34b8c39019e05ac259802f09ee12241478289084e10c416d86f9191e0d540e389e10a560fa40e7852903520c541e141cf90fa216c43f8505062a07b4675887a834b078c69486950d4e1a5c61c80cf02d612cc01784f7051e0a240d281c70a5214ac0d4831513f22f2c1d389e107d228020e3c1bb037e01444f341a59a521a54353869718720b1c067816b096600bc27b8489000a16fc0148c7d069a0d5405b81a50e5614a429385e1111206ec0df844f07020e5402889cb0cdd0696067802f1a521a5c61c802918fa05ac05b8355069a1a5416384b309ee122400281a48353146c29286e103b220620d2c1a908ae0e040d285f3110e1a0423041a98d4e16fc388852b10e617840dd81bf08a211841ca80510cfa272c31641a588ae0e0432f85f318221a042e9846103bd05ae0178489000a2b3c3528a171a521a5c61c816b15de0c7c5ce416b87d229245e58d42805f0014017854515d500be265802f161606b42a48a1f156202f40b2c14313f500be29e802e82b71b8467b402f8aa200ba0abcd510d99050e18c896c805f05940a1802f1566055c61581a4805f00bc58981ad04f6288c05e89fe805f34a434b8c39034a056c014802f13fa352c510415b834a06a40af815b08ee12ac58a831f0d9a294c581821d062a17b45628db102d506a61418427008600fc09741a59892092c0108d8282cb0a3c144814515b62b7455484a70b2a2a540ec81bf0d9e2064026831913dd050e0a281431ab2129c2ca8c4c82af12346938ab48287050c2a28ab282871a5431f869718720b442e38433085a109c0a28143162606b42538a230b2a156c0178aa1163632ec5378305160a2f2c3668d12828712cc34b8c39091a0b442e3828f08661714141842d084e05140a184d50ab6143c2558155036a2c546a589fd1b2633c458183a1062a04820a1c6950c7e050c168828f0b8a0a0c21682890862051402884d90d1601bc2ca850f02ae1b8418581b517060c5407e83f882870a3c1418545036a2a7c6a581bf18e627f2067c0050b8e0a3c21985c5085a0a24213814519622b8c56882d109962bdc067814315f2129c011850f0b2a156c55684b109a22a640ec8aff15f606fc694882310321a5417e863f103a16240b24143819e2b440028ae309962bdc24684fd02862bec6d3869718720ce450c81a70aa5050e06781450b8a171c0028ae305a21344242815702aa132c57b8143157e06a457e8ad108ce1a5c34a8c39063e292c0d284b9096a2a6457f806f0cc6299c0878d0b13e9069657e8ad118720c7c5258af7091a0b1c2138431034a169457a83c30d9a0e9c00182db10fa20bc27f8632834b2afc57b8afd15a212341638aff0aaa06943458a99027e130c11b85e1185e13fc42141a585120a3412a825700de2a920a1c00515c6132c57b81a915fa033c0c78ad1091a274c2df81a515321a2c0378d2d046609345338aff0aaa12d40a18afb039e2e245568a3109ba1a5435d858d079e0f646318af5063a02dc4fa4143896a155424682c709ee369c2c586970d2a175c2ea86a11872192435d8d010a12050400181430b1a0d341aa85cb038e1a720d2c00515c606a457e8ad1034a132c57b848d07a2311a0d2c4cb15ee12e424681a5149506a60028ae309962bdc1688ad10b8e10cc2e2842d084e051425583e90b2a156c2428a4b096206a40e8c5b5046106a657f8a99091a0a241468abf04aa08dc26f883b05c227d418e8af4819f2b440028ae309962bdc2468cb1028a074450c824b15f20ce461c8697019e2bf425585951b522a62067cad1091a0d5c163856110da06a4067424b8b8e2d5a0e8cad1007e32dc0af820309562bf40e8821d149617a42aa85a715fd07460028ae309962bdc01f815f09562bf40d68af915a2123416389d3196216fc55f80cf080206a4430888b10da0c74207834d06aa10344fa888710fa220c228810f07461b1c1f141a98352169457f41a99b1e155425a86950352201c37484ff0bc106a628085050e161782067cafd15a2109c2188af507860e9c43388090a0a))) (q (ReplayFast.packedGroup 6 0x14001802f06562c2c0d686c1143e0304558402f80fa00a60028003005233b436089fd017e2882014c029000a030c55981ad017e283a014c00513fa27a40d680c113b900161c280031ace13f4002802900b2011c01d89f3000613f401482cf095a359c0028059008e27ec244808d09620bcc03c89e7005e133c5018691013f04c44f1407980b2000c27e8029070a12b416785c70b8a01e2046c9e913f60e142e385c513be06f44f380799926154a023c003008e1b2c53f8289085a04ea02cc003005200146b384b10996131c266802f065601f2025c37906ee28e2017c9f313d227fc4f384f706ee06fc3578bc080530e14001823b06c606e46768bb2800b13f41c280031ace06e425682cf0b8e10cc2168427028a01cc002802f0c2608ec2758363067600a42ad8c5c805f0e140018d67005e132c01dc4d10aa500be0018d6709d2000c16e828f00e60e1419d8db9079900a600184ad008e109c218835e804735341e340058006001427e838505ba0a3c2078363047636e2002c00301e606e41e68db305b9000e0178385000601cc00284cb0046136403786e10616103419e4023804600142658003005e00a401d848900962aa454a804d02b61b140dd8d7515b9012e01780230006001426580290076271c61c8697189900ee0618ab0805300a400284cb000600bc1c28cb1017202fc51a8cab143d00a60118003005e0e1465885c7091200a454a84b9009a36a40ad8695037618fc67e803b06a628545d88cab08ee28b46ab853115b900ee11980050996000c039802f070a32c442b886f067a33d45708589081a21a2014c003004600bc4e38c390d2e36a463c84b31b91008e001802f070a32c4014802315b60d4451080c3156632ac05c8a36804700a400284cb05a2000c0178385196217140a281ad094e008c125850f0b2a134401d8351143e288c5078a0d091a361a01dc145000a129c2ca802f070a32c401184cb00062b6407b8aa9152a01343674029800a00bc1c28cb1051e0a240a2802915b603dc25380230a36165455481d900f22a52014c03b000a132c1688003005e0e1465880291616008c6f883068053000c0148073000a132c017838500760cf42468c7d18721a5c0258d270245012e246804b188e2a7a025c005000605142ca84ab162a363c01585a90f1636c4562403b805e0e146588856800b000c039802f070a32c40028acf00760cdc0258aeb035a35e450b404b800a2b3c01d802f070a000c039833719620d3c42b403b80060014567802900e600bc1c28cb10b8e17140a284a10a862bac249834f190a191c351803b031e340457684c7090a312c3cd403b800a2b3c017854315d60d3c001802909263214321863f09420b1c2e385c5028a05742a78011090a1324266804b15e22a5c5778c9d043e2af2001c02f070a32c400285c70b8a051400184a109962b3c4f9854315d60d3c29d8aed00b21b2c0284003800a000c4f9803b011a285c03a800500ba0334517408d811a027a066c0b5005d027e0028acf15d200ec5558cdd152e32343498a2e80a30dec5174003805e000c066805113fa27bc0d681231af62772028c063019e03dc091805105e9023601783851962027a028c0cf01ee0144091848d005e315461c869700c6137425c808d153d048e168802f0b8e17140a281ad094e121425884d11876288a07bc2d10b8e17140a28adb15ba129c2688484819f00bc1c28cb1019e2b6c0d68023042e2852067c4b3005e123402884dd0d2e30e462a80f71796033c22983e9048903de219842d084e10c416c40cf896600bc24684dd0d2e30e462a8063070a32c40a286cd00020bd40d684a7004616545078cd514190146031803b00a1033600182d1005e0e1465885c7051e1714144814516162b640d684a70046287c2ca848515620d4454e84d1161a076403cc1bf1035000e03c8002811b05142ca84ab0d1613641858ba5085a10c46968d7c80f7069c6324051863a01ea001c05105a200bc1c28cb10b8e17140a289fb13fe27bc24484d1058e0d3c24284ab1402023466586970d2a30e435d8d0d18ca0b6c001800113f2141c23780cd13ce059c0dd8d74819b1344345806f04660c2c1e783eb0b1a280a046c9fb096a280c42b85a506790146017807913f627bc259808d13d201444ee81a718a9014601789ef069e146c1c28cb1051e0a245d88cab08ee12ac4ef8a0106f601444bf89f9081a0c2c03789e703c235c2046c02f0a3613f41c281e30aa501e6031837480a30694632402f800a033c046802f00a205945744051899627cc1978078805f02340678005005e152c574404b8962131c26484cd15da2bc454b84f70aaa04fc2f0402f83be132c0468123161a2b64067802f09260b441478289028a2ac43528a1f007e050c0b5805109b21a2c037859517060c2c1198c45095603341e780fd062a2c3c5358b01009603dc3008ce682d72b0c5588b0d051e0a2454e81d9037e08d41828de48287033c04684cb1562048c5868ad9051e0a240e781a9161e2a740ec804d037e331c40c860f062a370a091c53d019d0236067808d024614f456e4123811a033c091800502d6050c29e89fe824702340678123000a05ae29e8aec82470234067802f0912048c0e7816b163200a41638489038e2a8409f84b9009a36a46c986970d2a2c1461c863f062a) (q (ReplayFast.packedGroup 6 0x18c212bc003150a29ec1d38a8c84a717bc2e8424d800600940ca8aac83e70a3c0f9423b88820e4c06f8c0484733084141828f046f000c0d7404f8e4608dc0d382370a361cbc027845117ba31a4230877d047619ec11c86190cba02841c18780800f1004003802c809f08dc1c6804e849710340034245881e001a11dc2ab055e1d9a11cc5c30a3619ec33e86d90cba17742ec827705561df43c487810682365c1bf423785a60b3c29e8535135d08d62468035183908c621e85d1052e0a74399421f84ba351210bc2a9057d07ce00181b083db0b4c1678449013a0db20cec4470339077e08a8ba283a30a5c63641cf8526099423d41c788ba196434041bf98d60af20d4c38708c1069e21e843b0f7506961c5875a82d70e2c3c0416584ca0af2091c2d3059e145c091415d852e17f20adc2971c29050e15589c08247112404e837281ef0e3423040cf819e101c3ec40cf85aa367a03ccc6708b500763c684490efa0e3400e812d00f100763c684470f0a101c3bc844708921df43c687910f02113c27a83410f0a1b9c21b845d0cfa195c0e48c11003a033c1ab85cc819f0b4416282cf17ee0d641d88bf3096e140c27f83951931007621b878d0ef21e443c0844f08ba19f432b867b09ea11243be83410b82111c3c286e705a20b1416785690ada158c3aa801d17ee0d645f984b707a6137200ec437084e10842418019003a0e8c1d7862f1692293203cc2cf088e1e1403c8a1314360ea40948a0680f311243be878106821e34227838d0f2217042238785086e0b3c0948079080e19ec5be83a50c5d033603a833481631254677408d877e0eca041c2d105aa2e6a03fc1ef0c9d01e62308065889e11443e9404f87161eca023c2ab057900ee20387de805f0e14003402d880e1e82015c4050f4900a61a8802c8047123c6594005806a1a72001c5c50b8e000c16782dd095a359c002802300522bd40178abf00760e84079836304762ab40238af70056013c1fe811b13e9013e54c8ae31b32340c3678aff099e2bea023c029000a000c0178abf00462bd46b384cb099213345718aff1a062a6201dc029000a00bc55f802315ea000c6b3842d05120a34218803b15ee132c26484cd07ea0954089811914ce046c5258c5313e900ee0148005005e2afc0118af500760fa408c8a4a807700a400280031ace12c457e8ce5000a00a40018d670372080c0118af515fa122c01d8afb050600bc146822b09b62afc34b86951942320c2b7855515fe135426b8ae31532366408981691ad232545338233155a0f3c629833b0c2500be011800500522bd400181b90406359c25682dd084e10c410f8d4d15fa0f1c5258363075608ec0178af7091634bc01dc4d109a6133c5718d9900762bfa017c023000606e410f84ad1a9a109c21883c701e613b46b34029809e011c017802907d2008c6ee8dd4808f00bc00181b90052087c1f48a45008e013e001832500f9011e08b89ea805f00a400181b90af2008c00181b90052087c56083e901e60c946ee89f88053000c16e8023005212b46a6842708620f1c3b783628053008c001802901e60c94191802f00060b74014836306ce0a3c1418365036a078c079834b06460c94011818f1ace011c0278d6a80b3135c2de404f9402122c2588ce50b7a1a5c26786a11a0227fa023c00305ba00a41b18367051e0a0c1b281b501e60c3419180231ace011c0278a1d021e02c453481311465013e0018d67004600a40798323061a0d8c1b3836505ba0a3c14181b50236011e5608abd158a01642de40298046000c6b384b10372080c1d08047064a0c8c186802913d62b0c5608ac9157a122c027803b1596133c26b8ac7152637343678695154e320c515805b824e298202cc4b1099e135c5638a931b4e28ac6a940298006011c1868323064a0a0c0dc828d045603940118d6700b2133c26b805b19da00a40328a0113f227cc4ff89e70916044c36489e31bae277a032c4d70236043c5838ae715362874534848b150100a6011802880b7000c6b3805909ae133c0238323064a016c25f89fa80b7000c02383251ace016426b84cf061a016c23386950c7e019454b8aed1ada2aaa032c695190618fc0018065156a2a445e2808280cb000c6b384b10d2a013c31f802318ee01e455080bd00c901e66638c5680b727cc4f489ff13ce016c36740598006011c19181b900463172023c00305ba36041478283095a0bdc2a881b4805f2b0c014cb01023627ea011c00303720a0c14685bb00460c841dc4023805200140118af6805316ec00181b905060a341938cd31b95008e00285ad15fa122c2dd8005157e000c6b381b905ba0a0c14685610456096c1dd8ae301e60d8c11d802315f6134c2678a991b4a2bfa011c4db0a3637e2002c00300520014194807c800b000c011800503720a3471a4023800a00a400184ad084e10c403f8022800b00bc26d838500060b7425682cf0b8e1714079836304760014015cc931bf100161c2800306c608ec079802f09b60b746fc800306c612b40148c87000a0b740158517160500ae00184ad0052321c6b384cf06c600bc26d800505ba011c015805907d235342de404790e20e2c43d402b800612b401483fd06c6001416e83ab008e01fc28b8aeb158a2a7c681802a80b3145c52940478a2e2c5201dc55519b2328c2b7402f8052) (ReplayFast.packedGroup 6 0x53c2a38a9e80cb00a4032805080df02fc50680658b7604946f040578966000c0268cfd0c7e1a546c780530b5e2a32029c48f02d1014603e804f0b720094014804b0006279c4ff89e5091e01444ef800313ca12e469c86950c7e169c5018cbb013d01460e1805302cd013e2dc8af710be0e2c42c404b8a7e2ab4558800314ee123c54884b90a3616bc2d384e3156e2ae434b86950c0e18fc24c8cbb1486297c5df86950c7e1a5c3038ab1000629dc2478a91139a16fc4f4802718e6218405c868502a205fc14e808a8077000c247848b151900a6012803b0a7e16ec2698083155a2abc2168431145200a45de8aab14be0fdc272403b804a00ec370804b15c62bec43188590a4a0df440c81cd1461012e012803b0dc209740288057009e35840258858809f013c1bb89ff017e288a02bcaed10c62164292837b103207345174051818e013c02b804b00a22bb202bc0610d5a0734541404f80060a3c2198283084e261c4c2895b0a8e37d445a82ab06e222cc15d897f0fea18da01dcaad156a00a402b8aaa805301bc36d842d086234b42348064804b00a40128ce1004a10b4144805f083d00960f18029006e2014001804f077a00ec01289e5017e282a01dc19300762862027c1e3009e030c03d40838b8e134c0ea853080f7000c4f2819513f901962dd83f8809f093457c4041800601040278a88808306540c98a208077030c4ee403780060a3c14181af077a07ca014c5b900522bdc56c80370076030c4fd403b851e078c1418003035e063c543849b006a031c54e8c810c0a010401d8ae88083320c5e38d41146900de2dc802915b2000c54380650b8e109c21885bb160200dc28c834b039616bc58783c3074e07ac4ae40378b722c0421384310946359458783a710b500a603280030b8e00a40128ad1006a14d457d84b3008208d41a5851909462bf40ab80368083000c0128ad1006a063c6c240378b762bd2014c06500f6020c29a8029019a00dc6618077154201746468a38805300a421384310b5e16ec12b83c310b500a6259848d0b8e00a411a8d3906961a5c34a86071b12063c28c84a3019e32f402080bb1475010601a860702a230e4002813d058e01042b3898d130a14742f040cf806a10cc2168427086228940ab85bb1b3903360018a8b0052288a041c06500f6030c041853513fd020e00189e5006a171c2598d29046a1a5c1a586071b12063c28c84a31402055c2dd89f880f7000c53d807b032628540668083152a000c53d848f006e06f459f8a2c819b000c53d807b0326285406180c713dd01ee03d8083818627ba03dc28f03c60a0c0018805035e29ec24780370a6a2b740638a9519923344567406580ca000c53d8adb032a0a3c0f1828303622012032c42708660dac0f185b90006019424985af095e0334067807b004a093435c407b819e000c0418a8d00f616ec54240cf80060a3c0f1828303622a1c57b8195069e22c2066c007084e10cc1b58003051e078c14181b10b8e17142588485019a2a1c57b8195069e1cd2066c14709722a641a787988107124c01a819509cd01962d780071616000c2e385c5095e2c5403284b1097212140a38a9e80cb000c544803502ae16ec581404f832e282a020c0351872181c002856d02a100ee0318d04805f081c414402d87160b02015c12f078a0f1c02084a906c20bb200ec28b0502089a00cc01910f6101443c4019880e100c4404011802200645bf834f16f900661a9835717e900465ff8b8106a22fe2003c723003a1004008819d00320e140034019809e006400e840100220674016802b174e00ec155845108c219ec34386d90bee300415e857d04ba13d42de402b852e0a4c3b04019803a1004008819d003a10040678ba7003a00ec016804f0802001c27a838519d500460088561009e00742008579019e00b401d8ba708a2384436a865b005d00462b0804f003a100416882d5080a00443b087fb0fc60a4c132845105560af431a86d9180215f46524011809e0074200843d052e384436a86d70cb617dc0ad80110896114412d80830ee90046027801d08020b4400c8011059e11841c28065019a00aa032c38500ca092c3d6406585560af413281a4809f00742008405080e1e243c28797182a067422887550f22158414d843d0b9e1b5432d816b08c100760d3879708a21e4421e80650cf619f436c8c1102d6013c2138447003a11243c2877d0ba61a0c3aa8733024610343bc41238f2e1e2430e8767075a09ea027c1a70f2210f4032867d182219ec36c879705a60b3c11887890c3a1d9c0918c210f0219343a581ed056a013c0c181ef02720772091c1a70f2210f4032867d1822195c33d8797085a048c16982cf03d908c63c8843d00ca19f460886570cf61e5c16982cf08b2048c0f6c733046230c427e877d135e0e3c3bc412398421b6415181230efa09ec0f7823903e6022427e8d370f01069e0d3872e80cb019422f41a7855611440d386ed03d60a5471f81d118da18f432d8463070a2e9c12287aa834f07b40f182a3034e1bc434385f70cfa30441558729087a0a5c2e8815b057a13f437d826503e60eb437b41ed83a21ca20d3cda108c607b40d341d18556114421e81d0805f1004017846082cb0a4c0b2427b8f0219343a541ed870a07b207bc45101ed096e228844d0fd102a615885250152))))) (q (q (q (ReplayFast.packedGroup 6 0x9d415d419384be09aa0c0c23d024a31d20bfc1f50cd505ee155816b8ba605a636b81678bee05920aecb1f16462c7459580bd16bd04560ae8b39176e04545d0415d82ba2ccc0878baa82bb042c0848b4e82af07747278052829f101422f4139889a0332093c38d08c5048e1cf80fb07f1006e00d8015000d048614b8bd3057d03461558164819f068c0d58290809711f413381f708fe11dc02540cd8872117a003c0071369031e0038c50813f001c4c9408b800e3812041c0070fd901ee00388cc80ef001c467406f800e37ca032c0070691016e0038d2a80b3001c39c4055800e3912029c0071bcd01460038dea809f001c5b2404d800e143a025c0071b5d01160038daa8083001c2c8403b800e355201bc0070a1900d60038c40805f001c64f4029800e121200fc007003d00960318b6a80030004200886110c600940f1885f03a2211a012c00310c621840008401051e0a0c01281af100a010414e84fd10be009e21e845104a50096092802500060004141828d044e20a42d6804a800b11046024001806e1b84003802f000a00dc0a3802709b6009400185c70866171421684270862000453e84b7005200d401d84d7090a155c243804b1966011434a8c83024e0bec52d805502f603446f38a268077000c53c85bd0782046451f4035806e00bc00084310866000c216842714fa00a40128027000a136c141828d006a15f41fa8925115a16f201ac0370002000c0128005028e171c141828d151e135c2ab80348053000c1e783d507ae2a3c1288a5a80030094002800305060a3400083c1044e20a40038025006e17142e38147000a00042548485078210c421684d707ea00bc0148249157a0814524402980522b2a000c007004e009401b8005028e136c2e385c50002129402c848480030094013848f006e00bc26d803b158a2bac58a84b71966081c34b86950c0e320c2de8151024e000453682fb079e094201dc025004e123c01b802f000a013401d804b096e32cc02286970d2a181c641814f024e013c0928a10809f081c08d8a7100b62802026c003051a0a0c0128035845220a2017c005004e00940018283051a2a14560848f009a2b9c65986970c0e31ec52783c1005d001601b8027004a013c56b86e100062a1401a848f0b8a2b9c6988cb30406014434b8c390c0e00146c483a10af6128c58181951a1a2abc2a88af4809f00dc0138025009a013c247805315762b3c25b8cb30d2e1a543038c8318f6049c08d8a4714c627bc01c805b80d601da029c065157a12dc2478d9519660b844f586970d2a29140298c8300b50196247824700ca01bc6ca8aef00f600d424785c51872181c0028d8902a20e84101857b09462bac0ca8d0d15561544571406f891e1714216843113e628046988cb304061a5c61c8607000a18346c483a10af6128c2cd89fd07ea280c28283d513110196123848f00ca2bbc037807b8d2e35cc2cd8af080df0edc524805302262992032c061076e091c2478d311966080c34b8c39000a0e8468880c70b8a295c504857b0672128c529405381a200e4322404f800610cc2168427086229ec53e84b70006365417089e51a7a28fa026c6e1006f0094001807d0506109c146843100a601941148829009601340378121078600dc402807b040e013a03dc00314f227ac0ca80c3158a2afc1b2831080df2b246f18a0080cb00944308289051a15842cd82551076217c423843d052e384436b80578bee3852029c1e3004a000c431886105060a3442f8847087a014c41482290ac22d12029c1e3004a218c4308289051a014c41d82550b2e15f4161885c80a7009c26d802500fa218c1558861052e014c06d81e303ea097c3118ac113d60aec2b086350b7a18942be81110c81014e0f180250006218c430828305120a341138829009615842cd825510760abc42f8847087a097c0ae40519582081c583403b95de081c55e4027804e153401d402f84522b040178b068077009c2db8025007616ac001828f0506109c2188051093e12741e181b100a62abc55b804d15520e9c49140538862109c1e1800300ae014c0908a8c80af10c421383c302422b22029c805032a2c0c56d8247162901462d1803b00060a3c1418289051a14ec02881471c9e09542a181b100a6262c37f40538de62a9a028c0070b8a171c2748484809f279408d8a84809b000c5538a77040e2ada025c003009629e45468209147d012e645820704162912020c003008229dc5078199156500ee0018283051a16ac114402980062a3c1028a58804f009403e8003150e2b0c141828d004e08a40178b0e804f27ec56185ad1bc900962dd85b9004a218c430838510be27144234025809e00942d7803a804b0144014804f009a014c12e80030b7e009462386970d2a181c31f8c73055a169c54789db004e054434281f50dca189c12081110b762c22012c04f0052014402980250d2e311a012c7070096013c014805100a612e409f8607004a1922025c04d0b02218a012c025005216e4025804f00a2014c43184b9000616fc27186950c7e31cc28f818115f62a2c4eb802702a21a1405c82990115014e0378a98809b014402785b9004a00a4025800300a62a2c550848f009a05a2029c051009e000c032804d00ae014c2d38a8e80cb013c2598029004a000c53a8a911a721a5c3038065141a) (q (ReplayFast.packedGroup 6 0x1e541cb8d5f0ee609e40ad40cd819a023420084050f0e1e8c27a80ef138903360468401080e114421e85c1059a0b2c06684610cf619f4343862f182217dc13b826f0b9e158438a8447072e0f1c075810908a210f4230867b0db20b2c16685c10c5e09dc2ed857d04de19f460885cf0ac213d42de8d5f04d104263ab81650eed033606680b387160e5c1c2879f071a1ec413882e3030215c42ba8cdf04a1023608481390e4202342e1843d0e32114416382cd05920b2c68c80b30eee10345698ae5061a095457940b3887a0b34228845f0d0e17dc16585c31a3209bc013827713822dc4239846d03a2056c2c686bd0d7e1a84355843d08be1a1c2fb867d0cae19ec32e82c708da11ac2388dc1049a14ac2858245016619e2046c109011a1f82077c38b0f8d023609c872108a21e3c04687b90876095c0e3875f04ba098c1248770811b0aac22885c3011a1f5c13a80db01d61d7c0b282650c6a18e436c86031806047c2be80ef0e7a10243d44275889237dc3d4408d859a0b2c21c8197011a346434380db04de17dc3b782bf03d61d02066c38b0f89023616382cd0872023406642718f621f14721879e82730b1c16587f90fe610f409c87bf071a1e542318dd30cfa1a1c3a286570bee0a8c1ac835b1b8213f404482070ea504e608487e70ff209c460a876508160e5c3f987951abe1dcc12f8139089e1f42138c7dd04e215b43b2879516b209d413dc39f01f6038466742758fe609d413cc63d0cb608443e842759b82056c3a9877300a61862138c7dd0fe610f416382cd0762199436887f3033a1e5212dc2c90596094e2278380849b10f42e082cd059607ac68c827718d9071e16682cb08be094c33d827104de18ba09cc43d052e094a084c1090e4204e422681c7049a1e0c3bd878f0b8210f416382cd059634643bb82e304e9093607a81c704b610f43eb80f50ee218243af87f90556059431e865b049a118a12dc44d0e2a096c304876b194e1da212dc257058e0b3416587590eae0b8c12d8d1904eb103c569425b858e103c56a41c7889a1c540e387010876095c0448bb30de9095e149826504a70b3416581bf04ee09e468c41c7858e0b2c21d838d038d04e639082c9059a11341f185f10cfe117c21e81390f1d09361c587cc82731c8422682c9059a0f8c2f8867f08be10f408487d70e42113416482cd07c617c433f845f087a1b7c33685f70ff20aac30e81650ee218243af41098e4204e422a83a1079e0b1c1648439049a094c5698acd08220c7408489ec84a704e4126843908aa0e841e782c904ae10445728253021227da12bc139049a10e422a82c904ae042622f82c7059a0b2433d867d0cce07241f181090765095e12b8ae5065227c212bc30f062627da129c06306120ff2126c43908aa170c16682cb1a31071e0e3835a82731fe43f9844d08820b34164824d04a604e43b2857d0cf6199c1f180ef01ea1dcc15a82671a8909561c5877e84a70b3416483e1186a04e2128c3430051093616382cd0ba615b4644424b85ce353a124c1f71c35091e2b085d109fa36d2122c2c905960e241c0424188b22eba106c125041a03b211fc08f0473073440b884b029221520fec053027506865d980eb0542392c0d08226807f060c13f81fd0362081c01f801e846b052420b80a8841713d41c7833c800b101c2e980050daa106c32d819682930ac41c5852518d1051e21d80f6828b0a545f6400f801e082a025c00f0095031e00780c68243003c5f04083801e020a037c00f00dd0196007806480b7003c02d4059801e016202ac00f00a9014e0078052809f003c027404d801e0132022c00f0089010600780408077003c01d4037801e00da01ac00f006900a60078028803f003c00f401789fa3802007c72d0dfe1c7c0e68727052e0aac00786eb02922fb2007c00f028e048427e82a31751003e37f8727028a07bc0f1800f002e01d411a872d0e4e078c5ad863d0cb6084438f4235852e1cdc3e787c91ba610f40e887af17da100420383850f3a1f0c27a8d8a835714fc0f0414b871631ba0a2c1f103c608d43c987510fee06ac6e08637182208e43de8443114e04842b084fd028a0494096814b0ec6174c3ed8c130fca1fc41c68c70846b1bfc39381f1046a08e604e8517028908d638681e316b618f432d844301ee1c7a118c38d17d9084621e802c82930e2c38941458292051415181b68417111c01a8c128413054c0454177828a007c0c4802f0ca605da103c1ef184908165d6810916a1076614981d880ab099c02a40cf8006033a091c4590245006e006801a80a30a1c02841f3850607ca0f6c5111b79076612f823e81930a840644055856601520eac28517ad013e133804e80a30a3c02841cd887a214c21e888b087221f45ed81cd0556075415f8e3f0526203c6d9883483ab10f45ed81cd087221f4393863b0c7a17ec32d81d508c61004430838f09ea0b8c19e833300e6018c06580890a4231d41a2803483ab10f41c58874839b078c0f481eb1042203c0e5c1830d8506fe0df845e828f051c37f81e90ddd051e37581470292078c1518ba9056e14d40ec41c384be07d410841bd889e31ba0d5c2ab05521d420d3c43d0241052e0a5814519f1069612f81a3852e308c2e7419d887a38420ccc43d08bd065e20380cc832b10f445340f18da61b5c30b85f701e2) (ReplayFast.packedGroup 6 0x24c6fa81b91a6a0f0a10cc76d08b20a8c02c8cc50246040401d802f01262ed46fa41ed85fe0ccc2d183fa81ef113c4c34025843200943b780f703da0724118c2570d3e08c20f6c45902760a1c04e82a30a2e37d436181b903d9086607b80250ede03ec0768c590086027428b823d03db15441b740f7804a038e205845908920e5c07b809d0eda1dbc07180850e7a090426a80d881ef13e40f640d9872e019407782e919c502160808131007600bc6484025810a009421d843d01ee11444ca892d12ce0e2c149826505560af431a863d0db2196c2ed84630afa100439e40af87160e344bf4025804a021607d810301ee1db4080802f02660a8c098803b0126021c21982910ab211641278447072e102c1fa83c30103020413485bc804b1164012813b056e0a9407b839708a2102c1fc857d0bb61b8c36c865b028e00b413a8280804b03dc22c80250056102c120402b888e0e5c1518069015e021421a85c50006000465482fd009900963b68447072e116415180ad0156014c01a80d9051a10d412d847d0816003c12083f9078a00ac2b0857d0b420094186821904f2045210ccc030dba1b8c608865b1c22051c016899481ef1fbc07b41a5812e00ea0c7c4311b46000207bc18f079e03dc15b8183034a040c0808131041b07bc5b741a5879e063c07b82b704e219ec36c845902760aec006809703de055e0c182a3041a30940d7812f019e108c0ab85970ab9055e1ff821907f103de13886870bee19f4608867b0db211440d2828f0556300c07b82770bba12ec11982970ba206746e0849109ee15543a38156857704dc228805303de060c14e857d0b2e164c1f385d8853b0e7c22c812307fe0866206821884e31144016827084331b8410c8c2884b7116405582bb00a508c654180ec834b08c412d8235053a25aa07bc0f703490aee1cf831a855b26ac11a890884a3024c128429d8ba625ba14cc43b134d05ae4d6893502d626da13ac6350cf605940a3892884e3051c0cb898e84631fbc47888d311de09c4475412796c21fbc1188297024e101c485899d04ea26b2118c9b712b22444016826303d22f8a093cb61052e049c48388e7089e098c0df4127852e07a46e08c6d0c7a113c32d8127132d05fe4a889ad02fe26da0d2c7ef034a236449b8231125506961558451080e065c0a18b710cfa1a1c25d8c110bee097c46d81a511a9097e0f48dc11816245a122c29717d9069614b85cf0ba2056c2b4856309fe1d240ab416783d208d46e08c0b129d03de14982ab08a21fbc0b380f70f6a252447d899b04be069405486750ad61594122428f8fde059c07b88fb046a263a0b3c293055611441328407037d03de15580f702ce1a1a141c18303de06ba140c961029223aa13fc95b029223a213cc38b071a258213bc93311b604e4496427583d20e340de4231852e07a411842718ba630cc07b4261805a24d20bfc26102fd09be034801e84b7246c469824b1239095e00a800901d909562038c6c84a3025c00f411f8736047a121c1890486001a123c49103310916291851f033306646804161830614f42a28dd9036211dc0b0420b887a11846198c30811b14ac355808c8397171462f419f854602743b78291033e06da0abc58d0d1a055a0ccc6a3011b02343384185811a19220abc08d0ce5051604685e08137061402d407f856e145c14f818303de36b403f8dd103e6026c0228dff02ad01ce039888081b70b8c207820a80e701cc21e884f028a0e141c5838d01b626444c181c9117a07ac4d9845105562d6c5a281a70c7a158427e865b033107260f781ca81b70e341c58385087a036c0f589031322260c1548dc1114e069c31e856109fa196c12281998332065c2008db51351036e1c6838b070a10f445e89031322260c6e08517013a1dbc31b863d0bce0dbc06d81c90cb626a416b8407032e106c1d94145887a09540f58dd3028a094412389a10cfa1a1c60885f7033a056c135856112aa0994126893c84a307ac14b843d04a1095612a880b087a07e412386870bee095c1558884848f00b4123425782ca20c212ac297087a09440f4881c84a32fb448789b3055206f20fcc1ef03060a8c15b8dad1ba2387c02281dd02ae03846ff81f90862255a126cb59054207dc1338bfd0486006c0378053014908f604e8dba80e725dc03989be80ef07ac0a24073849a243411e82b7055601cc46581ef0306072c4cf843b028e2f74343851b0bee30a40ee816500ce02ac49d806f1c3e01dc045843112ae014a039c9b1055611440f58e3f028a18d431d863d082e10dc21c843b0cba17ec32d89b9133e118c2008989071e13d41718dc506660cf4179830100e60e0406580a10112029401a8cb4849b08d44d8424b8c521984326424788c2091622889b2847b0e2c4d84235871608d20e3c2470b9d05a6026803e81ab03540b4418185560a5432681e5181905a6035810682730e1c2928bdc823f038c11e41098af2390a077c5930b1e00a2066c02b086902ce22c803b027502360468720815305a439d408d811a033405480b28133025404c801e8167101c3eb40a9819a1fe4066808d07421004165878f055610143d487e1182a02cc3af81650c6a18f436c865d0cb6300c0a387cd0afa1ee4054825b0e7a1d3c05080a5088e040401d80350495033604680cd080a101c20087dd0fce))) (q (ReplayFast.packedGroup 6 0x5c33a403d81ee116400880cd081a13d406987cb007903ee0f481eb1132271444b403d97ce01a41cb8447007a03ec03a40d3881a00440ae8b25024a1f2c0c540cd81ee116403e800100220574096812b024a03343e580d2819b0e5c20580cc80cb111c1e183c500ca00d41a3818c82932d840a4415792fa23cc4578cc112d105260a986350c7a1b6432d8149087a10ec07389a70c9a26520a4c149005a03664db88c31ba6265a034c7ef00d2036207bc01103e1034e3f780d3116a2d846378bed01ed05565b081539c7e0afc14b88c111a208d444b406996c2101c03440d992c6101c06c414999722fb2093c183024d04ce3d38b6e82532e3c05c8b46824f05b414881ff02de05a2082c421199902de5ca8bdf016e2d3a01ec03d00720f1207dc05f00c62eba079c99d125e00144d340ef82da041412c4087803e094404340e7887a10ec47e40e3868210ec33c8359011213f410340d991de25cc0a4896a81a723a44af814912b501b61cb83f500da3312051c2a70552238a04fc44f06820e1c1c0408583d2085a038c40b0b260362034c069137626b414b81bc80d327141564043836a06cc021802e80cf080423f8178804b099c1244015868a00d2008c4590022027400a827b16b202146d9876f0892389c012813b050e038c648806f00ce0bfc18182ef193614441a1837280cf00443b78015013a009422c827b16b2021409d8287192201bc151812301c618646d9844900ce01a420683fb07ee05cc077842f00e214441b8832506e501a603e80f300e205d41ff85171c11009600a801104f604dc0128b590ede02741518069005e020c033c517036d009600a827b00222d6409b8459013a02140128db30ede02741518155042a033c0c380ef07f60ffc2068e0a804b005413d801116b204dc7138459013a02143b7809f081a000400a8011026e389c15180670b3e16a411485970049019e00084590022027400a827b16b202143b7844907fe10bc03385510479019e1b680a306e100961458517033d004600a827b0022025c22c80d30246049404482a3004a100420680af01ce02844cc85fe804b009400a80d3002209ec0498097003e1fbc22c812300ce01a41fd8d150afa03ec0944067804a0a8c00a80d30022049413d8093012e007c22c813b050a049c0aa81ad02660bfc03383fa82671164091861902e604ec15282870fde389c00f80af00fa01c41818c9b026603ec634857d0a360ed427d413388b2048c094c17f047d049e11785af044d016622789b68023034c00a82a3002201642068127015e0e4415181570b76259408a412788b2039e09d82850b5a16ec1154059854600440978423002a0094069845907ee0fe402c80e681f7054c099405980d2164c0ab85a300ce0d8c145837500b2178a073c459054604bc21183f902760a14033c59b0b4e08aa008c025002a034c3f7827b08b2039c0918011081a019c09b84010b7616946a2899901f6218a033c45901a604ec1438619004a00442068401002a09ec07381230fde0a8c2d685bb00b2019c0da81e3024e03ee07d827e824f049c4af40fb815e118c34385f703a2059c47b401188b2034c00a8e27002204dc0948069013f0fec1fb85930862169c07d828b1c06027a07dc2a301f504a600a827b01ce004409b82a3005e03ee6fa80838006388a008c01501ce034c22c813b050e0a8c13d812301c603ec041802505e20a941448619025237d4112821d02e6004421a805903da01f4038815d07e2381a02cc5510a8a06d2008c7ef08b210bc1da83f70afa016417f8391026605fc4b48c27002104ce2288bd904e103ee04383b5068e03ba071c28719ad019e09d827d1afe019a069c0e30262005413d82a301f6116406983ed07de063c07181330202005413d82a301ce00bc14882151be9054e155816a81a70a8c00a80e304f604cc09880d301f704bc21280fb02a6055a0b5c2b11775055e6fa828b137a007207dc101007600bc04340d39c4e09ec08080e302060a8c073806f005e021c219834704260a4410a80d3036e016468485bd02ae182a071c0930349009660a8015804a038c00a876f01f60724118861903722d8431e816b0cb6113c10881971375038e071801483b30e2c4c341b996c2059412f88dc82af13b4279802880cf01f40ae402b87160e344cb4015805610340578391004a102c07d84590b7606e40338125012e0454682801500ba048c30c812680cf102c0dc85a50b76103405783910546055c093861904b2386c1188067051604541ba8df482af116415b81ef02760a740ab417f88b2007c09181270c3201a468a4123856e07f2076c26304ca2462015c025005603ec07681b9041a04b4049809702fe165c30c8d15024609ba0bfc459024e0adc0f7813b03e60284029825b073e048c27c86b107ee15f42d1855318520cfc179838502c6076420384630cf61974129817f1269076649c81d912a508361518207024e18646af8231171906e60818101026604c40938183041903b622c85470a8a016429a812303720fe41fd8423073a01341818251054604bc076804300720a0c118815c8373040c0998131187e049a07dc91f12e625f4002c0df000900ae223839708b20a8c10c80fb0e7a09042cd83c707860494103802b02760a1c0dc8df481f71db42238397054603ec080803b005e) (q (ReplayFast.packedGroup 6 0x1a1c2fb843b00d2098c4738dc112b101a65b08405089a09ac0df81e9052e244201fc017002201cc1c68d9b0cfa30440178069087600fc27e873b111501a600b801100e60e346cd86870bee00bc4118dc11115013e14a82931145010e14f8183046e306a017c01708760044034838d00e6232403b8589005e2004008801700d200bc21d838d00ee010c0fb82a1087623242be8267056a349462d80f901fe026c3fe4043828e1a1c2fb843b071a04b46e080a2805f10ec1c6807311921624017804303f22052021c1470d0e17dc21d838d00e623242c4812d1b82253a017c07308760e3420281470d0e17dc01788c90afa099c0278d2501f203fc1288043104100be0a386870bee19ec30d843b071a23242be82ab010a07a4136826b04ba07dc70e82a1056a349462d80f901fe058c01781c51b6e02842198086813733a402a822917fa03740bb80828127026c69240439b4219f460881430afa0aac2288b5b03c60a7c14b819d0ba206fc2b084fd04ba2ff400d81b500860a1c10d806b1a8901a600b81470d0e17dc068867d1822052400b81470d0e17dc0688069052e20d2034c017028e1a1c2fb80d108760e340088073119216242028085104a20d4409802709fa00fa00bc855002201cc00b8979071a1014401868310a5005e0088979002201cc20281470cf61b6430e809300d207e400b4093802201cc0a3867b0db2187433e8c110cae0e341518405087601a44a2891301e20a6c4a080270b9e111c27e8561002e060c0f782b7040e24fc0f980e305220b5c2fc87b6802f237c00b893e80d30a8c15a8069030607bc026c03f0396145402680451c2d01a640b801100e6101400b884a807f07bc0c182b50546081c0f98093024e0a440eb80ad007d019644586831021012e2c483e4808f0044039401788760e1c0324011808e004404f8139002e012c3f78069019622ec4cb899d03d6113c12a40cb8206098c452894701030e2c03b404b808e027c00b804b00d30aac153894c8097011c04f8017182a01a40088139057a18f432d804b134e08444cb404b813e011c60a8069002204e415e863d0cb618ec2fd86371822188431a86d90b86300c2be80810ac206744a588b9125a26540fa81c303d60e2c016820f08c6106408b85df0322032a00bc0fd008e027c0088017009603643f780f3055603bc081c2bd0c7a196c13840fd872e102c6af40ef84ca20aa034c26500d1012e2cb82b30542099c02581f71c4e054c0778ce9005203f402a8e3d02b2007c1148189010503a621e807681b30a54149889c813f011c424408188b20e5c2238c150816304c1fa83c301d20202034c2631229015e1c58994808f0e340348011002e027c02380d9052a015a06cc047002e0044034809f11a20a5c02bc05701b1011e034843b00ee01a400b8011013e051c34385f70022011c14b880e808f004402382631001027e21d81bb0c32028408180d9089e00b433d867d0d02197460885fb0706027c25e816703d636fa0b3c8d10e861cec708850309fe14a435481850aca009445141038876051c34385f700ee034401287fe80d309e40b3806908a2040a0b3c011100501a64be809100d1040e105885280af113c081816700ae1a1a0b3c959041622a20abc17103b505564b7800512d5054e1338cbe80d310ec03441498ffe30c441a4139852a0a5c45c4087805e021a096c43b0271040e21d81a88107088c04140f785160682078c403047502be008807280970acc025403d852a03c200bc03d002e02ba066c43d0199039e203843901cd033614b81be802f03dc20680cd007a0e2c47c8995087a370431e865b132e09c41cb8d5f002d03ee15482ab11fd03de1c6803c81cf099414981be819b09e401e4069841630c4282841d062d00f601e8069019a23fc47e80e70556114423086870bee05940ad88d5004a2382066c865089e00440668461087a22e40c089a6819b19ec34386d90bee193403c88ba80d300f40088069019a2254483890508a2082a066c43b089e06a434385f7019a0a5c105815b1132223c15588c902ca0af415a81030afa087c44640cd922203dc1558165004a236a034c43b00d2028c066846108a20362051c9b70146230207bc89711ca0a5470a40cd8d0e17dc6e04069855210ec227813903521a1c2fb816500f2228c0f4802500d101e6154807881470a540f28bec80f3079471f403d802200f2032c0790c9900ae21e8244802f005c032827907160e3400888b703d6028c71f863d0cb618d436c80af081a00ac4ca8c03087a15f413881310e79019600880cd007b055c0328235007901964b7806511d9033600887cb0022055431e865b019a03641088299005900f601e88f081a7301c4794069981622a201ec8ed112200f4475406592c233044554017802e0e44206854b070a004403280fb02ae250c228828100d2079c10588f080d322ac11a889080cb004400b8391081a152c2a2853d0aa20e14069815702d601a44a18c190afa11641cb840d00da0fd418682fd00c901a61c287ef00d231a45c78be917d6369c34a863f19062f145f28677063207045ea8c73168d034e5b0814902a6305431e80690fa903365b08153029218f460a865b0fde09c201ec44f0415005e00880f7007a0e2c13c80af00560e3405184f508a223e445b8947132a07a414a8263034e) (ReplayFast.packedGroup 6 0x52a01bcc11010500a60ec8461087a263200fc02511e20014477401d85460944612401589ea0e3c06d82e3081e047c1998063013231d400a85208037099415480cc800f0994003401997de034a00bc1ef02c1004e1458132800f114415581be800700440038db30005001e0088003040600945ac801704060094001801900260adc0148203004a000c15b85790032004c1338b59000e006c020810700d6007416e82e901d6367c45f8399008a078200ec0eb0791006e1018025000600642dd80138c1215e400d8b59000e014c009401b888a0e6c072804100360f2a009c4450af20adc009813b01d610a40494013856e15e45ac8013003a0b7400d8de90082007c03581aa803b0adc22282a1176603ac07b8dd1026a0f2c01b80d5085e15041b540198032000c10180250af200745ac80530b76010200ec0190006080c01282b7003a00a609d84290b76367a00ec203004a000c2bc801904ce0adc720801d01d637bc45f401d8b7600661018025000618242228579056e03ac5ac80f700ee08b472082dd0031006e16e83bb0459006605383ca802f015c02940078af20adc22c840b02120104000805301662c9a001c0110406009404f807300aa000c0f1800704ba11340e6801908be1a1c2fb826b1072005c42a40078006151c29f85510406009402a8b59013e01fc15b8077000e0be435a813b03c203745fd4007840600945ac807f00ee000c2a3853f0a9a154402a809f056e001c00d801d0b7a026c0af82ef045a04941b7401d814a2d6422482a10aee15cc3448d3302be119405a80288037029419d833d0d160b7417281e1003a37a4037857306020142003cb5900ee029402a809f054216b4208801b000e016c19b81051c76048a02dc2b705ba0b946f481e11ba2351c0be40038542080c012807f000613bc27485b90a7616ac0ea873e8007080c0128055013e2d6404585bb0b5e169c02d8203004a027c03980190005016e15b807d05f201d4349838f0276035c03081db0852016c2af80448007080c012805516b21124150807f0196025406480e1015a03640638513000601ec2a940e1918a04a459240c9871e0322065c2a1025e25d40708052819320ec00b88628117080c012805501922d6403f8077013e0adc00c808a81932d6403f80770892027c15b807d05f2377c065838f02760a2c0ed842b019214d41b8408b814a2d64071815d01920a2c0fd808b03ba075c06b852d008a383c34581210aee10442de40e3871e14f420881dd12ea037614580c880f70adc05580ad03a601ea02ac1f7056e0a841268ce900a901de15080ab015a01bc03b40d9815602b40af80c6806f02545ac81ef0c9600dc29c80b481af14bc0ab40d5856e0a845ac8e4b01ee2f44029812301aa0782065c06106ea2dbc685801c816b0494064801d1c52022a059c3450165028e1758c3c813f0adc13d8b5900a60294059409b88f211dc2cc4093934608b2043c1df1675021621e84391355012e21e8439121100960258025102d020e1c78409038d01e61c5892080ef022c724405b89e237b2025c0250095015e09889a48097215411a884a8083269407280d71a3900960128821111608d443a40278716366a012c05700b600441a58297087a00943a388dd0556010403284050cfa074401389c116e230440f585850afe13dc123819c808310f4057888d00ee0e2c46b402580220d2c21e802500e60194202867d1822012c0ce85610922010403c82ab104501e62268297087a31b45f781eb13822dc439885850afe13dc0cc405780b60aa4008834b087a07a46e08195034e18d431b863d0db2185432d806500ae01cc012826080b72d8402d881500220d2c21e81e91b8206540d386350c6e18f436c86150cb6015c016895080b7016c1538297087a098c0ad8d63034618d431e84fd09221b6432d8065015e01e422886751806065c230851b097613dc2aa838500d215bc27a86b30e9a051203cc02d120d01a60f8855280b70a9c21e801104c6056c1a58d63034618d431b863d0db2185432d8057087a056c31e865b005a21da02bc491052e10f422885dd180611840cb85230a3e15542b786b30d6e05143518141027e04f4680897b03ca02d40cd404b887a1cea023c1eb17c5005e2028451055e162402584151381004600b8011008e10f44d340118022005c023843d133e10143f784150826259c02b892d0c12252c025c61d01ea012a02bc011002e267c20280d10c7a196c02b8462808f005c0088069008e26844d38065052e19f43438c110bee067470a8561129a0ad402d82a104ce07dc0208bfd01ba08a445d808300f2090c47f405b802e269c14b8e15129a24bc132816504d603ec02681eb1175011e03480170022011c039840500ca050c33e86870b1230442fb886d028615f41558451002e0a5c0e8819d037e158412e883d05420ad40fb8d2500822ff406e822900b6020c0c48dc103d6224a023c2ab002e011c03286870bee0344496829701de0af2034c017109101360f782b50546060c0264041853e0ad413381f717fa037411481871c06020c020809280cb11340a7404f85520592017c0ed009e09ac23d81eb1151005e00b801100e60e34202844d005e019201fc26b03d6204200bc017002201cc017803f00d207e41c68d9b0d0e17dc41b81cf108901a6039838d1b36)))) (q (q (ReplayFast.packedGroup 5 0x6e05c8b8a803300044284011816e02ec0618b28801f07ac2828091007a30c2003c001011d001600088408007060c14f8043041206ba000c0010006004400381c9000a003c00c801500f2249c074889a8033003c0028011000e072400080030036101c44f8931003207ac1c5802a803700140078011000e07240008003003207440f587fe803324dc450893308720202007c0010006209a002c001000620da000c011000e00641328005004a000422882ab01a218d431b863d0db2304432d8c010afa003c21e80cd1c220194200856100e61cf41cb8101006a3472007c00f002200141c58050801f0064000845101a218d436c8c010afa18f432d8007002200940028d9b08c601cc200839708b23314036803b006a028a000c0070022009400281c90032007c21e802700e60e5c22c8015081600046af8b2700360d0c31b8071182201b40078e10804f10f413280650d0e17dc01f401f8022001c00281c90032099446889b703d6113c014826a800b001c00881c900320a4c13281bb000a114415580d10cea18d431b863d0db2304432d8c01032e12ec00f843d1ac6384410884f7092215943e0808c803f004400380190392001422880d10c7a196c0cb89ab039a00b2002c265004e0014463801f1359009e4db844f137623440238196804b02ac052401f83d62f8c108401b800600ba00cc8530022006400a8846803300144264007800e08e4228802501a218f432d81970022006c00c801511ee084447a40198036012c0168900800f001c00d802511e6241c1328911087a02bc016801917c5001e00d8025089a101401b800704ca0aac06880cd0c7a009c4824007880a00dc00380110036005447440078036009400f804b0526001a01bc011003600944798907052609941c58d9b0cfa1a1c31085f702ca09ac13981e3003208f40a6876e803700dc11a801105621144012804100361004202807308b2011406881e90c6a1b642ed857d00da00540008985164e06541a2800f8ac2003a00dc041006e009411a801108a2013c00d8051802a2612027c2350022011600a895a808300dc11a8011056211440128041080a101c057896b130213d41498265071e02144d586750152146c27e8068808300dc11a8451004a021422f867b0d0e1b642fb864d01a2055201bc025008a0a6c21e8011009e01440398037008200544c34037887a00444b882110cfa00dc4af4051809e00940228011089a101400d801512bd013e01280450536001421e8973008226b2022c045002200944be89b7009e113c014c63d0cb6005401440278cb6009a022c02500b225f44dd82a901cd010622782a903d2) (q (ReplayFast.packedGroup 4 0x15a010c0bb018200a40188021172e08845bc402181820cc4194831d0066013c5b98b7516f61a4c02e8375091a008401c8b6916c6008c34b8c390c0e1a7406f811c80670c741948331017608846838b9117262e640248125096e12345c280331a42138a018c0c3070a00a40f1801f16a20494598804b064e0c3c1b1836916a62d3459e8b550062008c62780b08097030c1c281e3003e04945988b4b006601645a9804b091a1a2c5a084b909c630dc34b834f1872181c5aa869d035a037c0a88b3c80b3078c1c2801f0022120401f8025000e0adc0c185eb025630a429981b080ab001c13440538262006a028c2b71c8204ea001c01f000609a2008c1e30021010e0f182b71bbe0046003800104d20042009c2850025006e02180548023004405b801b1685007e00f80511641010e029804280af2e140868b8680ab010c102810d02222cc2029c10b0226043c59a4051818602f45bb404f817603045ae404b866e00a2023c01904ca00f2012c025003101160f78c3e8087010c043811b02322cba021cb371772045c5cf40418056009c125803a80030004062403f8002371a01ec001106500ee000881e806f000440640358002221a017c001111100b6000887a8057000443540298002217a013c00110e500960008dda803f2d0c5ef80bf16d9) (ReplayFast.packedGroup 3 0x9a000c025007e01340038003007e00940c1800103c604dc05682a30012003404b801d035e033c03385371851002601282a3007e000c09b80170001000e01f8025030600040f18007056e01441518b6f03ba10b41488009002614dc0d84001807e00940c1804300aa000411080110262049408a40018002009401f81e300061a4c02a801e8007060c000800b0012000c1ba82a3035d00461c280110052008401181250262103c00d40218042008e0f183850002007a010c021013a0092010c001070a078c01084010046004400f812500a5008e05d80c10046013c349803916c604340988b6680470884683805f024a))) (q (ReplayFast.packedGroup 2 0xc0138009005e0e2400580408007000c1c8400b83de2f7a001c0010032001c023800d0aa2000c15183850a7a151461280890bea02840054003871e000a006c027071e00ac00380470002006401e803b05260aa415c86350cba18a4017400b856e0112004c0370056009c6048034800700dc01a802b1bfa) (q (ReplayFast.packedGroup 1 0x400a8028800700f4016817b006900060038035005600640008047005e003c01b804d00810006000804704d2006401e8005032618dc32b802b0002) (ReplayFast.packedGroup 0 0x700020064001802e8003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21885 : (runProg 6 (evenMask 217) (s21885,get4 s21885 0) p21885).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4281 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4287 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4291 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [12, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [10] [12, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [12, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [23] [12, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [27] [12, 60] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [12, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6033 := (m.poolC false [5, 9] [12] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [12] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [12] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 43] [12] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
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
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h12 h20 h36 h56 h64 h72 h76 h80 h84 h103 h120 h124 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u127 := (R u128 (R u124 (R u120 Z3295 120) 124) 128)
  have u126 := (R u128 (R u124 (R u120 Z3301 120) 124) 128)
  have u112 := (R u128 (R u124 (R u120 Z3307 120) 124) 128)
  have u96 := (R u128 (R u124 (R u120 Z3308 120) 124) 128)
  have u79 := (R (R (R u80 (R (R Z828 u72 72) u76 76) 80) u96 96) u112 112)
  have u78 := (R (R (R u80 (R (R Z829 u72 72) u76 76) 80) u96 96) u112 112)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have u15 := (R u79 Z724 79)
  have good : Claims4 f s21885 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5315 u20 20) u84 84),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1304,Z6020,Z1304,Z1304⟩,⟨Z2242,Z7810,Z2242,Z2242⟩,Z3422⟩,⟨⟨(R u1 Z195 1),(R (R (R Z5403 u20 20) u84 84) u112 112),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1486 93),Z6371,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u113 Z2513 113),Z3761⟩,⟨⟨(R u79 Z556 79),(R Z5559 u103 103),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1801,Z6632,Z1801,Z1801⟩,Z2743,(R (R (R Z4271 u20 20) u84 84) u96 96)⟩,⟨⟨(R u29 Z1057 29),(R (R Z5761 u36 36) u103 103),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1999,Z7017,Z1999,Z1999⟩,Z3012,(R (R Z4524 u96 96) u103 103)⟩⟩,⟨⟨⟨Z35,(R (R (R Z5338 u20 20) u84 84) u126 126),Z35,Z35⟩,⟨Z1349,Z6084,Z1349,Z1349⟩,(R u109 Z2313 109),Z3564⟩,⟨⟨Z300,(R Z5441 u126 126),Z300,Z300⟩,⟨(R u93 (R u78 Z1532 78) 93),Z6436,(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,(R u113 Z2552 113),Z3811⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z5609 u36 36) u103 103),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨Z1855,Z6720,Z1855,Z1855⟩,Z2804,(R (R (R Z4295 u20 20) u84 84) u112 112)⟩,⟨⟨Z1127,(R Z5806 u127 127),Z1127,Z1127⟩,⟨Z2136,Z7180,Z2136,Z2136⟩,(R u124 Z3082 124),(R Z4564 u36 36)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z5358 u20 20) u84 84) u112 112),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1383,Z6184,Z1383,Z1383⟩,(R u45 Z2335 45),Z3620⟩,⟨⟨(R u8 Z369 8),(R (R Z5486 u103 103) u126 126),(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R (R Z1631 u16 16) u64 64),Z6508,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,(R u49 Z2589 49),Z3854⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5656 u96 96),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u45 Z1873 45),Z6807,(R u45 Z1873 45),(R u45 Z1873 45)⟩,(R u120 Z2876 120),(R Z4363 u126 126)⟩,⟨⟨Z1158,(R (R (R Z5868 u112 112) u126 126) u127 127),Z1158,Z1158⟩,⟨Z2182,Z7514,Z2182,Z2182⟩,(R u45 (R u29 Z3115 29) 45),(R Z4621 u103 103)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R (R Z5380 u20 20) u36 36) u84 84) u126 126),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u12 Z1416 12),Z6252,(R u12 Z1416 12),(R u12 Z1416 12)⟩,(R (R Z2459 u16 16) u64 64),Z3684⟩,⟨⟨(R u78 Z491 78),Z5523,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨(R Z1736 u36 36),Z6564,(R Z1736 u36 36),(R Z1736 u36 36)⟩,(R (R (R Z2651 u20 20) u36 36) u56 56),Z3884⟩,⟨⟨(R Z933 u84 84),(R (R Z5717 u96 96) u103 103),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1957,Z6894,Z1957,Z1957⟩,Z2946,(R Z4464 u126 126)⟩,⟨⟨Z1200,Z5964,Z1200,Z1200⟩,⟨Z2210,Z7637,Z2210,Z2210⟩,Z3318,(R Z4687 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5320 u20 20) u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1323,Z6036,Z1323,Z1323⟩,⟨Z2270,Z7846,Z2270,Z2270⟩,Z3495⟩,⟨⟨Z247,(R (R (R (R Z5411 u20 20) u84 84) u112 112) u127 127),Z247,Z247⟩,⟨(R u93 Z1492 93),Z6384,(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u49 Z2523 49),Z3765⟩,⟨⟨(R u12 Z567 12),(R Z5570 u126 126),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1815,Z6648,Z1815,Z1815⟩,(R Z2756 u56 56),(R (R (R Z4276 u20 20) u36 36) u84 84)⟩,⟨⟨(R u93 Z1082 93),(R (R Z5777 u36 36) u126 126),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u8 Z2034 8),Z7087,(R u8 Z2034 8),(R u8 Z2034 8)⟩,Z3018,(R Z4532 u96 96)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z5342 u20 20) u36 36) u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1355,Z6124,Z1355,Z1355⟩,(R u109 Z2318 109),Z3575⟩,⟨⟨(R u8 Z310 8),(R Z5453 u127 127),(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R u29 Z1555 29),Z6456,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2556 113),Z3820⟩,⟨⟨(R u80 (R u78 Z710 78) 80),(R Z5617 u103 103),(R u80 (R u78 Z710 78) 80),(R u80 (R u78 Z710 78) 80)⟩,⟨Z1859,Z6737,Z1859,Z1859⟩,(R Z2809 u56 56),(R (R (R Z4308 u20 20) u84 84) u126 126)⟩,⟨⟨Z1134,(R Z5817 u103 103),Z1134,Z1134⟩,⟨Z2151,Z7230,Z2151,Z2151⟩,(R u124 Z3088 124),(R (R Z4583 u36 36) u126 126)⟩⟩,⟨⟨⟨Z88,(R (R (R Z5364 u20 20) u84 84) u96 96),Z88,Z88⟩,⟨Z1391,Z6200,Z1391,Z1391⟩,(R u109 (R u78 Z2364 78) 109),Z3639⟩,⟨⟨(R (R u8 Z378 8) u16 16),(R Z5494 u112 112),(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6524,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2603 113),Z3866⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5673,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1920 u103 103),Z6827,(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R u120 Z2882 120),Z4373⟩,⟨⟨Z1175,Z5890,Z1175,Z1175⟩,⟨Z2186,Z7540,Z2186,Z2186⟩,Z3175,(R (R Z4630 u103 103) u112 112)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5384 u20 20) u84 84),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R (R Z1460 u76 76) u84 84) u96 96),Z6268,(R (R (R Z1460 u76 76) u84 84) u96 96),(R (R (R Z1460 u76 76) u84 84) u96 96)⟩,(R u49 Z2492 49),Z3719⟩,⟨⟨(R u78 Z503 78),(R (R Z5532 u36 36) u96 96),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1755,Z6580,Z1755,Z1755⟩,(R u124 (R u120 Z2659 120) 124),(R (R Z4253 u20 20) u84 84)⟩,⟨⟨(R Z960 u20 20),(R (R Z5724 u96 96) u127 127),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1969,Z6948,Z1969,Z1969⟩,Z2963,(R Z4475 u36 36)⟩,⟨⟨(R u8 Z1209 8),Z5984,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2220,Z7667,Z2220,Z2220⟩,Z3326,(R Z4692 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z5326 u20 20) u84 84) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1330,Z6060,Z1330,Z1330⟩,(R (R Z2290 u76 76) u112 112),Z3505⟩,⟨⟨(R u8 Z263 8),(R Z5420 u96 96),(R u8 Z263 8),(R u8 Z263 8)⟩,⟨(R u93 (R Z1499 u77 77) 93),Z6404,(R u93 (R Z1499 u77 77) 93),(R u93 (R Z1499 u77 77) 93)⟩,(R u49 Z2527 49),Z3773⟩,⟨⟨(R u12 Z574 12),(R (R Z5586 u126 126) u127 127),(R u12 Z574 12),(R u12 Z574 12)⟩,⟨Z1847,Z6668,Z1847,Z1847⟩,Z2770,(R (R (R Z4281 u20 20) u84 84) u103 103)⟩,⟨⟨Z1101,(R Z5790 u103 103),Z1101,Z1101⟩,⟨(R (R (R Z2078 u72 72) u103 103) u112 112),Z7118,(R (R (R Z2078 u72 72) u103 103) u112 112),(R (R (R Z2078 u72 72) u103 103) u112 112)⟩,(R u124 Z3029 124),(R (R Z4548 u96 96) u126 126)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5346 u20 20) u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1359,Z6140,Z1359,Z1359⟩,(R u109 Z2323 109),Z3595⟩,⟨⟨(R u8 Z354 8),(R Z5464 u36 36),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u29 Z1568 29),Z6472,(R u29 Z1568 29),(R u29 Z1568 29)⟩,Z2575,Z3830⟩,⟨⟨(R u80 (R u79 Z755 79) 80),(R Z5625 u103 103),(R u80 (R u79 Z755 79) 80),(R u80 (R u79 Z755 79) 80)⟩,⟨Z1864,Z6753,Z1864,Z1864⟩,(R (R Z2839 u103 103) u127 127),Z4313⟩,⟨⟨Z1143,(R (R Z5826 u103 103) u126 126),Z1143,Z1143⟩,⟨Z2157,Z7312,Z2157,Z2157⟩,(R u124 Z3092 124),(R Z4591 u103 103)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R (R (R Z5368 u20 20) u84 84) u96 96) u112 112),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1406,Z6212,Z1406,Z1406⟩,(R u45 Z2385 45),Z3649⟩,⟨⟨(R u65 Z434 65),(R (R Z5508 u126 126) u127 127),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6540,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2613 113),Z3876⟩,⟨⟨(R Z907 u20 20),(R (R Z5686 u103 103) u127 127),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1937,Z6832,Z1937,Z1937⟩,(R u128 (R u120 Z2886 120) 128),(R Z4418 u127 127)⟩,⟨⟨Z1184,Z5914,Z1184,Z1184⟩,⟨Z2191,Z7544,Z2191,Z2191⟩,(R Z3182 u64 64),(R (R Z4647 u103 103) u127 127)⟩⟩,⟨⟨⟨Z139,(R (R (R Z5390 u20 20) u84 84) u103 103),Z139,Z139⟩,⟨(R u29 Z1472 29),Z6284,(R u29 Z1472 29),(R u29 Z1472 29)⟩,(R u49 Z2500 49),Z3735⟩,⟨⟨(R u12 Z515 12),(R (R Z5540 u96 96) u126 126),(R u12 Z515 12),(R u12 Z515 12)⟩,⟨Z1763,Z6596,Z1763,Z1763⟩,(R u120 Z2666 120),(R (R Z4260 u20 20) u84 84)⟩,⟨⟨Z981,(R (R (R Z5731 u96 96) u103 103) u127 127),Z981,Z981⟩,⟨Z1974,Z6975,Z1974,Z1974⟩,(R u124 Z2975 124),(R Z4507 u126 126)⟩,⟨⟨(R (R (R Z1248 u72 72) u84 84) u96 96),Z5993,(R (R (R Z1248 u72 72) u84 84) u96 96),(R (R (R Z1248 u72 72) u84 84) u96 96)⟩,⟨Z2229,Z7725,Z2229,Z2229⟩,Z3333,(R (R Z4706 u112 112) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z5330 u20 20) u36 36) u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1344,Z6072,Z1344,Z1344⟩,(R u45 Z2301 45),Z3533⟩,⟨⟨(R u78 Z291 78),(R Z5430 u127 127),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u29 Z1505 29),Z6420,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u49 Z2531 49),Z3795⟩,⟨⟨(R u12 Z581 12),(R Z5597 u127 127),(R u12 Z581 12),(R u12 Z581 12)⟩,⟨Z1851,Z6692,Z1851,Z1851⟩,(R Z2785 u126 126),(R (R Z4291 u20 20) u84 84)⟩,⟨⟨Z1114,(R Z5797 u112 112),Z1114,Z1114⟩,⟨(R u109 Z2115 109),Z7122,(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R Z3051 u127 127),(R Z4554 u36 36)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z5352 u20 20) u84 84) u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1370,Z6156,Z1370,Z1370⟩,(R u45 Z2330 45),Z3616⟩,⟨⟨(R u8 Z360 8),(R Z5479 u126 126),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R Z1627 u16 16),Z6488,(R Z1627 u16 16),(R Z1627 u16 16)⟩,(R u49 Z2579 49),Z3848⟩,⟨⟨(R u80 (R u79 Z759 79) 80),(R Z5637 u127 127),(R u80 (R u79 Z759 79) 80),(R u80 (R u79 Z759 79) 80)⟩,⟨Z1868,Z6771,Z1868,Z1868⟩,(R u120 Z2870 120),(R Z4349 u112 112)⟩,⟨⟨Z1147,(R Z5841 u126 126),Z1147,Z1147⟩,⟨Z2176,Z7346,Z2176,Z2176⟩,(R u128 (R u124 Z3096 124) 128),(R Z4615 u126 126)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R (R Z5374 u20 20) u36 36) u84 84) u103 103),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1410,Z6228,Z1410,Z1410⟩,(R u109 (R u79 Z2421 79) 109),Z3675⟩,⟨⟨(R Z455 u77 77),Z5514,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1730,Z6548,Z1730,Z1730⟩,(R u113 Z2617 113),Z3880⟩,⟨⟨Z929,(R (R Z5707 u126 126) u127 127),Z929,Z929⟩,⟨Z1945,Z6876,Z1945,Z1945⟩,(R u113 Z2928 113),Z4435⟩,⟨⟨Z1196,Z5942,Z1196,Z1196⟩,⟨Z2199,Z7625,Z2199,Z2199⟩,(R Z3232 u64 64),(R Z4668 u126 126)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R (R Z5397 u20 20) u84 84),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R u29 Z1476 29),Z6360,(R u29 Z1476 29),(R u29 Z1476 29)⟩,(R u113 Z2508 113),Z3756⟩,⟨⟨(R u79 Z550 79),(R Z5551 u103 103),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1788 u36 36),Z6612,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u113 Z2719 113),(R (R Z4266 u20 20) u84 84)⟩,⟨⟨(R Z986 u84 84),(R (R Z5742 u96 96) u127 127),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1984,Z6985,Z1984,Z1984⟩,(R u124 Z2988 124),(R (R Z4516 u36 36) u96 96)⟩,⟨⟨(R u93 Z1286 93),Z6004,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2238,Z7749,Z2238,Z2238⟩,Z3393,(R (R Z4731 u126 126) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z5316 u20 20) u84 84) u96 96),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1307,Z6024,Z1307,Z1307⟩,⟨(R u12 Z2246 12),Z7825,(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z3434⟩,⟨⟨(R u65 Z221 65),(R (R (R Z5406 u20 20) u84 84) u126 126),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1488 93),Z6372,(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u113 Z2520 113),Z3762⟩,⟨⟨(R u79 Z557 79),(R Z5560 u103 103),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1811,Z6636,Z1811,Z1811⟩,Z2751,(R (R (R Z4272 u20 20) u84 84) u96 96)⟩,⟨⟨(R u93 Z1070 93),(R (R Z5762 u36 36) u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2001,Z7029,Z2001,Z2001⟩,Z3015,(R Z4527 u96 96)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z5339 u20 20) u84 84) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1350,Z6088,Z1350,Z1350⟩,(R u109 Z2314 109),Z3566⟩,⟨⟨(R u8 Z303 8),(R Z5442 u127 127),(R u8 Z303 8),(R u8 Z303 8)⟩,⟨(R u93 (R u78 Z1534 78) 93),Z6440,(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,(R u113 Z2553 113),Z3813⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z5610 u36 36),(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨Z1856,Z6723,Z1856,Z1856⟩,Z2805,(R (R (R Z4296 u20 20) u84 84) u112 112)⟩,⟨⟨Z1128,(R (R Z5809 u112 112) u126 126),Z1128,Z1128⟩,⟨Z2144,Z7181,Z2144,Z2144⟩,(R u128 (R u124 Z3083 124) 128),(R Z4567 u36 36)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z5361 u20 20) u84 84) u126 126),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1384,Z6188,Z1384,Z1384⟩,(R u45 Z2337 45),Z3632⟩,⟨⟨(R u8 Z372 8),(R (R Z5487 u103 103) u127 127),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R (R Z1632 u16 16) u64 64),Z6512,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,(R u49 Z2590 49),Z3855⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5658 u96 96) u112 112),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u109 Z1905 109),Z6818,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u128 (R u120 Z2877 120) 128),(R Z4365 u127 127)⟩,⟨⟨Z1167,Z5874,Z1167,Z1167⟩,⟨Z2183,Z7523,Z2183,Z2183⟩,(R u45 (R u29 Z3121 29) 45),(R Z4622 u103 103)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R (R Z5381 u20 20) u36 36) u84 84) u127 127),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u12 Z1419 12),Z6256,(R u12 Z1419 12),(R u12 Z1419 12)⟩,(R (R Z2460 u16 16) u64 64),Z3708⟩,⟨⟨(R u78 Z492 78),(R Z5524 u103 103),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1749,Z6572,Z1749,Z1749⟩,(R (R (R Z2652 u20 20) u36 36) u60 60),Z3885⟩,⟨⟨Z936,(R Z5718 u96 96),Z936,Z936⟩,⟨Z1961,Z6906,Z1961,Z1961⟩,Z2952,(R Z4466 u127 127)⟩,⟨⟨Z1201,Z5968,Z1201,Z1201⟩,⟨Z2211,Z7638,Z2211,Z2211⟩,Z3319,(R Z4688 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5321 u20 20) u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1327,Z6048,Z1327,Z1327⟩,(R u124 Z2271 124),Z3496⟩,⟨⟨(R u8 Z250 8),(R (R (R (R Z5417 u20 20) u84 84) u126 126) u127 127),(R u8 Z250 8),(R u8 Z250 8)⟩,⟨(R u93 Z1493 93),Z6388,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u49 Z2524 49),Z3767⟩,⟨⟨(R u12 Z568 12),(R Z5571 u127 127),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R Z1817 u103 103),Z6656,(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R Z2757 u56 56),(R (R Z4277 u20 20) u84 84)⟩,⟨⟨(R u93 Z1083 93),(R (R (R Z5781 u36 36) u112 112) u126 126),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u8 Z2039 8),Z7107,(R u8 Z2039 8),(R u8 Z2039 8)⟩,(R Z3021 u60 60),(R (R Z4534 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5343 u20 20) u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1356,Z6128,Z1356,Z1356⟩,(R u109 Z2319 109),Z3589⟩,⟨⟨(R u79 Z340 79),(R (R Z5456 u96 96) u103 103),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u29 Z1557 29),Z6460,(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u113 Z2557 113),Z3821⟩,⟨⟨(R u80 (R u78 Z711 78) 80),Z5618,(R u80 (R u78 Z711 78) 80),(R u80 (R u78 Z711 78) 80)⟩,⟨Z1860,Z6740,Z1860,Z1860⟩,(R Z2810 u56 56),(R (R (R Z4309 u20 20) u84 84) u127 127)⟩,⟨⟨Z1139,(R (R Z5821 u103 103) u126 126),Z1139,Z1139⟩,⟨Z2152,Z7240,Z2152,Z2152⟩,(R u128 (R u124 Z3089 124) 128),(R (R Z4584 u36 36) u126 126)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R (R Z5365 u20 20) u84 84) u96 96) u103 103),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1394,Z6204,Z1394,Z1394⟩,Z2382,Z3641⟩,⟨⟨(R (R u8 Z379 8) u16 16),(R Z5497 u126 126),(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6528,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2604 113),Z3868⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5678 u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1924,Z6829,Z1924,Z1924⟩,(R u128 (R u120 Z2883 120) 128),(R Z4380 u96 96)⟩,⟨⟨Z1179,Z5902,Z1179,Z1179⟩,⟨Z2187,Z7541,Z2187,Z2187⟩,Z3176,(R (R Z4632 u103 103) u112 112)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R Z5385 u20 20) u84 84) u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u29 Z1468 29),Z6272,(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u49 Z2493 49),Z3722⟩,⟨⟨(R u78 Z504 78),(R Z5533 u96 96),(R u78 Z504 78),(R u78 Z504 78)⟩,⟨Z1756,Z6584,Z1756,Z1756⟩,(R u120 Z2660 120),(R (R Z4254 u20 20) u84 84)⟩,⟨⟨Z962,(R (R Z5725 u96 96) u103 103),Z962,Z962⟩,⟨Z1971,Z6951,Z1971,Z1971⟩,Z2964,Z4479⟩,⟨⟨(R u8 Z1215 8),Z5988,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2223,Z7668,Z2223,Z2223⟩,Z3327,(R (R Z4701 u112 112) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5327 u20 20) u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1336,Z6061,Z1336,Z1336⟩,(R u45 Z2297 45),Z3506⟩,⟨⟨(R u78 Z281 78),Z5422,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R u29 Z1501 29),Z6408,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u49 Z2528 49),Z3774⟩,⟨⟨(R u12 Z575 12),(R Z5587 u96 96),(R u12 Z575 12),(R u12 Z575 12)⟩,⟨Z1848,Z6676,Z1848,Z1848⟩,(R u120 Z2772 120),(R (R (R Z4282 u20 20) u84 84) u103 103)⟩,⟨⟨Z1107,(R (R Z5791 u103 103) u112 112),Z1107,Z1107⟩,⟨(R u45 Z2084 45),Z7119,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u124 Z3033 124),(R (R Z4550 u96 96) u127 127)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z5347 u20 20) u84 84) u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1360,Z6144,Z1360,Z1360⟩,(R u109 Z2325 109),Z3613⟩,⟨⟨(R u8 Z356 8),(R (R Z5465 u36 36) u103 103),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u93 Z1590 93),Z6476,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u49 Z2576 49),Z3842⟩,⟨⟨(R u80 (R u79 Z756 79) 80),(R (R Z5630 u103 103) u126 126),(R u80 (R u79 Z756 79) 80),(R u80 (R u79 Z756 79) 80)⟩,⟨Z1865,Z6756,Z1865,Z1865⟩,(R u120 Z2867 120),(R Z4328 u96 96)⟩,⟨⟨Z1144,(R (R Z5827 u103 103) u127 127),Z1144,Z1144⟩,⟨Z2158,Z7332,Z2158,Z2158⟩,(R u124 Z3093 124),(R Z4592 u103 103)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R (R Z5371 u20 20) u84 84) u96 96) u126 126),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1407,Z6216,Z1407,Z1407⟩,(R u45 Z2393 45),Z3651⟩,⟨⟨(R u65 Z440 65),(R Z5510 u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6541,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2614 113),Z3877⟩,⟨⟨Z926,(R Z5692 u127 127),Z926,Z926⟩,⟨Z1940,Z6833,Z1940,Z1940⟩,(R u120 Z2889 120),(R Z4419 u127 127)⟩,⟨⟨Z1190,Z5922,Z1190,Z1190⟩,⟨Z2194,Z7559,Z2194,Z2194⟩,Z3183,(R (R Z4648 u103 103) u127 127)⟩⟩,⟨⟨⟨Z141,(R (R (R (R Z5392 u20 20) u84 84) u103 103) u112 112),Z141,Z141⟩,⟨(R u29 Z1473 29),Z6288,(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u49 Z2502 49),Z3737⟩,⟨⟨(R u12 Z516 12),(R (R Z5541 u96 96) u127 127),(R u12 Z516 12),(R u12 Z516 12)⟩,⟨Z1765,Z6601,Z1765,Z1765⟩,(R u124 Z2668 124),(R (R Z4262 u20 20) u84 84)⟩,⟨⟨(R Z983 u84 84),(R (R Z5737 u96 96) u127 127),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1975,Z6982,Z1975,Z1975⟩,(R u124 Z2976 124),(R Z4511 u127 127)⟩,⟨⟨Z1254,Z5996,Z1254,Z1254⟩,⟨Z2235,Z7734,Z2235,Z2235⟩,Z3335,(R (R Z4707 u112 112) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5331 u20 20) u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1345,Z6073,Z1345,Z1345⟩,(R u45 Z2302 45),Z3536⟩,⟨⟨Z292,(R Z5433 u36 36),Z292,Z292⟩,⟨(R u29 Z1507 29),Z6424,(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u49 Z2532 49),Z3799⟩,⟨⟨(R u12 Z585 12),(R Z5599 u96 96),(R u12 Z585 12),(R u12 Z585 12)⟩,⟨Z1852,Z6696,Z1852,Z1852⟩,Z2787,(R (R Z4292 u20 20) u84 84)⟩,⟨⟨Z1116,(R Z5800 u126 126),Z1116,Z1116⟩,⟨(R u109 Z2116 109),Z7145,(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u128 (R u124 Z3079 124) 128),(R Z4556 u36 36)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z5353 u20 20) u36 36) u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1380,Z6160,Z1380,Z1380⟩,(R u45 Z2331 45),Z3617⟩,⟨⟨(R u8 Z363 8),(R Z5480 u127 127),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R Z1628 u64 64),Z6496,(R Z1628 u64 64),(R Z1628 u64 64)⟩,(R u49 Z2586 49),Z3850⟩,⟨⟨(R u79 (R Z776 u77 77) 79),(R Z5641 u126 126),(R u79 (R Z776 u77 77) 79),(R u79 (R Z776 u77 77) 79)⟩,⟨Z1869,Z6772,Z1869,Z1869⟩,(R u128 (R u120 Z2871 120) 128),(R Z4350 u112 112)⟩,⟨⟨Z1148,(R (R Z5852 u126 126) u127 127),Z1148,Z1148⟩,⟨Z2177,Z7390,Z2177,Z2177⟩,(R u128 (R u124 Z3097 124) 128),(R Z4616 u126 126)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z5375 u20 20) u36 36) u84 84),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1411,Z6240,Z1411,Z1411⟩,(R Z2456 u64 64),Z3677⟩,⟨⟨Z459,(R Z5519 u126 126),Z459,Z459⟩,⟨(R Z1733 u36 36),Z6552,(R Z1733 u36 36),(R Z1733 u36 36)⟩,Z2628,Z3881⟩,⟨⟨(R Z930 u84 84),(R (R (R Z5709 u36 36) u96 96) u103 103),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1946,Z6889,Z1946,Z1946⟩,(R u113 Z2933 113),(R Z4440 u103 103)⟩,⟨⟨Z1197,Z5946,Z1197,Z1197⟩,⟨Z2203,Z7633,Z2203,Z2203⟩,(R Z3234 u64 64),(R Z4670 u127 127)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R (R Z5398 u20 20) u84 84) u112 112),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u29 Z1483 29),Z6364,(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u113 Z2509 113),Z3758⟩,⟨⟨(R u79 Z551 79),Z5552,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1789 u36 36),Z6616,(R Z1789 u36 36),(R Z1789 u36 36)⟩,Z2731,(R (R Z4268 u20 20) u84 84)⟩,⟨⟨Z988,(R (R (R Z5745 u96 96) u112 112) u126 126),Z988,Z988⟩,⟨Z1987,Z6986,Z1987,Z1987⟩,(R Z2997 u126 126),(R Z4519 u96 96)⟩,⟨⟨(R u93 Z1287 93),Z6008,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2239,Z7761,Z2239,Z2239⟩,Z3395,(R (R Z4732 u126 126) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z5317 u20 20) u36 36) u84 84),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1321,Z6032,Z1321,Z1321⟩,⟨(R u12 Z2249 12),Z7835,(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3488⟩,⟨⟨(R u65 Z233 65),(R (R (R Z5407 u20 20) u84 84) u127 127),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u93 Z1489 93),Z6376,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u113 Z2521 113),Z3763⟩,⟨⟨Z558,(R (R Z5564 u103 103) u126 126),Z558,Z558⟩,⟨(R Z1813 u103 103),Z6640,(R Z1813 u103 103),(R Z1813 u103 103)⟩,Z2754,(R (R (R Z4273 u20 20) u36 36) u84 84)⟩,⟨⟨(R u93 Z1076 93),(R (R (R Z5766 u36 36) u103 103) u126 126),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2030,Z7042,Z2030,Z2030⟩,Z3016,(R Z4528 u96 96)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5340 u20 20) u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1353,Z6092,Z1353,Z1353⟩,(R u109 Z2315 109),Z3572⟩,⟨⟨(R u8 Z304 8),Z5445,(R u8 Z304 8),(R u8 Z304 8)⟩,⟨Z1553,Z6444,Z1553,Z1553⟩,(R u113 Z2554 113),Z3816⟩,⟨⟨(R u80 (R u78 Z708 78) 80),(R Z5611 u36 36),(R u80 (R u78 Z708 78) 80),(R u80 (R u78 Z708 78) 80)⟩,⟨Z1857,Z6724,Z1857,Z1857⟩,Z2807,(R (R (R Z4305 u20 20) u84 84) u126 126)⟩,⟨⟨Z1132,(R (R Z5810 u112 112) u127 127),Z1132,Z1132⟩,⟨Z2145,Z7207,Z2145,Z2145⟩,(R u128 (R u124 Z3084 124) 128),(R Z4568 u36 36)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5362 u20 20) u84 84) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1385,Z6192,Z1385,Z1385⟩,(R u109 Z2360 109),Z3633⟩,⟨⟨(R (R u8 Z374 8) u16 16),(R Z5489 u112 112),(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨Z1659,Z6516,Z1659,Z1659⟩,(R u49 Z2591 49),Z3857⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5661 u96 96) u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u109 Z1906 109),Z6821,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u128 (R u120 Z2880 120) 128),(R Z4367 u127 127)⟩,⟨⟨Z1169,Z5878,Z1169,Z1169⟩,⟨Z2184,Z7531,Z2184,Z2184⟩,(R u109 (R u93 Z3150 93) 109),(R Z4623 u103 103)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R Z5382 u20 20) u84 84) u103 103),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u12 Z1425 12),Z6260,(R u12 Z1425 12),(R u12 Z1425 12)⟩,(R (R Z2461 u16 16) u64 64),Z3710⟩,⟨⟨Z495,(R Z5530 u126 126),Z495,Z495⟩,⟨Z1750,Z6573,Z1750,Z1750⟩,(R (R (R (R Z2653 u20 20) u36 36) u56 56) u60 60),Z3886⟩,⟨⟨(R Z958 u20 20),(R (R Z5720 u96 96) u112 112),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1962,Z6910,Z1962,Z1962⟩,Z2953,(R Z4467 u127 127)⟩,⟨⟨Z1203,Z5976,Z1203,Z1203⟩,⟨Z2212,Z7653,Z2212,Z2212⟩,Z3320,(R Z4690 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5322 u20 20) u84 84) u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1328,Z6052,Z1328,Z1328⟩,(R u124 Z2276 124),Z3498⟩,⟨⟨(R u8 Z251 8),Z5418,(R u8 Z251 8),(R u8 Z251 8)⟩,⟨(R u93 Z1495 93),Z6392,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u49 Z2525 49),Z3769⟩,⟨⟨(R u12 Z569 12),(R Z5575 u126 126),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨Z1845,Z6660,Z1845,Z1845⟩,(R u120 Z2763 120),(R (R Z4278 u20 20) u84 84)⟩,⟨⟨(R u93 Z1088 93),(R (R (R Z5788 u36 36) u126 126) u127 127),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u8 Z2045 8),Z7110,(R u8 Z2045 8),(R u8 Z2045 8)⟩,(R Z3023 u60 60),(R (R Z4536 u96 96) u112 112)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z5344 u20 20) u84 84) u103 103),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1357,Z6132,Z1357,Z1357⟩,(R u109 Z2320 109),Z3591⟩,⟨⟨(R u79 Z343 79),(R (R Z5459 u96 96) u112 112),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u29 Z1564 29),Z6464,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2558 113),Z3823⟩,⟨⟨(R u80 (R u78 Z712 78) 80),(R Z5623 u126 126),(R u80 (R u78 Z712 78) 80),(R u80 (R u78 Z712 78) 80)⟩,⟨Z1862,Z6741,Z1862,Z1862⟩,(R u120 Z2817 120),(R (R (R Z4310 u20 20) u84 84) u127 127)⟩,⟨⟨Z1140,(R (R Z5822 u103 103) u127 127),Z1140,Z1140⟩,⟨Z2154,Z7241,Z2154,Z2154⟩,(R u128 (R u124 Z3090 124) 128),(R (R Z4588 u36 36) u127 127)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z5366 u20 20) u84 84) u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1395,Z6205,Z1395,Z1395⟩,(R u45 Z2383 45),Z3642⟩,⟨⟨Z406,(R (R Z5501 u112 112) u126 126),Z406,Z406⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6533,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2605 113),Z3874⟩,⟨⟨Z883,(R Z5679 u127 127),Z883,Z883⟩,⟨Z1930,Z6830,Z1930,Z1930⟩,(R u128 (R u120 Z2884 120) 128),(R Z4381 u36 36)⟩,⟨⟨Z1180,Z5906,Z1180,Z1180⟩,⟨Z2188,Z7542,Z2188,Z2188⟩,(R Z3179 u64 64),(R (R Z4643 u103 103) u126 126)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z5388 u20 20) u84 84) u126 126),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u29 Z1470 29),Z6276,(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u49 Z2497 49),Z3724⟩,⟨⟨(R Z509 u76 76),(R (R Z5534 u96 96) u103 103),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1761,Z6588,Z1761,Z1761⟩,(R u124 Z2662 124),(R (R Z4256 u20 20) u84 84)⟩,⟨⟨Z979,(R (R (R Z5727 u96 96) u103 103) u112 112),Z979,Z979⟩,⟨Z1972,Z6971,Z1972,Z1972⟩,Z2965,(R Z4494 u112 112)⟩,⟨⟨(R (R Z1223 u20 20) u56 56),Z5989,(R (R Z1223 u20 20) u56 56),(R (R Z1223 u20 20) u56 56)⟩,⟨Z2224,Z7669,Z2224,Z2224⟩,Z3328,(R (R Z4702 u112 112) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5328 u20 20) u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1341,Z6064,Z1341,Z1341⟩,(R u45 Z2298 45),Z3528⟩,⟨⟨(R u78 Z282 78),(R Z5423 u103 103),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R u29 Z1502 29),Z6412,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u49 Z2529 49),Z3793⟩,⟨⟨(R u12 Z579 12),Z5589,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1849,Z6680,Z1849,Z1849⟩,(R u120 Z2773 120),(R (R Z4287 u20 20) u84 84)⟩,⟨⟨Z1108,(R (R Z5794 u103 103) u126 126),Z1108,Z1108⟩,⟨(R u45 Z2089 45),Z7120,(R u45 Z2089 45),(R u45 Z2089 45)⟩,(R u124 Z3034 124),(R (R Z4551 u96 96) u127 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z5350 u20 20) u84 84) u126 126),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1368,Z6148,Z1368,Z1368⟩,(R u109 (R Z2328 u77 77) 109),Z3614⟩,⟨⟨(R u8 Z357 8),(R (R Z5471 u36 36) u126 126),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u93 (R u79 Z1591 79) 93),Z6480,(R u93 (R u79 Z1591 79) 93),(R u93 (R u79 Z1591 79) 93)⟩,(R u49 Z2577 49),Z3843⟩,⟨⟨(R u80 (R u79 Z757 79) 80),(R (R Z5631 u103 103) u127 127),(R u80 (R u79 Z757 79) 80),(R u80 (R u79 Z757 79) 80)⟩,⟨Z1866,Z6757,Z1866,Z1866⟩,(R u128 (R u120 Z2868 120) 128),Z4334⟩,⟨⟨Z1145,(R (R (R Z5830 u103 103) u112 112) u126 126),Z1145,Z1145⟩,⟨Z2159,Z7341,Z2159,Z2159⟩,(R u124 Z3094 124),Z4593⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R (R Z5372 u20 20) u84 84) u96 96) u127 127),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1408,Z6220,Z1408,Z1408⟩,(R u45 Z2394 45),Z3671⟩,⟨⟨(R u65 Z446 65),Z5512,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6543,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2615 113),Z3878⟩,⟨⟨Z927,(R Z5697 u127 127),Z927,Z927⟩,⟨Z1941,Z6834,Z1941,Z1941⟩,(R u49 Z2895 49),(R Z4428 u96 96)⟩,⟨⟨Z1193,Z5926,Z1193,Z1193⟩,⟨Z2197,Z7571,Z2197,Z2197⟩,Z3228,(R Z4656 u112 112)⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R (R Z5395 u20 20) u84 84) u103 103) u126 126),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R u29 Z1474 29),Z6352,(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u49 Z2505 49),Z3738⟩,⟨⟨(R u12 Z522 12),(R (R Z5543 u36 36) u103 103),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1783,Z6604,Z1783,Z1783⟩,(R u124 (R u120 Z2671 120) 124),(R (R Z4263 u20 20) u84 84)⟩,⟨⟨(R Z984 u84 84),(R (R Z5738 u96 96) u112 112),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1976,Z6983,Z1976,Z1976⟩,(R u124 Z2986 124),(R Z4512 u127 127)⟩,⟨⟨(R u29 Z1255 29),Z6000,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2236,Z7741,Z2236,Z2236⟩,Z3337,(R (R Z4708 u112 112) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5334 u20 20) u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1347,Z6076,Z1347,Z1347⟩,(R u45 Z2303 45),Z3540⟩,⟨⟨(R u78 Z293 78),Z5434,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u29 Z1509 29),Z6428,(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u113 Z2549 113),Z3800⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R (R Z5600 u96 96) u103 103),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨Z1853,Z6713,Z1853,Z1853⟩,Z2801,(R (R (R Z4293 u20 20) u84 84) u112 112)⟩,⟨⟨Z1119,(R Z5801 u127 127),Z1119,Z1119⟩,⟨(R u109 Z2121 109),Z7165,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u124 Z3080 124),(R (R Z4558 u36 36) u103 103)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5354 u20 20) u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1381,Z6172,Z1381,Z1381⟩,(R u45 Z2332 45),Z3618⟩,⟨⟨(R u8 Z365 8),(R Z5482 u103 103),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R (R Z1629 u16 16) u64 64),Z6500,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R u49 Z2587 49),Z3852⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5642 u127 127),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1870,Z6795,Z1870,Z1870⟩,(R u128 (R u120 Z2874 120) 128),(R Z4351 u112 112)⟩,⟨⟨Z1154,(R (R Z5855 u112 112) u126 126),Z1154,Z1154⟩,⟨Z2178,Z7493,Z2178,Z2178⟩,(R u124 Z3102 124),(R Z4618 u127 127)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z5376 u20 20) u36 36) u84 84),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1413,Z6244,Z1413,Z1413⟩,(R Z2457 u16 16),Z3680⟩,⟨⟨(R u12 Z463 12),(R Z5520 u127 127),(R u12 Z463 12),(R u12 Z463 12)⟩,⟨(R Z1734 u36 36),Z6556,(R Z1734 u36 36),(R Z1734 u36 36)⟩,(R (R (R Z2649 u36 36) u56 56) u60 60),Z3882⟩,⟨⟨(R Z931 u84 84),(R (R Z5710 u36 36) u96 96),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1948,Z6890,Z1948,Z1948⟩,(R u113 Z2934 113),(R Z4449 u112 112)⟩,⟨⟨Z1198,Z5956,Z1198,Z1198⟩,⟨Z2206,Z7634,Z2206,Z2206⟩,(R Z3235 u64 64),(R Z4671 u127 127)⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z5401 u20 20) u84 84) u126 126),(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨(R u93 Z1484 93),Z6368,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u113 Z2511 113),Z3759⟩,⟨⟨Z554,(R Z5557 u126 126),Z554,Z554⟩,⟨Z1799,Z6620,Z1799,Z1799⟩,Z2734,(R (R (R Z4269 u20 20) u84 84) u96 96)⟩,⟨⟨Z1042,(R (R (R Z5752 u96 96) u126 126) u127 127),Z1042,Z1042⟩,⟨Z1996,Z6994,Z1996,Z1996⟩,Z2999,(R Z4520 u96 96)⟩,⟨⟨(R u93 Z1292 93),Z6012,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2240,Z7789,Z2240,Z2240⟩,Z3397,(R (R Z5313 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5318 u20 20) u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1322,Z6033,Z1322,Z1322⟩,⟨(R u12 Z2255 12),Z7844,(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3489⟩,⟨⟨(R Z244 u77 77),(R (R (R (R Z5410 u20 20) u84 84) u112 112) u126 126),(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u93 Z1490 93),Z6380,(R u93 Z1490 93),(R u93 Z1490 93)⟩,Z2522,Z3764⟩,⟨⟨(R Z562 u76 76),(R (R Z5565 u103 103) u127 127),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1814 u103 103),Z6644,(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R Z2755 u56 56),(R (R (R Z4275 u20 20) u36 36) u84 84)⟩,⟨⟨(R u93 Z1077 93),(R (R (R Z5767 u36 36) u103 103) u127 127),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2032,Z7057,Z2032,Z2032⟩,Z3017,(R Z4531 u96 96)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z5341 u20 20) u84 84) u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1354,Z6116,Z1354,Z1354⟩,(R u109 Z2316 109),Z3574⟩,⟨⟨(R u8 Z307 8),(R Z5449 u112 112),(R u8 Z307 8),(R u8 Z307 8)⟩,⟨(R u29 Z1554 29),Z6452,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2555 113),Z3818⟩,⟨⟨(R u80 (R u78 Z709 78) 80),(R (R Z5615 u36 36) u126 126),(R u80 (R u78 Z709 78) 80),(R u80 (R u78 Z709 78) 80)⟩,⟨Z1858,Z6736,Z1858,Z1858⟩,(R Z2808 u56 56),(R (R (R Z4306 u20 20) u84 84) u126 126)⟩,⟨⟨Z1133,(R (R Z5816 u126 126) u127 127),Z1133,Z1133⟩,⟨Z2150,Z7227,Z2150,Z2150⟩,(R u128 (R u124 Z3085 124) 128),(R (R Z4572 u36 36) u112 112)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R (R Z5363 u20 20) u36 36) u84 84) u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1388,Z6196,Z1388,Z1388⟩,(R u109 (R u78 Z2362 78) 109),Z3635⟩,⟨⟨(R (R u8 Z377 8) u16 16),(R Z5493 u127 127),(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6520,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2602 113),Z3861⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5672 u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u109 Z1917 109),Z6822,(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R u128 (R u120 Z2881 120) 128),Z4369⟩,⟨⟨Z1172,Z5886,Z1172,Z1172⟩,⟨Z2185,Z7539,Z2185,Z2185⟩,(R u109 (R u93 Z3151 93) 109),(R Z4627 u103 103)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5383 u20 20) u84 84),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u124 Z1443 124),Z6264,(R u124 Z1443 124),(R u124 Z1443 124)⟩,(R u49 Z2490 49),Z3716⟩,⟨⟨(R u78 Z502 78),(R Z5531 u127 127),(R u78 Z502 78),(R u78 Z502 78)⟩,⟨Z1753,Z6576,Z1753,Z1753⟩,(R (R (R (R Z2654 u20 20) u36 36) u56 56) u60 60),(R Z3930 u96 96)⟩,⟨⟨(R Z959 u20 20),(R (R Z5723 u96 96) u126 126),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1963,Z6921,Z1963,Z1963⟩,Z2956,(R Z4472 u96 96)⟩,⟨⟨(R u8 Z1204 8),Z5980,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z2217,Z7660,Z2217,Z2217⟩,Z3325,(R Z4691 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5325 u20 20) u84 84) u126 126),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1329,Z6056,Z1329,Z1329⟩,(R u124 Z2282 124),Z3500⟩,⟨⟨(R u8 Z260 8),Z5419,(R u8 Z260 8),(R u8 Z260 8)⟩,⟨(R u93 Z1497 93),Z6396,(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u49 Z2526 49),Z3771⟩,⟨⟨(R u12 Z573 12),(R Z5576 u127 127),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨Z1846,Z6664,Z1846,Z1846⟩,(R u120 Z2764 120),(R (R Z4280 u20 20) u84 84)⟩,⟨⟨Z1095,(R Z5789 u103 103),Z1095,Z1095⟩,⟨(R u120 Z2068 120),Z7111,(R u120 Z2068 120),(R u120 Z2068 120)⟩,(R u124 Z3028 124),(R (R Z4547 u96 96) u126 126)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5345 u20 20) u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1358,Z6136,Z1358,Z1358⟩,(R u109 Z2322 109),Z3594⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z5463 u96 96) u127 127),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u29 Z1566 29),Z6468,(R u29 Z1566 29),(R u29 Z1566 29)⟩,Z2574,Z3824⟩,⟨⟨(R u78 (R Z722 u77 77) 78),(R Z5624 u127 127),(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨Z1863,Z6748,Z1863,Z1863⟩,(R u120 Z2820 120),(R (R (R Z4312 u20 20) u84 84) u127 127)⟩,⟨⟨Z1142,(R (R Z5823 u103 103) u112 112),Z1142,Z1142⟩,⟨Z2156,Z7285,Z2156,Z2156⟩,(R u128 (R u124 Z3091 124) 128),(R Z4590 u103 103)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R Z5367 u20 20) u84 84) u96 96),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1402,Z6208,Z1402,Z1402⟩,(R u45 Z2384 45),Z3644⟩,⟨⟨(R u1 Z408 1),(R (R Z5502 u112 112) u127 127),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6536,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2612 113),Z3875⟩,⟨⟨(R Z906 u20 20),(R (R Z5685 u103 103) u126 126),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1936,Z6831,Z1936,Z1936⟩,(R u120 Z2885 120),(R Z4415 u126 126)⟩,⟨⟨Z1181,Z5910,Z1181,Z1181⟩,⟨Z2189,Z7543,Z2189,Z2189⟩,(R Z3181 u64 64),(R (R Z4646 u103 103) u127 127)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z5389 u20 20) u84 84) u127 127),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u29 Z1471 29),Z6280,(R u29 Z1471 29),(R u29 Z1471 29)⟩,(R u49 Z2499 49),Z3733⟩,⟨⟨Z512,(R Z5535 u96 96),Z512,Z512⟩,⟨Z1762,Z6592,Z1762,Z1762⟩,(R u124 (R u120 Z2665 120) 124),(R (R Z4258 u20 20) u84 84)⟩,⟨⟨Z980,(R (R (R Z5730 u96 96) u103 103) u126 126),Z980,Z980⟩,⟨Z1973,Z6974,Z1973,Z1973⟩,(R Z2970 u60 60),(R Z4496 u112 112)⟩,⟨⟨(R u120 Z1231 120),Z5992,(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨Z2225,Z7680,Z2225,Z2225⟩,Z3331,(R (R Z4704 u112 112) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z5329 u20 20) u84 84) u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1343,Z6068,Z1343,Z1343⟩,(R u45 Z2299 45),Z3531⟩,⟨⟨(R u78 Z290 78),(R Z5429 u126 126),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u29 Z1504 29),Z6416,(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u49 Z2530 49),Z3794⟩,⟨⟨(R u12 Z580 12),(R Z5596 u126 126),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨Z1850,Z6684,Z1850,Z1850⟩,(R u120 Z2776 120),(R (R Z4288 u20 20) u84 84)⟩,⟨⟨Z1111,(R (R Z5795 u103 103) u127 127),Z1111,Z1111⟩,⟨(R u109 Z2110 109),Z7121,(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u124 Z3035 124),(R (R Z4552 u96 96) u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z5351 u20 20) u84 84) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1369,Z6152,Z1369,Z1369⟩,Z2329,Z3615⟩,⟨⟨(R u8 Z359 8),(R Z5473 u103 103),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u93 (R u79 Z1593 79) 93),Z6484,(R u93 (R u79 Z1593 79) 93),(R u93 (R u79 Z1593 79) 93)⟩,(R u49 Z2578 49),Z3845⟩,⟨⟨(R u80 (R u79 Z758 79) 80),(R Z5636 u126 126),(R u80 (R u79 Z758 79) 80),(R u80 (R u79 Z758 79) 80)⟩,⟨Z1867,Z6768,Z1867,Z1867⟩,(R u120 Z2869 120),(R Z4338 u103 103)⟩,⟨⟨Z1146,(R (R (R Z5837 u103 103) u126 126) u127 127),Z1146,Z1146⟩,⟨Z2171,Z7345,Z2171,Z2171⟩,(R u128 (R u124 Z3095 124) 128),(R Z4604 u112 112)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R Z5373 u20 20) u36 36) u84 84),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1409,Z6224,Z1409,Z1409⟩,(R u45 Z2396 45),Z3672⟩,⟨⟨(R u65 Z447 65),(R Z5513 u103 103),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1712,Z6544,Z1712,Z1712⟩,(R u113 Z2616 113),Z3879⟩,⟨⟨Z928,(R (R Z5700 u112 112) u126 126),Z928,Z928⟩,⟨Z1943,Z6856,Z1943,Z1943⟩,(R u113 Z2921 113),(R Z4431 u36 36)⟩,⟨⟨Z1195,Z5938,Z1195,Z1195⟩,⟨Z2198,Z7614,Z2198,Z2198⟩,Z3229,(R Z4667 u126 126)⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R (R (R (R Z5396 u20 20) u84 84) u103 103) u127 127),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u29 Z1475 29),Z6356,(R u29 Z1475 29),(R u29 Z1475 29)⟩,(R u113 Z2506 113),Z3739⟩,⟨⟨(R Z538 u15 15),(R (R Z5549 u36 36) u126 126),(R Z538 u15 15),(R Z538 u15 15)⟩,⟨(R Z1786 u36 36),Z6608,(R Z1786 u36 36),(R Z1786 u36 36)⟩,(R u49 Z2682 49),(R (R Z4264 u20 20) u84 84)⟩,⟨⟨(R Z985 u84 84),(R (R Z5741 u96 96) u126 126),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1983,Z6984,Z1983,Z1983⟩,(R u124 Z2987 124),(R (R Z4515 u36 36) u96 96)⟩,⟨⟨(R u93 Z1281 93),Z6001,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2237,Z7748,Z2237,Z2237⟩,Z3339,(R (R Z4730 u126 126) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R (R Z5335 u20 20) u84 84) u112 112),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1348,Z6080,Z1348,Z1348⟩,(R u45 Z2312 45),Z3547⟩,⟨⟨(R Z296 u72 72),Z5436,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R u93 Z1531 93),Z6432,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2551 113),Z3810⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R (R Z5607 u96 96) u127 127),(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨Z1854,Z6719,Z1854,Z1854⟩,Z2802,(R (R (R Z4294 u20 20) u84 84) u112 112)⟩,⟨⟨Z1122,(R Z5805 u126 126),Z1122,Z1122⟩,⟨(R u109 Z2122 109),Z7177,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u124 Z3081 124),(R (R Z4559 u36 36) u103 103)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5357 u20 20) u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1382,Z6180,Z1382,Z1382⟩,(R u45 Z2334 45),Z3619⟩,⟨⟨(R u8 Z366 8),(R (R Z5483 u103 103) u112 112),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R (R Z1630 u16 16) u64 64),Z6504,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,(R u49 Z2588 49),Z3853⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5655 u96 96) u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1871,Z6798,Z1871,Z1871⟩,(R u128 (R u120 Z2875 120) 128),(R Z4352 u112 112)⟩,⟨⟨Z1155,(R (R Z5862 u126 126) u127 127),Z1155,Z1155⟩,⟨Z2180,Z7504,Z2180,Z2180⟩,Z3105,(R Z4619 u127 127)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R (R Z5377 u20 20) u36 36) u84 84) u112 112),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1414,Z6248,Z1414,Z1414⟩,(R (R Z2458 u16 16) u64 64),Z3682⟩,⟨⟨(R u12 Z475 12),(R Z5521 u96 96),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R Z1735 u36 36),Z6560,(R Z1735 u36 36),(R Z1735 u36 36)⟩,(R (R (R Z2650 u20 20) u56 56) u60 60),Z3883⟩,⟨⟨(R Z932 u84 84),(R (R (R Z5716 u36 36) u96 96) u127 127),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1951,Z6893,Z1951,Z1951⟩,Z2942,(R Z4463 u126 126)⟩,⟨⟨Z1199,Z5960,Z1199,Z1199⟩,⟨Z2209,Z7635,Z2209,Z2209⟩,Z3317,(R Z4672 u127 127)⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z5402 u20 20) u84 84) u127 127),(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨(R u93 Z1485 93),Z6369,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u113 Z2512 113),Z3760⟩,⟨⟨(R u79 Z555 79),(R Z5558 u127 127),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1800,Z6624,Z1800,Z1800⟩,Z2742,(R (R (R Z4270 u20 20) u84 84) u96 96)⟩,⟨⟨(R u29 Z1044 29),(R (R Z5753 u36 36) u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1998,Z7009,Z1998,Z1998⟩,Z3011,(R (R Z4523 u96 96) u103 103)⟩,⟨⟨(R u93 Z1293 93),Z6016,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2241,Z7798,Z2241,Z2241⟩,Z3399,(R (R Z5314 u20 20) u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21885 ok21885)
