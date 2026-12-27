import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s24015 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7895981169550786134046) (lf 57349) (lf 57349)) (node (lf 11216124826914795126824) (lf 139653010145376) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 17114587295) (lf 90163174998024) (lf 17114587295) (lf 17114587295)) (lf 3162383)) (node (node (lf 10134659219) (lf 1080956277062484008) (lf 10134659219) (lf 10134659219)) (node (lf 4362575917) (lf 85222083428366) (lf 4362575917) (lf 4362575917)) (node (lf 15638257863) (lf 972885277557686320) (lf 15638257863) (lf 15638257863)) (lf 3195245)) (node (node (lf 157234323775510) (lf 900815588220796974) (lf 157234323775510) (lf 157234323775510)) (node (lf 98531217821735768159698950) (lf 1130511269615927332) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 69826438291503) (lf 13087637548)) (node (node (lf 57727112241161) (lf 123157516910646) (lf 57727112241161) (lf 57727112241161)) (node (lf 119311307415701) (lf 1130537660042870852) (lf 119311307415701) (lf 119311307415701)) (lf 135805995245751) (lf 92369446043676))) (node (node (node (lf 1335443) (lf 112160789856286) (lf 1335443) (lf 1335443)) (node (lf 64324987297813) (lf 10402267144) (lf 64324987297813) (lf 64324987297813)) (node (lf 1925349) (lf 1044943972181000200) (lf 1925349) (lf 1925349)) (lf 3227943)) (node (node (lf 117108525670533) (lf 6715425585324827770924) (lf 117108525670533) (lf 117108525670533)) (node (lf 4228309023) (lf 138004682096654) (lf 4228309023) (lf 4228309023)) (node (lf 13282160193960214593576) (lf 8707755023276515573828) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3383707)) (node (node (lf 1351843) (lf 131953073193006) (lf 1351843) (lf 1351843)) (node (lf 57729259970569) (lf 137999849750566) (lf 57729259970569) (lf 57729259970569)) (lf 62129856946281) (lf 900827140072210486)) (node (node (lf 15570641060) (lf 9372026958916594040896) (lf 15570641060) (lf 15570641060)) (node (lf 122610110881943) (lf 1130538759688732742) (lf 122610110881943) (lf 122610110881943)) (lf 8389566573) (lf 9371729701549977747484))) (node (node (node (lf 13221798021) (lf 7822194198753371848744) (lf 13221798021) (lf 13221798021)) (node (lf 100617327796375) (lf 135250333057032) (lf 100617327796375) (lf 100617327796375)) (node (lf 7315726437) (lf 972859988789870606) (lf 7315726437) (lf 7315726437)) (lf 3506497)) (node (node (lf 47830836371475) (lf 7527172396562072010796) (lf 47830836371475) (lf 47830836371475)) (node (lf 1441187619047702576) (lf 1062934734143586324) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16040943819) (lf 1153049061244076102) (lf 16040943819) (lf 16040943819)) (lf 774708756708950046)) (node (node (lf 8412490009117514285188) (lf 954862082686828596) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1679437) (lf 1130538757541249062) (lf 1679437) (lf 1679437)) (lf 1990771) (lf 1144024269602144328)) (node (node (lf 130304812884133) (lf 8265096220299510841420) (lf 130304812884133) (lf 130304812884133)) (node (lf 5973385289) (lf 1071984265065775208) (lf 5973385289) (lf 5973385289)) (lf 9445881521099734106302) (lf 9298077833243826683932))) (node (node (node (lf 9740205152082650513412) (lf 6715425583125804515368) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1564861) (lf 107762541953036) (lf 1564861) (lf 1564861)) (node (lf 16443547845) (lf 1044925280483147812) (lf 16443547845) (lf 16443547845)) (lf 3277145)) (node (node (lf 5972877333) (lf 9372080991117006307372) (lf 5972877333) (lf 5972877333)) (node (lf 97926681115943859833552900) (lf 891797948437413910) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 139104396091597) (lf 9076870070726705397868) (lf 139104396091597) (lf 139104396091597)) (lf 11275624488)) (node (node (lf 127005338427527) (lf 9372026952319524274228) (lf 127005338427527) (lf 127005338427527)) (node (lf 14430150867) (lf 138005084799024) (lf 14430150867) (lf 14430150867)) (lf 134705544077493) (lf 1135039055815114787)) (node (node (lf 131404458746023) (lf 1144037459110920270) (lf 131404458746023) (lf 131404458746023)) (node (lf 2056395) (lf 1130537662861443182) (lf 2056395) (lf 2056395)) (lf 3162371) (lf 9371954881531346681884)))) (node (node (node (node (lf 548871) (lf 95668115193886) (lf 548871) (lf 548871)) (node (lf 3691421747) (lf 10401972232) (lf 3691421747) (lf 3691421747)) (node (lf 17248821471) (lf 1044926379994693640) (lf 17248821471) (lf 17248821471)) (lf 3424531)) (node (node (lf 14161207443) (lf 8855446054063609479208) (lf 14161207443) (lf 14161207443)) (node (lf 12953559221) (lf 137999849668622) (lf 12953559221) (lf 12953559221)) (node (lf 16040911015) (lf 1044943972181000240) (lf 16040911015) (lf 16040911015)) (lf 3375473)) (node (node (lf 999903581552459926) (lf 8855337970971087274030) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1035937878814244998) (lf 1130522264732368932) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 140203907735783) (lf 900815587818102830)) (node (node (lf 2751766537) (lf 112163071557696) (lf 2751766537) (lf 2751766537)) (node (lf 972894631594852500) (lf 140754334285892) (lf 972894631594852500) (lf 972894631594852500)) (lf 135805189939383) (lf 7527046286976412385308))) (node (node (node (lf 872488965) (lf 117658348077086) (lf 872488965) (lf 872488965)) (node (lf 846776247694688404) (lf 108862053597192) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1925351) (lf 1062968266563715080) (lf 1925351) (lf 1925351)) (lf 3506479)) (node (node (lf 954848892909928580) (lf 8855247897879028072492) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 8523341855) (lf 738675560972320788) (lf 8523341855) (lf 8523341855)) (node (lf 128108474212521) (lf 1153040265016705092) (lf 128108474212521) (lf 128108474212521)) (lf 117660831105059)) (node (node (lf 1351717) (lf 8264961099116549947444) (lf 1351717) (lf 1351717)) (node (lf 128106595147973) (lf 1130512369261789222) (lf 128106595147973) (lf 128106595147973)) (lf 1657386792662171696) (lf 900827140743299136)) (node (node (lf 11611234443) (lf 116561655005256) (lf 11611234443) (lf 11611234443)) (node (lf 135804116164807) (lf 1130531064315183192) (lf 135804116164807) (lf 135804116164807)) (lf 9445872513900345131196) (lf 9297978754052024352796))) (node (node (node (lf 1543577607) (lf 6641611585233067819048) (lf 1543577607) (lf 1543577607)) (node (lf 1107989974220161174) (lf 10401988620) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 7315693637) (lf 17180262414) (lf 7315693637) (lf 7315693637)) (lf 3227973)) (node (node (lf 118209782145171) (lf 8265060173910305767468) (lf 118209782145171) (lf 118209782145171)) (node (lf 565315) (lf 1098963531162615828) (lf 565315) (lf 565315)) (node (lf 68727060930637) (lf 1153052359779008582) (lf 68727060930637) (lf 68727060930637)) (lf 13087522846)) (node (node (lf 88858040197222780681601030) (lf 1135006070466002996) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 130305886871749) (lf 138001863180336) (lf 130305886871749) (lf 130305886871749)) (lf 16577880275) (lf 1135019269370642508)) (node (node (lf 129754989961386) (lf 9371954907919625748556) (lf 129754989961386) (lf 129754989961386)) (node (lf 119311441764553) (lf 1108013062084804712) (lf 119311441764553) (lf 119311441764553)) (lf 141304359002353) (lf 1008892084881047580))) (node (node (node (lf 42333143932939) (lf 100066832859176) (lf 42333143932939) (lf 42333143932939)) (node (lf 2056381) (lf 138003205521420) (lf 2056381) (lf 2056381)) (node (lf 7449944167) (lf 9076861023945032040484) (lf 7449944167) (lf 7449944167)) (lf 3490145)) (node (node (lf 172041) (lf 8855247898978539700270) (lf 172041) (lf 172041)) (node (lf 117111747289221) (lf 1130531059885998102) (lf 117111747289221) (lf 117111747289221)) (lf 139104127590573) (lf 783720904101576748)) (node (node (lf 8486322021408760414342) (lf 8265006136212335362102) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14430134419) (lf 17181925424) (lf 14430134419) (lf 14430134419)) (lf 1103514964915290292) (lf 16913031292)) (node (node (lf 130854635823274) (lf 8855401042256591503444) (lf 130854635823274) (lf 130854635823274)) (node (lf 794701) (lf 140754334629998) (lf 794701) (lf 794701)) (lf 3293443) (lf 139648446742556)))) (node (node (node (node (lf 1204357) (lf 9297969747952281223198) (lf 1204357) (lf 1204357)) (node (lf 16308936883) (lf 85222083428360) (lf 16308936883) (lf 16308936883)) (node (lf 17248821465) (lf 127550328537096) (lf 17248821465) (lf 17248821465)) (lf 3490079)) (node (node (lf 29139004465171) (lf 138549740404776) (lf 29139004465171) (lf 29139004465171)) (node (lf 12685058205) (lf 138001863180302) (lf 12685058205) (lf 12685058205)) (node (lf 1908841) (lf 1071975465952673840) (lf 1908841) (lf 1908841)) (lf 3252619)) (node (node (lf 1843359) (lf 1008901980485697582) (lf 1843359) (lf 1843359)) (node (lf 48933166964805) (lf 1130533259848810532) (lf 48933166964805) (lf 48933166964805)) (lf 140203773452463) (lf 963877534318641198)) (node (node (lf 57727649128457) (lf 1144019866924728384) (lf 57727649128457) (lf 57727649128457)) (node (lf 65426915254343) (lf 1130531063107223622) (lf 65426915254343) (lf 65426915254343)) (lf 1112522164304265398) (lf 8855211860285916020764))) (node (node (node (lf 1409392645) (lf 138549069316126) (lf 1409392645) (lf 1409392645)) (node (lf 9002857884217955877012) (lf 127553751547912) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1990891) (lf 140753058463752) (lf 1990891) (lf 1990891)) (lf 3244337)) (node (node (lf 954862087519248516) (lf 7527091331768779194412) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 12819292335) (lf 882790749048438804) (lf 12819292335) (lf 12819292335)) (node (lf 8855486620552901755048) (lf 9076861041537218084932) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 878307490923020316)) (node (node (lf 99517413531813) (lf 9371765743541136310324) (lf 99517413531813) (lf 99517413531813)) (node (lf 14564270277) (lf 1130531060959739942) (lf 14564270277) (lf 14564270277)) (lf 16175194349) (lf 13087801408)) (node (node (lf 8633859947400709554314) (lf 131954818023496) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8191327264458147414166) (lf 1130534362850115672) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 2089087) (lf 8855301932278463594524))) (node (node (node (lf 4764852231) (lf 7527055300772736909352) (lf 4764852231) (lf 4764852231)) (node (lf 450613) (lf 85222217662476) (lf 450613) (lf 450613)) (node (lf 6778560549) (lf 140753461166094) (lf 6778560549) (lf 6778560549)) (lf 3162439)) (node (node (lf 118209782145159) (lf 963864884029276204) (lf 118209782145159) (lf 118209782145159)) (node (lf 1663171) (lf 738675561106538518) (lf 1663171) (lf 1663171)) (node (lf 110016824881924623630630956) (lf 8781713147352444665944) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 783718697226534947)) (node (node (lf 100617059377319) (lf 9298113875234985246772) (lf 100617059377319) (lf 100617059377319)) (node (lf 183625824460814) (lf 138003205521456) (lf 183625824460814) (lf 183625824460814)) (lf 13724936101522781798484) (lf 1080980471888609364)) (node (node (lf 26941189316623) (lf 139651667968076) (lf 26941189316623) (lf 26941189316623)) (node (lf 123159866687688) (lf 1071986464089030764) (lf 123159866687688) (lf 123159866687688)) (lf 141304224686305) (lf 1144000075715428380))) (node (node (node (lf 9887797121270128132100) (lf 7896107275837910876200) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 2056383) (lf 138004547862540) (lf 2056383) (lf 2056383)) (node (lf 7986864231) (lf 140748628820006) (lf 7986864231) (lf 7986864231)) (lf 3195235)) (node (node (lf 1286299) (lf 100067235512366) (lf 1286299) (lf 1286299)) (node (lf 8412634141899923931268) (lf 1130534358420930582) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 8855504637150434525356) (lf 900827139401121836)) (node (node (lf 2751782949) (lf 918834384776822838) (lf 2751782949) (lf 2751782949)) (node (lf 64327403610181) (lf 1130522266879852612) (lf 64327403610181) (lf 64327403610181)) (lf 69826975260759) (lf 8264852999531353325596)) (node (node (lf 62125695688749) (lf 131955623329876) (lf 62125695688749) (lf 62125695688749)) (node (lf 696349) (lf 140753998405750) (lf 696349) (lf 696349)) (lf 3178761) (lf 7379454321087469649950)))) (node (node (node (node (lf 1204359) (lf 8855301933377975222302) (lf 1204359) (lf 1204359)) (node (lf 1482805) (lf 90170355646472) (lf 1482805) (lf 1482805)) (node (lf 843843) (lf 1044942872669356040) (lf 843843) (lf 843843)) (lf 3309861)) (node (node (lf 99516339626131) (lf 7527055302971760164908) (lf 99516339626131) (lf 99516339626131)) (node (lf 16980091037) (lf 138004279394318) (lf 16980091037) (lf 16980091037)) (node (lf 13282160193960349040680) (lf 140753326932016) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3187075)) (node (node (lf 1843393) (lf 8265105211006091182126) (lf 1843393) (lf 1843393)) (node (lf 48933166964745) (lf 1130538757407031332) (lf 48933166964745) (lf 48933166964745)) (lf 1144046262788374702) (lf 1144021519413788718)) (node (node (lf 127554691580068) (lf 9298122889031309770816) (lf 127554691580068) (lf 127554691580068)) (node (lf 119311441748167) (lf 1130534361642156102) (lf 119311441748167) (lf 119311441748167)) (lf 2089211) (lf 7895990175650529263644))) (node (node (node (lf 4630683653) (lf 7084324435803647606824) (lf 4630683653) (lf 4630683653)) (node (lf 7986405415) (lf 130852286480392) (lf 7986405415) (lf 7986405415)) (node (lf 1990819) (lf 972859988789870604) (lf 1990819) (lf 1990819)) (lf 3350935)) (node (node (lf 3691241495) (lf 7822284272944942678060) (lf 3691241495) (lf 3691241495)) (node (lf 17114325167) (lf 972862741596012564) (lf 17114325167) (lf 17114325167)) (node (lf 7449976939) (lf 8707836089169320017990) (lf 7449976939) (lf 7449976939)) (lf 10940022812)) (node (node (lf 125905424130181) (lf 7896107282434980642868) (lf 125905424130181) (lf 125905424130181)) (node (lf 1044953874296258756) (lf 1130534359494672422) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 141303419347177) (lf 1080973869248479267)) (node (node (lf 59926672416781) (lf 1008918473160114252) (lf 59926672416781) (lf 59926672416781)) (node (lf 5973401685) (lf 140751985139800) (lf 5973401685) (lf 5973401685)) (lf 141304358953183) (lf 7896107269240841109532))) (node (node (node (lf 11208417415) (lf 8855220874082240544808) (lf 11208417415) (lf 11208417415)) (node (lf 434217) (lf 91269867290636) (lf 434217) (lf 434217)) (node (lf 15638241445) (lf 9076861015148939018260) (lf 15638241445) (lf 15638241445)) (lf 3342663)) (node (node (lf 963870385950048390) (lf 8855392013067104190508) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 97926681115943860034904130) (lf 85222217875478) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 139104127639757) (lf 1153056759033544792) (lf 139104127639757) (lf 139104127639757)) (lf 900812295390167080)) (node (node (lf 127005875314855) (lf 9298167918430513791028) (lf 127005875314855) (lf 127005875314855)) (node (lf 1843401) (lf 138004547862576) (lf 1843401) (lf 1843401)) (lf 134706483601589) (lf 1135024766928781398)) (node (node (lf 34637770711055) (lf 1135023662652096590) (lf 34637770711055) (lf 34637770711055)) (node (lf 1826971) (lf 1108015261108060268) (lf 1826971) (lf 1826971)) (lf 1157564759124213952) (lf 8855401011470265925660))) (node (node (node (lf 9961448981879698046982) (lf 9298059825442386935848) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1400987) (lf 138005084798988) (lf 1400987) (lf 1400987)) (node (lf 7986798631) (lf 1153040263003439142) (lf 7986798631) (lf 7986798631)) (lf 3228009)) (node (node (lf 1286173) (lf 8855301942174068244526) (lf 1286173) (lf 1286173)) (node (lf 47834058006599) (lf 747687708499165220) (lf 47834058006599) (lf 47834058006599)) (lf 1957999) (lf 107213927071788)) (node (node (lf 26940786663433) (lf 1008906378532208694) (lf 26940786663433) (lf 26940786663433)) (node (lf 134704470319301) (lf 1130533261996294212) (lf 134704470319301) (lf 134704470319301)) (lf 13798700558169410289718) (lf 6420223628153316507676)) (node (node (lf 62125695672361) (lf 123159664394326) (lf 62125695672361) (lf 62125695672361)) (node (lf 15101321431) (lf 972858889278226440) (lf 15101321431) (lf 15101321431)) (lf 3326217) (lf 9371702681051725103134))))) (node (node (node (node (node (lf 155653) (lf 8855211861385427648542) (lf 155653) (lf 155653)) (node (lf 11216124835161333678124) (lf 138554572243056) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1144037465621446814) (lf 1044925280483049480) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 3211535)) (node (node (lf 12013707411) (lf 11274928168) (lf 12013707411) (lf 12013707411)) (node (lf 4362575901) (lf 85222217662478) (lf 4362575901) (lf 4362575901)) (node (lf 15638257831) (lf 1044942872669356080) (lf 15638257831) (lf 15638257831)) (lf 3244397)) (node (node (lf 157234323775502) (lf 7822320302841473335342) (lf 157234323775502) (lf 157234323775502)) (node (lf 127008023044231) (lf 891802896575283236) (lf 127008023044231) (lf 127008023044231)) (lf 69826438094895) (lf 1135014320024813612)) (node (node (lf 3288670245) (lf 9371954895824997842998) (lf 3288670245) (lf 3288670245)) (node (lf 134704738771093) (lf 1107993270875504708) (lf 134704738771093) (lf 134704738771093)) (lf 140204310323415) (lf 9297915703657241051164))) (node (node (node (lf 1597587) (lf 1008893184392675358) (lf 1597587) (lf 1597587)) (node (lf 99517816152213) (lf 16844718088) (lf 99517816152213) (lf 99517816152213)) (node (lf 1990885) (lf 1062958370958917640) (lf 1990885) (lf 1990885)) (lf 3309863)) (node (node (lf 117110136348821) (lf 7379508371979579588652) (lf 117110136348821) (lf 117110136348821)) (node (lf 8523341879) (lf 134150821412878) (lf 8523341879) (lf 8523341879)) (node (lf 132506789404841) (lf 1153030369411907652) (lf 132506789404841) (lf 132506789404841)) (lf 3408255)) (node (node (lf 1368227) (lf 138550143057966) (lf 1368227) (lf 1368227)) (node (lf 57730333745161) (lf 882796796832153638) (lf 57730333745161) (lf 57730333745161)) (lf 62129856946225) (lf 963877534855512118)) (node (node (lf 1400875) (lf 138551351017536) (lf 1400875) (lf 1400875)) (node (lf 135804250415303) (lf 140750777180230) (lf 135804250415303) (lf 135804250415303)) (lf 141304224719085) (lf 98966515908636))) (node (node (node (lf 107763146588293) (lf 8264916056523206393896) (lf 107763146588293) (lf 107763146588293)) (node (lf 135801968320663) (lf 138005219033096) (lf 135801968320663) (lf 135801968320663)) (node (lf 7852597349) (lf 972868784883023886) (lf 7852597349) (lf 7852597349)) (lf 3522881)) (node (node (lf 47832447049751) (lf 7896107278036934131756) (lf 47832447049751) (lf 47832447049751)) (node (lf 17248559293) (lf 1130533258775068692) (lf 17248559293) (lf 17248559293)) (node (lf 9224444023324234301610) (lf 9003074066341757288518) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 878296495940796446)) (node (node (lf 8412526037914533249156) (lf 1008905279020580916) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 59928551661581) (lf 140748629696550) (lf 59928551661581) (lf 59928551661581)) (lf 7986913395) (lf 954875284275494988)) (node (node (lf 103365704237220) (lf 8855392030659290234956) (lf 103365704237220) (lf 103365704237220)) (node (lf 6510288969) (lf 1130534363923857512) (lf 6510288969) (lf 6510288969)) (lf 9445881521099733975230) (lf 9371864809538799108124))) (node (node (node (lf 1006739467) (lf 7379508369780556333096) (lf 1006739467) (lf 1006739467)) (node (lf 1548467) (lf 108862053597196) (lf 1548467) (lf 1548467)) (node (lf 16443547813) (lf 8707745998485074772004) (lf 16443547813) (lf 16443547813)) (lf 3318163)) (node (node (lf 188425) (lf 7379508373079091216430) (lf 188425) (lf 188425)) (node (lf 117111747322053) (lf 1130512368188047382) (lf 117111747322053) (lf 117111747322053)) (node (lf 139104396091565) (lf 1153052362329145452) (lf 139104396091565) (lf 139104396091565)) (lf 1134999476013858856)) (node (node (lf 127005875298439) (lf 138550545711156) (lf 127005875298439) (lf 127005875298439)) (node (lf 16309199059) (lf 135250333057072) (lf 16309199059) (lf 16309199059)) (lf 1135041812513980628) (lf 1135039060579942512)) (node (node (lf 104465350082726) (lf 16107044942) (lf 104465350082726) (lf 104465350082726)) (node (lf 1663131) (lf 1108016360619688046) (lf 1663131) (lf 1663131)) (lf 3187075) (lf 131951865233436)))) (node (node (node (node (lf 77978150488493595035746308) (lf 810734799580200990) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3691405331) (lf 16844423176) (lf 3691405331) (lf 3691405331)) (node (lf 1843423) (lf 107756703318024) (lf 1843423) (lf 1843423)) (lf 3359007)) (node (node (lf 7748434236364146507923) (lf 123156577386536) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953559213) (lf 10402267150) (lf 12953559213) (lf 12953559213)) (node (lf 16577781959) (lf 140750776483888) (lf 16577781959) (lf 16577781959)) (lf 3457393)) (node (node (lf 1302685) (lf 8265060175009817395246) (lf 1302685) (lf 1302685)) (node (lf 8486466154191170060422) (lf 1044925283906158628) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 132507192058031) (lf 900827139535339566)) (node (node (lf 7046766629) (lf 963875879145553984) (lf 7046766629) (lf 7046766629)) (node (lf 1098997070630109332) (lf 972886381565771846) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 1144050111280365782) (lf 774704903049543708))) (node (node (node (lf 1409359877) (lf 123155906297886) (lf 1409359877) (lf 1409359877)) (node (lf 1098981675319574692) (lf 138001997414408) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1990887) (lf 140751984590856) (lf 1990887) (lf 1990887)) (lf 3522863)) (node (node (lf 954862087519248530) (lf 98967589650476) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12953575607) (lf 1130493676355878932) (lf 12953575607) (lf 12953575607)) (node (lf 132506789159081) (lf 8707908145663846449220) (lf 132506789159081) (lf 132506789159081)) (lf 131954482479139)) (node (node (lf 88253503491431971867082756) (lf 8855256909476329340980) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14564270279) (lf 972868789379727398) (lf 14564270279) (lf 14564270279)) (lf 1657386792662138928) (lf 918841539252813888)) (node (node (lf 15772000427) (lf 117661166649416) (lf 15772000427) (lf 15772000427)) (node (lf 135804653068487) (lf 1062968269717995608) (lf 135804653068487) (lf 135804653068487)) (lf 1153060609606975676) (lf 9371765730346996776988))) (node (node (node (lf 2617319431) (lf 6715398561528040243240) (lf 2617319431) (lf 2617319431)) (node (lf 1107986125593821334) (lf 16844439564) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 7315693605) (lf 1071975465952673806) (lf 7315693605) (lf 7315693605)) (lf 3260741)) (node (node (lf 100615985488007) (lf 8855355984270085161004) (lf 100615985488007) (lf 100615985488007)) (node (lf 581699) (lf 1130537656821645332) (lf 581699) (lf 581699)) (node (lf 68727060930605) (lf 8707908156658962727000) (lf 68727060930605) (lf 68727060930605)) (lf 1135014319085289502)) (node (node (lf 88859811084653856798556166) (lf 1144013269854961716) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15906480325) (lf 108862053597232) (lf 15906480325) (lf 15906480325)) (lf 16577880243) (lf 1144026468625399884)) (node (node (lf 1062952877763674276) (lf 131955086458956) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 123709622493385) (lf 1130538761970434152) (lf 123709622493385) (lf 123709622493385)) (lf 141304359002337) (lf 1080949679992717340))) (node (node (node (lf 42334217805837) (lf 9371765736944066543656) (lf 42334217805837) (lf 42334217805837)) (node (lf 1564851) (lf 127553751547916) (lf 1564851) (lf 1564851)) (node (lf 7986815079) (lf 1153051257985663012) (lf 7986815079) (lf 7986815079)) (lf 3514795)) (node (node (lf 5972860937) (lf 98967723868206) (lf 5972860937) (lf 5972860937)) (node (lf 125908377182341) (lf 1062934734277804054) (lf 125908377182341) (lf 125908377182341)) (lf 139104127393965) (lf 783720897659125804)) (node (node (lf 8486322024707295297670) (lf 105565330604086) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16309182611) (lf 891820488761327684) (lf 16309182611) (lf 16309182611)) (lf 9298262528114529304756) (lf 17047249022)) (node (node (lf 130854635823270) (lf 117661971955796) (lf 130854635823270) (lf 130854635823270)) (node (lf 1024097) (lf 1108019659154571380) (lf 1024097) (lf 1024097)) (lf 3350935) (lf 9372080982320913285148)))) (node (node (node (node (lf 1335429) (lf 9371756724247253647390) (lf 1335429) (lf 1335429)) (node (lf 12282388627) (lf 137998641561608) (lf 12282388627) (lf 12282388627)) (node (lf 2105569) (lf 17180262408) (lf 2105569) (lf 2105569)) (lf 3178789)) (node (node (lf 3557007381) (lf 139649252048936) (lf 3557007381) (lf 3557007381)) (node (lf 16980091061) (lf 108862053597198) (lf 16980091061) (lf 16980091061)) (node (lf 57731139051561) (lf 140751984590896) (lf 57731139051561) (lf 57731139051561)) (lf 3277175)) (node (node (lf 15101075615) (lf 7896161322331974303790) (lf 15101075615) (lf 15101075615)) (node (lf 57729259987013) (lf 1071946881670430756) (lf 57729259987013) (lf 57729259987013)) (lf 1144046262788374758) (lf 1080971124630487086)) (node (node (lf 7046766601) (lf 116561118134336) (lf 7046766601) (lf 7046766601)) (node (lf 48934106488855) (lf 1062958374113345606) (lf 48934106488855) (lf 48934106488855)) (lf 1144050110474928310) (lf 94568469331996))) (node (node (node (lf 2483134469) (lf 139648580960286) (lf 2483134469) (lf 2483134469)) (node (lf 1098981675319459988) (lf 138004279394312) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1925315) (lf 1099008059235991560) (lf 1925315) (lf 1925315)) (lf 3309873)) (node (node (lf 1237015) (lf 7896026213243641315372) (lf 1237015) (lf 1237015)) (node (lf 12819292319) (lf 1130511268542185492) (lf 12819292319) (lf 12819292319)) (node (lf 1049465172316979368) (lf 1153051260133146692) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 900827138327379996)) (node (node (lf 95119098552453) (lf 8265006135112823734324) (lf 95119098552453) (lf 95119098552453)) (node (lf 15638012101) (lf 1062940781927301158) (lf 15638012101) (lf 15638012101)) (lf 141303419363561) (lf 1135014321366990912)) (node (node (lf 1417261) (lf 9372026963314640552008) (lf 1417261) (lf 1417261)) (node (lf 9076798002144061571222) (lf 1130537661385048152) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 210015244697662) (lf 105563585773596))) (node (node (node (lf 2617434119) (lf 783718699374067752) (lf 2617434119) (lf 2617434119)) (node (lf 532535) (lf 137998775795724) (lf 532535) (lf 532535)) (node (lf 15906709733) (lf 7969669061156398088212) (lf 15906709733) (lf 15906709733)) (lf 3211591)) (node (node (lf 819742003734659206) (lf 1080958476085739564) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1728707) (lf 1130493676490096662) (lf 1728707) (lf 1728707)) (node (lf 110016382146554406048989228) (lf 9076861052532334362712) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 878297596123529256)) (node (node (lf 96218610196615) (lf 9371900851529957670964) (lf 96218610196615) (lf 96218610196615)) (node (lf 1679561) (lf 127553751547952) (lf 1679561) (lf 1679561)) (lf 13724904574675183108148) (lf 1135023667417153620)) (node (node (lf 61026184060967) (lf 9372081008709192351820) (lf 61026184060967) (lf 61026184060967)) (node (lf 123159866671304) (lf 1130534364192292972) (lf 123159866671304) (lf 123159866671304)) (lf 141304224686273) (lf 116558702215196))) (node (node (node (lf 25840603750411) (lf 8265042157312772997160) (lf 25840603750411) (lf 25840603750411)) (node (lf 1466539) (lf 130852286480396) (lf 1466539) (lf 1466539)) (node (lf 7449927751) (lf 8560181054193896308774) (lf 7449927751) (lf 7449927751)) (lf 3342691)) (node (node (lf 1302683) (lf 9371765740242601426990) (lf 1302683) (lf 1302683)) (node (lf 8412670170696942895236) (lf 1130538756467507222) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 9298240007368015970476) (lf 918828892922937388)) (node (node (lf 22542605918217) (lf 8265060179407863906358) (lf 22542605918217) (lf 22542605918217)) (node (lf 48933972254741) (lf 1044942876092203076) (lf 48933972254741) (lf 48933972254741)) (lf 69826975260727) (lf 86871887822876)) (node (node (lf 62125695688745) (lf 9298239993616737894484) (lf 62125695688745) (lf 62125695688745)) (node (lf 1024077) (lf 140754334695542) (lf 1024077) (lf 1024077)) (lf 3211529) (lf 756691604051656734)))) (node (node (node (node (lf 1335431) (lf 105563719991326) (lf 1335431) (lf 1335431)) (node (lf 3557072917) (lf 137999715434504) (lf 3557072917) (lf 3557072917)) (node (lf 843811) (lf 1062957271447273480) (lf 843811) (lf 843811)) (lf 3326245)) (node (node (lf 117108525670547) (lf 783720898397323308) (lf 117108525670547) (lf 117108525670547)) (node (lf 4362592303) (lf 129752774836238) (lf 4362592303) (lf 4362592303)) (node (lf 108807456308923179341512744) (lf 140753461166128) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3219847)) (node (node (lf 123158188507292) (lf 8855401021365870575662) (lf 123158188507292) (lf 123158188507292)) (node (lf 57729259986953) (lf 140748495478820) (lf 57729259986953) (lf 57729259986953)) (lf 1144046262788341934) (lf 900827139937992756)) (node (node (lf 127554691580068) (lf 123158187999296) (lf 127554691580068) (lf 127554691580068)) (node (lf 135804250415315) (lf 1098987171132375110) (lf 135804250415315) (lf 135804250415315)) (lf 2056435) (lf 8264925057125391384604))) (node (node (node (lf 4630814725) (lf 7379472340983537303592) (lf 4630814725) (lf 4630814725)) (node (lf 7986405399) (lf 138004682096648) (lf 7986405399) (lf 7986405399)) (node (lf 1597603) (lf 140751984590860) (lf 1597603) (lf 1597603)) (lf 3375425)) (node (node (lf 5838725143) (lf 7896071249239915102252) (lf 5838725143) (lf 5838725143)) (node (lf 17114325151) (lf 1130522263658627092) (lf 17114325151) (lf 17114325151)) (node (lf 16040960235) (lf 1153040265150922822) (lf 16040960235) (lf 16040960235)) (lf 13087506460)) (node (node (lf 99517413499013) (lf 109963242962996) (lf 99517413499013) (lf 99517413499013)) (node (lf 15772262603) (lf 1098969578946330662) (lf 15772262603) (lf 15772262603)) (lf 16175177961) (lf 1080973874818842696)) (node (node (lf 59926403915789) (lf 1080976068271784012) (lf 59926403915789) (lf 59926403915789)) (node (lf 6510288983) (lf 140754334449752) (lf 6510288983) (lf 6510288983)) (lf 141304358887647) (lf 109961632350236))) (node (node (node (lf 13355901063) (lf 95668786282536) (lf 13355901063) (lf 13355901063)) (node (lf 532521) (lf 137999849668620) (lf 532521) (lf 532521)) (node (lf 16443613413) (lf 8707745990788493377558) (lf 16443613413) (lf 16443613413)) (lf 3457359)) (node (node (lf 963870386419851398) (lf 123156845821996) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 97926090784102505085681668) (lf 137998776008726) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 139104127639725) (lf 9076861061328427384936) (lf 139104127639725) (lf 139104127639725)) (lf 918826693899681832)) (node (node (lf 127004935774343) (lf 9371954894725486215220) (lf 127004935774343) (lf 127004935774343)) (node (lf 1974473) (lf 130852286480432) (lf 1974473) (lf 1974473)) (lf 139104664461525) (lf 15033983072)) (node (node (lf 61026049777679) (lf 1144030862041055310) (lf 61026049777679) (lf 61026049777679)) (node (lf 1728715) (lf 1130538762238869612) (lf 1728715) (lf 1728715)) (lf 9482770506746634698944) (lf 9298122869240100470812))) (node (node (node (lf 9961593105863866925062) (lf 9371846801737359360040) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 2056363) (lf 135250333057036) (lf 2056363) (lf 2056363)) (node (lf 6912794663) (lf 9076861025044543668262) (lf 6912794663) (lf 6912794663)) (lf 3260777)) (node (node (lf 12684861589) (lf 105564793733166) (lf 12684861589) (lf 12684861589)) (node (lf 98530627489893313900199942) (lf 90170355744804) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 69826572574799) (lf 954870334929666092)) (node (node (lf 57727649128487) (lf 8855401025763917086774) (lf 57727649128487) (lf 57727649128487)) (node (lf 117112149942421) (lf 1071964473856475204) (lf 117112149942421) (lf 117112149942421)) (lf 113039213249465437307715638) (lf 7084306414808068325404)) (node (node (lf 62126769446957) (lf 131955757547606) (lf 62126769446957) (lf 62126769446957)) (node (lf 17114603743) (lf 140747420631048) (lf 17114603743) (lf 17114603743)) (lf 3178765) (lf 6641602572536254922782))))) (node (node (node (node (node (lf 286725) (lf 94568603549726) (lf 286725) (lf 286725)) (node (lf 11216124835161333678120) (lf 9372081028500401651824) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 1843297) (lf 1062939679260966920) (lf 1843297) (lf 1843297)) (lf 3244303)) (node (node (lf 14161191059) (lf 116559507521576) (lf 14161191059) (lf 14161191059)) (node (lf 8389140541) (lf 90170355646478) (lf 8389140541) (lf 8389140541)) (node (lf 16577847527) (lf 140750642249776) (lf 16577847527) (lf 16577847527)) (lf 3309933)) (node (node (lf 14966579351) (lf 7896107279136445759534) (lf 14966579351) (lf 14966579351)) (node (lf 1035945575462789314) (lf 1130512369127571492) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 140203907735787) (lf 900815587817930787)) (node (node (lf 26940786647049) (lf 900825483825446976) (lf 26940786647049) (lf 26940786647049)) (node (lf 134704470204565) (lf 1130538759554515012) (lf 134704470204565) (lf 134704470204565)) (lf 140204310323383) (lf 6641602571436743295004))) (node (node (node (lf 7158066364012550996100) (lf 1144001175227056158) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 103915996881045) (lf 107762541953032) (lf 103915996881045) (lf 103915996881045)) (node (lf 1876163) (lf 140750776483848) (lf 1876163) (lf 1876163)) (lf 3326247)) (node (node (lf 117110136283269) (lf 7527082324569524437036) (lf 117110136283269) (lf 117110136283269)) (node (lf 4228243487) (lf 138005084798990) (lf 4228243487) (lf 4228243487)) (node (lf 128108608430249) (lf 8560262135479863541828) (lf 128108608430249) (lf 128108608430249)) (lf 3441023)) (node (node (lf 1400995) (lf 7379517383576880857140) (lf 1400995) (lf 1400995)) (node (lf 13490512069) (lf 1130511269750145062) (lf 13490512069) (lf 13490512069)) (lf 62129856913457) (lf 12215148598)) (node (node (lf 3154485291) (lf 112163608428616) (lf 3154485291) (lf 3154485291)) (node (lf 119311441649815) (lf 140754334302278) (lf 119311441649815) (lf 119311441649815)) (lf 141304224719037) (lf 7084369465202851627036))) (node (node (node (lf 1105927) (lf 8855211866882985787432) (lf 1105927) (lf 1105927)) (node (lf 855784546461073558) (lf 17181138952) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 7047258181) (lf 140748628738062) (lf 7047258181) (lf 7047258181)) (lf 3178821)) (node (node (lf 100615985488019) (lf 918828887218683948) (lf 100615985488019) (lf 100615985488019)) (node (lf 140750441922748) (lf 1071941933398343700) (lf 140750441922748) (lf 140750441922748)) (node (lf 1941613) (lf 9076861042636729712710) (lf 1941613) (lf 1941613)) (lf 900806791724818462)) (node (node (lf 8412526040113556504708) (lf 1080962874132250676) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13758980293) (lf 140754334040102) (lf 13758980293) (lf 13758980293)) (lf 16577896691) (lf 1080976073842098252)) (node (node (lf 1062952877763674276) (lf 116561923440716) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 12691792317210438565960) (lf 1099005862830047336) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 9445881521099197104318) (lf 954848888547295260))) (node (node (node (lf 13624500363) (lf 98967321215016) (lf 13624500363) (lf 13624500363)) (node (lf 1548459) (lf 138001997414412) (lf 1548459) (lf 1548459)) (node (lf 15369543845) (lf 8707755005684329529380) (lf 15369543845) (lf 15369543845)) (lf 3375457)) (node (node (lf 5972877321) (lf 7527082325669036064814) (lf 5972877321) (lf 5972877321)) (node (lf 117111478853765) (lf 1130522263792844822) (lf 117111478853765) (lf 117111478853765)) (node (lf 132507057627309) (lf 9076897092324469669996) (lf 132507057627309) (lf 132507057627309)) (lf 1144021519011135528)) (node (node (lf 8486322024707362447522) (lf 9372080995515052818484) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 14295916691) (lf 138005219033136) (lf 14295916691) (lf 14295916691)) (lf 1135041812513980596) (lf 1144046259834699888)) (node (node (lf 1071961176664260774) (lf 1135039055815114830) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1126021966727823514) (lf 1130538762373087342) (lf 1126021966727823514) (lf 1126021966727823514)) (lf 3195139) (lf 9298239962830412316700)))) (node (node (node (node (lf 1106053) (lf 8855247890182446678046) (lf 1106053) (lf 1106053)) (node (lf 12282405043) (lf 10401988616) (lf 12282405043) (lf 12282405043)) (node (lf 17248821465) (lf 108856349163528) (lf 17248821465) (lf 17248821465)) (lf 3408159)) (node (node (lf 1220629) (lf 131952670539816) (lf 1220629) (lf 1220629)) (node (lf 16980123837) (lf 16844718094) (lf 16980123837) (lf 16980123837)) (node (lf 16577781927) (lf 1044953867785797680) (lf 16577781927) (lf 16577781927)) (lf 3178869)) (node (node (lf 15100797085) (lf 112161863598126) (lf 15100797085) (lf 15100797085)) (node (lf 1035945575395639430) (lf 1130531060825522212) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 140203907735727) (lf 918841538044854318)) (node (node (lf 3288670217) (lf 1080969471202017344) (lf 3288670217) (lf 3288670217)) (node (lf 1098995421161226388) (lf 1130522267014070342) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 1144050111280365750) (lf 7895981168451274506268))) (node (node (node (lf 2483101701) (lf 9371954882630858309662) (lf 2483101701) (lf 2483101701)) (node (lf 1098981675319574676) (lf 118757658394632) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1892547) (lf 1062977062656868360) (lf 1892547) (lf 1892547)) (lf 3178801)) (node (node (lf 954862087049461892) (lf 9297969755648862617644) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12953575599) (lf 747682760227078164) (lf 12953575599) (lf 12953575599)) (node (lf 1080992019110461640) (lf 1153049061109858372) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 756694358065217564)) (node (node (lf 88255274378863047984037892) (lf 100067638165556) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15638012103) (lf 1130522264866586662) (lf 15638012103) (lf 15638012103)) (lf 132507192107241) (lf 954870336271843392)) (node (node (lf 11745452171) (lf 9298122893429356281928) (lf 11745452171) (lf 11745452171)) (node (lf 135804116066455) (lf 1130533263338471512) (lf 135804116066455) (lf 135804116066455)) (lf 1153060609606910140) (lf 7379562406379015110684))) (node (node (node (lf 4764803079) (lf 7084333443002902364200) (lf 4764803079) (lf 4764803079)) (node (lf 1107989974220062870) (lf 85222083428364) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 7852564549) (lf 140751984590862) (lf 7852564549) (lf 7852564549)) (lf 3293509)) (node (node (lf 118208171532423) (lf 112161729380396) (lf 118208171532423) (lf 118208171532423)) (node (lf 1614019) (lf 1130538756333289492) (lf 1614019) (lf 1614019)) (node (lf 62129722466349) (lf 8781695132953935151192) (lf 62129722466349) (lf 62129722466349)) (lf 774711505823563816)) (node (node (lf 88859811120682653817520134) (lf 8855392017465150701620) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 129756131049668) (lf 138001997414448) (lf 129756131049668) (lf 129756131049668)) (lf 9224480056519836713138) (lf 117660831105102)) (node (node (lf 129754989961380) (lf 9372026965513663807564) (lf 129754989961380) (lf 129754989961380)) (node (lf 1008925627905638600) (lf 140753058881640) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 141304359002305) (lf 10469621788))) (node (node (node (lf 9887652997285959254020) (lf 105564391079976) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1564843) (lf 138004279394316) (lf 1564843) (lf 1564843)) (node (lf 7047274567) (lf 972868784883105830) (lf 7047274567) (lf 7047274567)) (lf 3539297)) (node (node (lf 729109) (lf 7379517380278345973806) (lf 729109) (lf 729109)) (node (lf 8412670172896167502018) (lf 1130533258909286422) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 9298240007368016167116) (lf 878297596391964716)) (node (node (lf 1384489) (lf 8855337975369133785142) (lf 1384489) (lf 1384489)) (node (lf 8929188018558074372242) (lf 1130512371275055172) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 1135041811574325428) (lf 6346391615862070296604)) (node (node (lf 1071961176664260774) (lf 123159530176596) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 794653) (lf 140753864188020) (lf 794653) (lf 794653)) (lf 3482023) (lf 6346436652957855711262)))) (node (node (node (node (lf 1597573) (lf 7379517371482252951582) (lf 1597573) (lf 1597573)) (node (lf 16308953267) (lf 85222217662472) (lf 16308953267) (lf 16308953267)) (node (lf 843877) (lf 891820483057057800) (lf 843877) (lf 843877)) (lf 3195173)) (node (node (lf 5704491029) (lf 6641611587432091074604) (lf 5704491029) (lf 5704491029)) (node (lf 12684992669) (lf 118757658394638) (lf 12684992669) (lf 12684992669)) (node (lf 62129453998121) (lf 140753058463792) (lf 62129453998121) (lf 62129453998121)) (lf 3309943)) (node (node (lf 1581213) (lf 8265096203806836424750) (lf 1581213) (lf 1581213)) (node (lf 40136939708425) (lf 1098968479434702884) (lf 40136939708425) (lf 40136939708425)) (lf 9372026984762366017710) (lf 13087653934)) (node (node (lf 128104447402149) (lf 9298113881832055013440) (lf 128104447402149) (lf 128104447402149)) (node (lf 65426780905495) (lf 1130533262130511942) (lf 65426780905495) (lf 65426780905495)) (lf 9372058511608756486326) (lf 9297933718055750565916))) (node (node (node (lf 4630618117) (lf 6420241649148895789096) (lf 4630618117) (lf 4630618117)) (node (lf 1499191) (lf 129752774836232) (lf 1499191) (lf 1499191)) (node (lf 1925283) (lf 1108015258624950280) (lf 1925283) (lf 1925283)) (lf 3424567)) (node (node (lf 2080563219) (lf 7379562415175108132908) (lf 2080563219) (lf 2080563219)) (node (lf 17114325175) (lf 891797948303196180) (lf 17114325175) (lf 17114325175)) (node (lf 1080992019110232232) (lf 1153052359644790852) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 918841536836894748)) (node (node (lf 99517145063557) (lf 105565196386356) (lf 99517145063557) (lf 99517145063557)) (node (lf 128107668906181) (lf 1130533259983028262) (lf 128107668906181) (lf 128107668906181)) (lf 16175194345) (lf 954873085252239432)) (node (node (lf 26941055082509) (lf 138551887888456) (lf 26941055082509) (lf 26941055082509)) (node (lf 9076798001593970114710) (lf 1108004265991782488) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 210015244632126) (lf 9298023790048298139676))) (node (node (node (lf 4764917767) (lf 7822203205952626606120) (lf 4764917767) (lf 4764917767)) (node (lf 450601) (lf 90170355646476) (lf 450601) (lf 450601)) (node (lf 16443580645) (lf 1153003977911222292) (lf 16443580645) (lf 16443580645)) (lf 3227975)) (node (node (lf 963857191810515078) (lf 11543363628) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1613893) (lf 747682760361295894) (lf 1613893) (lf 1613893)) (node (lf 139104396091627) (lf 1153051261475323992) (lf 139104396091627) (lf 139104396091627)) (lf 819747494782369827)) (node (node (lf 127005338443943) (lf 117659824472116) (lf 127005338443943) (lf 127005338443943)) (node (lf 1843405) (lf 138004279394352) (lf 1843405) (lf 1843405)) (lf 139104664576213) (lf 1080981571400237142)) (node (node (lf 61026184060943) (lf 1008922871206674510) (lf 61026184060943) (lf 61026184060943)) (node (lf 1827019) (lf 1099008061853302892) (lf 1827019) (lf 1827019)) (lf 1157564759124345056) (lf 9298113862040845713436))) (node (node (node (lf 25840603750407) (lf 8855337967672552390696) (lf 25840603750407) (lf 25840603750407)) (node (lf 1466523) (lf 138004682096652) (lf 1466523) (lf 1466523)) (node (lf 7449927719) (lf 8781623047872106397734) (lf 7449927719) (lf 7449927719)) (lf 3178857)) (node (node (lf 1269907) (lf 7379562416274619760686) (lf 1269907) (lf 1269907)) (node (lf 8412670172895966150788) (lf 140747891458070) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 9298226494919463764140) (lf 918841537910636588)) (node (node (lf 57727112241189) (lf 112162400469046) (lf 57727112241189) (lf 57727112241189)) (node (lf 64327403610133) (lf 1130531062973005892) (lf 64327403610133) (lf 64327403610133)) (lf 69826975162423) (lf 9297870667660967264284)) (node (node (lf 62126769446959) (lf 138552693194836) (lf 62126769446959) (lf 62126769446959)) (node (lf 630813) (lf 675621309442588680) (lf 630813) (lf 630813)) (lf 3227913) (lf 8855193846986918133790)))) (node (node (node (node (lf 1597575) (lf 109961766567966) (lf 1597575) (lf 1597575)) (node (lf 7852171301) (lf 91269867290632) (lf 7852171301) (lf 7852171301)) (node (lf 106994141370981130044981282) (lf 140750642249736) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3162407)) (node (node (lf 117110136283283) (lf 7895990184446622285868) (lf 117110136283283) (lf 117110136283283)) (node (lf 4362592287) (lf 138004547862542) (lf 4362592287) (lf 4362592287)) (node (lf 13282128667113555558440) (lf 7969885260326791331908) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3416479)) (node (node (lf 303139) (lf 123156980039726) (lf 303139) (lf 303139)) (node (lf 57730333745221) (lf 140754334023716) (lf 57730333745221) (lf 57730333745221)) (lf 1144045712696983726) (lf 12080930868)) (node (node (lf 127554691580068) (lf 131954281152576) (lf 127554691580068) (lf 127554691580068)) (node (lf 119311441748119) (lf 1130537660177088582) (lf 119311441748119) (lf 119311441748119)) (lf 2056427) (lf 8855220867485170778140))) (node (node (node (lf 11074183301) (lf 7527046293573482151976) (lf 11074183301) (lf 11074183301)) (node (lf 65424633159703) (lf 134150821412872) (lf 65424633159703) (lf 65424633159703)) (node (lf 8929278100447367282850) (lf 1108015258624950284) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3408193)) (node (node (lf 5838921751) (lf 8855301941074556616748) (lf 5838921751) (lf 5838921751)) (node (lf 9371810785588483047582) (lf 1044920335634071572) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15906726091) (lf 8707908146763358076998) (lf 15906726091) (lf 15906726091)) (lf 1135014318951071772)) (node (node (lf 125906229436549) (lf 9371846808334429126708) (lf 125906229436549) (lf 125906229436549)) (node (lf 13758980235) (lf 1130537658029604902) (lf 13758980235) (lf 13758980235)) (lf 17248952557) (lf 13423370312)) (node (node (lf 90673421238059478307651620) (lf 13690847308) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5973401673) (lf 1062977065811017832) (lf 5973401673) (lf 5973401673)) (lf 140204310388959) (lf 8855355975473992138780))) (node (node (node (lf 13356032135) (lf 9297942731852075089960) (lf 13356032135) (lf 13356032135)) (node (lf 499755) (lf 10402267148) (lf 499755) (lf 499755)) (node (lf 15906676933) (lf 1153040261929697302) (lf 15906676933) (lf 15906676933)) (lf 3539279)) (node (node (lf 1543675913) (lf 9372026947921477763116) (lf 1543675913) (lf 1543675913)) (node (lf 97926681079912863791333380) (lf 882790749182656534) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 130307900154029) (lf 1153051262549065832) (lf 130307900154029) (lf 130307900154029)) (lf 1080971124227833896)) (node (node (lf 100617059360903) (lf 131953475846196) (lf 100617059360903) (lf 100617059360903)) (node (lf 1974497) (lf 138004682096688) (lf 1974497) (lf 1974497)) (lf 139104664461493) (lf 16107044899)) (node (node (lf 91277957943850287122169870) (lf 14362001486) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 2056403) (lf 140754334613612) (lf 2056403) (lf 2056403)) (lf 1157564758318907584) (lf 8855446047466539712540))) (node (node (node (lf 1543675923) (lf 112161460944936) (lf 1543675923) (lf 1543675923)) (node (lf 2056347) (lf 138005219033100) (lf 2056347) (lf 2056347)) (node (lf 16040927463) (lf 1153052357631524902) (lf 16040927463) (lf 16040927463)) (lf 3309929)) (node (node (lf 103364630364308) (lf 9371810776238875213870) (lf 103364630364308) (lf 103364630364308)) (node (lf 98531217785703672605851654) (lf 137999715532836) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 69826572574767) (lf 963877534184423468)) (node (node (lf 2751782921) (lf 117659958689846) (lf 2751782921) (lf 2751782921)) (node (lf 134704470319253) (lf 1130534361507938372) (lf 134704470319253) (lf 134704470319253)) (lf 140204310421719) (lf 7379454319987958022172)) (node (node (lf 62126769446953) (lf 131956428636256) (lf 62126769446953) (lf 62126769446953)) (node (lf 17114587351) (lf 972859988789870600) (lf 17114587351) (lf 17114587351)) (lf 3195149) (lf 7084324430306089467934))))) (node (node (node (node (node (lf 90119) (lf 783713201815928862) (lf 90119) (lf 90119)) (node (lf 11216124835161333661736) (lf 139654889193596) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 23623114840) (lf 91262686642184) (lf 23623114840) (lf 23623114840)) (lf 3293455)) (node (node (lf 12013723795) (lf 9298113868637915480104) (lf 12013723795) (lf 12013723795)) (node (lf 4094009373) (lf 91269867290638) (lf 4094009373) (lf 4094009373)) (node (lf 16040911047) (lf 972886377069330480) (lf 16040911047) (lf 16040911047)) (lf 3285391)) (node (node (lf 14966841503) (lf 8265042160611307880494) (lf 14966841503) (lf 14966841503)) (node (lf 963880284776317062) (lf 972867689868099620) (lf 963880284776317062) (lf 963880284776317062)) (lf 132507192090799) (lf 900815593925050414)) (node (node (lf 57727649128485) (lf 109964048269376) (lf 57727649128485) (lf 57727649128485)) (node (lf 1098997070630109380) (lf 140750642962500) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 140204310192311) (lf 7084324429206577840156))) (node (node (node (lf 1089541) (lf 116558836432926) (lf 1089541) (lf 1089541)) (node (lf 134702322458773) (lf 138001863180296) (lf 134702322458773) (lf 134702322458773)) (node (lf 1876131) (lf 1044953867785797640) (lf 1876131) (lf 1876131)) (lf 3391789)) (node (node (lf 810733704834072708) (lf 7822230229749414133804) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 8523341871) (lf 17181925390) (lf 8523341871) (lf 8523341871)) (node (lf 132506789388457) (lf 8707836088069808390212) (lf 132506789388457) (lf 132506789388457)) (lf 3506559)) (node (node (lf 1466531) (lf 819754093462863924) (lf 1466531) (lf 1466531)) (node (lf 119310502125765) (lf 891803996086911014) (lf 119310502125765) (lf 119310502125765)) (lf 62129722695729) (lf 13087719478)) (node (node (lf 11745468587) (lf 7896161336625625464904) (lf 11745468587) (lf 11745468587)) (node (lf 135804250415255) (lf 1044953871208480856) (lf 135804250415255) (lf 135804250415255)) (lf 1153060609606975724) (lf 8264961085922410414108))) (node (node (node (lf 1006706695) (lf 9297933724652820332584) (lf 1006706695) (lf 1006706695)) (node (lf 1107989974220161190) (lf 17181925384) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 7047258149) (lf 118753161773070) (lf 7047258149) (lf 7047258149)) (lf 3195205)) (node (node (lf 118208171532435) (lf 7822338316140471222316) (lf 118208171532435) (lf 118208171532435)) (node (lf 1597507) (lf 1130534358286712852) (lf 1597507) (lf 1597507)) (node (lf 68726792478797) (lf 1153051260267364422) (lf 68726792478797) (lf 68726792478797)) (lf 963877533244899358)) (node (node (lf 1368103) (lf 12080234548) (lf 1368103) (lf 1368103)) (node (lf 15906480331) (lf 107762541953072) (lf 15906480331) (lf 15906480331)) (lf 16443662547) (lf 13691805772)) (node (node (lf 129753983303844) (lf 123158993305676) (lf 129753983303844) (lf 129753983303844)) (node (lf 123709622509781) (lf 1130537662458789992) (lf 123709622509781) (lf 123709622509781)) (lf 9408965512754617893054) (lf 963856087936253980))) (node (node (node (lf 111062084173963) (lf 7379517376979811090472) (lf 111062084173963) (lf 111062084173963)) (node (lf 1548443) (lf 118757658394636) (lf 1548443) (lf 1548443)) (node (lf 1892455) (lf 1153040262869221412) (lf 1892455) (lf 1892455)) (lf 3473761)) (node (node (lf 729111) (lf 7822230230848925761582) (lf 729111) (lf 729111)) (node (lf 125908377247941) (lf 1044920335768289302) (lf 125908377247941) (lf 125908377247941)) (node (lf 139104127590605) (lf 1153056760375722092) (lf 139104127590605) (lf 139104127590605)) (lf 783720896249823267)) (node (node (lf 8486285992611741450374) (lf 864791189248278582) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 16309215443) (lf 17181138992) (lf 16309215443) (lf 16309215443)) (lf 1135041812513849524) (lf 16912769148)) (node (node (lf 130853629149350) (lf 16912449614) (lf 130853629149350) (lf 130853629149350)) (node (lf 794709) (lf 140753461534830) (lf 794709) (lf 794709)) (lf 3219847) (lf 138548935098396)))) (node (node (node (node (lf 1138821) (lf 98966650126366) (lf 1138821) (lf 1138821)) (node (lf 12148170899) (lf 16844439560) (lf 12148170899) (lf 12148170899)) (node (lf 1843417) (lf 118753161773064) (lf 1843417) (lf 1843417)) (lf 3473695)) (node (node (lf 1946329107) (lf 9298239969427482083368) (lf 1946329107) (lf 1946329107)) (node (lf 12685058221) (lf 107762541953038) (lf 12685058221) (lf 12685058221)) (node (lf 15503777959) (lf 1062968266563715120) (lf 15503777959) (lf 15503777959)) (lf 3195253)) (node (node (lf 1581215) (lf 963865983540903982) (lf 1581215) (lf 1581215)) (node (lf 1646665) (lf 1062939682415673380) (lf 1646665) (lf 1646665)) (lf 140203773485231) (lf 107214061289518)) (node (node (lf 7046832169) (lf 12885540928) (lf 7046832169) (lf 7046832169)) (node (lf 1761367) (lf 1044943975603830854) (lf 1761367) (lf 1761367)) (lf 1144050111280234678) (lf 8264916049926136627228))) (node (node (node (lf 4630585349) (lf 131951999451166) (lf 4630585349) (lf 4630585349)) (node (lf 1098977826827436180) (lf 138003205521416) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1892515) (lf 1071984262045827080) (lf 1892515) (lf 1892515)) (lf 3211569)) (node (node (lf 7822230220957683957892) (lf 9371756731943835041836) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 17114341567) (lf 85222083657748) (lf 17114341567) (lf 17114341567)) (node (lf 1080992019110461608) (lf 9003074065242245660740) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 878297595318222876)) (node (node (lf 88255274414891845003001860) (lf 9297978767246163886132) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 128107668906183) (lf 1044926383417786406) (lf 128107668906183) (lf 128107668906183)) (lf 141303419363565) (lf 12886237248)) (node (node (lf 15772016811) (lf 123158724870216) (lf 15772016811) (lf 15772016811)) (node (lf 9076798002144061571270) (lf 1071975468972752984) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1139548161054703804) (lf 864776895597117468))) (node (node (node (lf 2617368583) (lf 7379481348182792060968) (lf 2617368583) (lf 2617368583)) (node (lf 9076653868811560468630) (lf 137998641561612) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7852564517) (lf 1108015258624950286) (lf 7852564517) (lf 7852564517)) (lf 3342661)) (node (node (lf 118209782210711) (lf 9371864818334892130348) (lf 118209782210711) (lf 118209782210711)) (node (lf 1630403) (lf 140754333892628) (lf 1630403) (lf 1630403)) (node (lf 68726792233005) (lf 1153049062452035672) (lf 68726792233005) (lf 68726792233005)) (lf 774711499381112872)) (node (node (lf 88859811120685952352403462) (lf 116560312827956) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 61028197523471) (lf 118757658394672) (lf 61028197523471) (lf 61028197523471)) (lf 2007157) (lf 1597518)) (node (node (lf 1433647) (lf 138552156323916) (lf 1433647) (lf 1433647)) (node (lf 123159866687700) (lf 140754334580840) (lf 123159866687700) (lf 123159866687700)) (lf 141304358904001) (lf 1134992876326469660))) (node (node (node (lf 9887797112474035109892) (lf 7822320299542938452008) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1564827) (lf 129752774836236) (lf 1564827) (lf 1564827)) (node (lf 7047274535) (lf 1044926379994775590) (lf 7047274535) (lf 7047274535)) (lf 3162467)) (node (node (lf 729097) (lf 8855256906177794457646) (lf 729097) (lf 729097)) (node (lf 7822338331541218279556) (lf 1071941933532561430) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 9298240007368016167084) (lf 810742495423397932)) (node (node (lf 26940786663461) (lf 109963377180726) (lf 26940786663461) (lf 26940786663461)) (node (lf 1744981) (lf 972885282054144068) (lf 1744981) (lf 1744981)) (lf 2023543) (lf 7822131141761518780444)) (node (node (lf 35737416622125) (lf 9371954912317672259668) (lf 35737416622125) (lf 35737416622125)) (node (lf 696397) (lf 140754334679156) (lf 696397) (lf 696397)) (lf 3547567) (lf 6715371534432717832222)))) (node (node (node (node (lf 1138823) (lf 100066161770526) (lf 1138823) (lf 1138823)) (node (lf 8929043885775664726162) (lf 137998775795720) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 827427) (lf 972885277557686280) (lf 827427) (lf 827427)) (lf 3227941)) (node (node (lf 46732801187861) (lf 6715398563727063498796) (lf 46732801187861) (lf 46732801187861)) (node (lf 16980091053) (lf 127553751547918) (lf 16980091053) (lf 16980091053)) (node (lf 13282160193960349040712) (lf 1108015258624950320) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3449251)) (node (node (lf 1843357) (lf 116559910174766) (lf 1843357) (lf 1843357)) (node (lf 57730333745223) (lf 1130537657895387172) (lf 57730333745223) (lf 57730333745223)) (lf 1080995317913796782) (lf 1135014320159031342)) (node (node (lf 11342758052) (lf 8855401031261475225664) (lf 11342758052) (lf 11342758052)) (node (lf 1540295949653041174) (lf 1071965573368102982) (lf 1540295949653041174) (lf 1540295949653041174)) (lf 2072827) (lf 7379481341585722294300))) (node (node (node (lf 2483200005) (lf 6641602578033813061672) (lf 2483200005) (lf 2483200005)) (node (lf 3691307031) (lf 138004547862536) (lf 3691307031) (lf 3691307031)) (node (lf 1990851) (lf 140753326931976) (lf 1990851) (lf 1990851)) (lf 3440955)) (node (node (lf 3691175955) (lf 7527136367765052981292) (lf 3691175955) (lf 3691175955)) (node (lf 12819226783) (lf 1130512368053829652) (lf 12819226783) (lf 12819226783)) (node (lf 1080992018976014504) (lf 8560262136579375169606) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 1080971123422527516)) (node (node (lf 125906229469349) (lf 900818886755680308) (lf 125906229469349) (lf 125906229469349)) (node (lf 15638143177) (lf 1071947981182058534) (lf 15638143177) (lf 15638143177)) (lf 17248952559) (lf 963880284506996808)) (node (node (lf 59926672416805) (lf 139651399532616) (lf 59926672416805) (lf 59926672416805)) (node (lf 1777753) (lf 1130538760896692312) (lf 1777753) (lf 1777753)) (lf 141304358953199) (lf 7822320292945868685340))) (node (node (node (lf 4765048839) (lf 8264925063722461151272) (lf 4765048839) (lf 4765048839)) (node (lf 532533) (lf 137999715434508) (lf 532533) (lf 532533)) (node (lf 15638241477) (lf 1153040261795479572) (lf 15638241477) (lf 15638241477)) (lf 3293511)) (node (node (lf 963870386419851410) (lf 1135001672419491884) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 46734412161093) (lf 1130494776001740822) (lf 46734412161093) (lf 46734412161093)) (node (lf 132507057873069) (lf 1153052360986968152) (lf 132507057873069) (lf 132507057873069)) (lf 900812289282998307)) (node (node (lf 100616656707719) (lf 123157382692916) (lf 100616656707719) (lf 100616656707719)) (node (lf 1974477) (lf 129752774836272) (lf 1974477) (lf 1974477)) (lf 139104664576181) (lf 14362894422)) (node (node (lf 25841409253391) (lf 14227767374) (lf 25841409253391) (lf 25841409253391)) (node (lf 2056415) (lf 1130537662727225452) (lf 2056415) (lf 2056415)) (lf 1157564759124345024) (lf 9371900838335818137628))) (node (node (node (lf 43433863667727) (lf 109962437656616) (lf 43433863667727) (lf 43433863667727)) (node (lf 2056371) (lf 134150821412876) (lf 2056371) (lf 2056371)) (node (lf 7986798663) (lf 9002983976757023670310) (lf 7986798663) (lf 7986798663)) (lf 3211625)) (node (node (lf 1269899) (lf 864786791201767470) (lf 1269899) (lf 1269899)) (node (lf 1630279) (lf 140754333909014) (lf 1630279) (lf 1630279)) (lf 9298240007367613317292) (lf 94568939372588)) (node (node (lf 3288670247) (lf 954863182198456374) (lf 3288670247) (lf 3288670247)) (node (lf 64327135043605) (lf 1062957274601717828) (lf 64327135043605) (lf 64327135043605)) (lf 69826975031351) (lf 6346436651858344083484)) (node (node (lf 35737416605737) (lf 139652204838996) (lf 35737416605737) (lf 35737416605737)) (node (lf 1024029) (lf 891794094777597960) (lf 1024029) (lf 1024029)) (lf 3293449) (lf 92369580261406)))) (node (node (node (node (lf 1204363) (lf 8265060166213724373022) (lf 1204363) (lf 1204363)) (node (lf 7852171285) (lf 137999849668616) (lf 7852171285) (lf 7852171285)) (node (lf 1892581) (lf 972886377069330440) (lf 1892581) (lf 1892581)) (lf 3211559)) (node (node (lf 99516339626117) (lf 8855220876281263800364) (lf 99516339626117) (lf 99516339626117)) (node (lf 8523358271) (lf 130852286480398) (lf 8523358271) (lf 8523358271)) (node (lf 13282160193960348811304) (lf 8560181070686570725444) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3359103)) (node (node (lf 319523) (lf 9371954891426951331886) (lf 319523) (lf 319523)) (node (lf 48933166948361) (lf 91269867372582) (lf 48933166948361) (lf 48933166948361)) (lf 1974385) (lf 13087703092)) (node (node (lf 15570641062) (lf 9298239982621621616704) (lf 15570641062) (lf 15570641062)) (node (lf 122610110881991) (lf 1107994370387132486) (lf 122610110881991) (lf 122610110881991)) (lf 2072701) (lf 95667980976156))) (node (node (node (lf 13221666949) (lf 774711500119310376) (lf 13221666949) (lf 13221666949)) (node (lf 93696104730988573316399126) (lf 138005084798984) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1876069) (lf 140753326931980) (lf 1876069) (lf 1876069)) (lf 3473729)) (node (node (lf 30238650327059) (lf 105564659515436) (lf 30238650327059) (lf 30238650327059)) (node (lf 1581121) (lf 1130531059751780372) (lf 1581121) (lf 1581121)) (node (lf 15906726059) (lf 8781695123058330501190) (lf 15906726059) (lf 15906726059)) (lf 1144021518205829148)) (node (node (lf 8412526040113757855906) (lf 112162266251316) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1053954476615417994) (lf 1107976778201088038) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 17248952553) (lf 1135017070347386952)) (node (node (lf 130303739125925) (lf 1135019264605536332) (lf 130303739125925) (lf 130303739125925)) (node (lf 6510288981) (lf 1130533264412213352) (lf 6510288981) (lf 6510288981)) (lf 9445881521099734106334) (lf 112160655638556))) (node (node (node (lf 108862792450183) (lf 9371729708147047514152) (lf 108862792450183) (lf 108862792450183)) (node (lf 1414164371881738282) (lf 16844718092) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 15906676901) (lf 9076861016248450646038) (lf 15906676901) (lf 15906676901)) (lf 3490135)) (node (node (lf 188437) (lf 138550008840236) (lf 188437) (lf 188437)) (node (lf 97926681115941660810297348) (lf 1130511268676403222) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 132507057823917) (lf 1153052362060709992) (lf 132507057823917) (lf 132507057823917)) (lf 11274616867)) (node (node (lf 127005875364007) (lf 9298239976024551850036) (lf 127005875364007) (lf 127005875364007)) (node (lf 131956429390024) (lf 134150821412912) (lf 131956429390024) (lf 131956429390024)) (lf 139104664330421) (lf 16107724912)) (node (node (lf 131403384971431) (lf 15033172046) (lf 131403384971431) (lf 131403384971431)) (node (lf 1728667) (lf 1099009161364930670) (lf 1728667) (lf 1728667)) (lf 1157563658807279808) (lf 123155772080156))) (node (node (node (lf 1234013787166769171) (lf 9298077839840896450600) (lf 1234013787166769171) (lf 1234013787166769171)) (node (lf 9224227824150015983770) (lf 17181925388) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16577798375) (lf 891820483057057840) (lf 16577798375) (lf 16577798375)) (lf 3342697)) (node (node (lf 1302559) (lf 7527172397661583638574) (lf 1302559) (lf 1302559)) (node (lf 98531217821732469624815622) (lf 882795697320525860) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 62129856700463) (lf 1080971124496269356)) (node (node (lf 7046766631) (lf 9371909859828724056118) (lf 7046766631) (lf 7046766631)) (node (lf 134704738771141) (lf 1098986071620747332) (lf 134704738771141) (lf 134704738771141)) (lf 140204310421687) (lf 7822176177757792567324)) (node (node (lf 11215908654132681343016) (lf 138553498501216) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14967038111) (lf 140747554865160) (lf 14967038111) (lf 14967038111)) (lf 3244301) (lf 7527046288075924013086))))))
set_option maxRecDepth 524288 in
private def p24015 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x90c6954e2f8b4615926dfc2c9088a36fa714c2cb1c5102262a383e501120db216fc2c905bd38b608f814c9bf7047c2378dfa9bbb047c70581db1bb938ae2db858a9bd3116c6f44e2987260bfa6e6c11f1b99389e2378de09c4b111423485250935388e2218db29c4312ec70fc5b70a25387625e83e49c3719f42fbc6630bee0182690c05d1a41386625d8e178b4613b26d4c5f91b52126a70acda90bf137ce293849a87570eac6f94db780b636da709c48106130b3c18443ad859e016c1d6830a86130c3c18446818d361a02300c6990c0137de0dc8449068637da30ec11f0c39378e22b83811bc5378608f81791bc138462a2858a9c1f0d3c7008e0a9c0b0e4c7024e0d88a612ec29684f09c1711cc1a782fc9c1301dc6c34e078862145a702c2cb02fa11ec70282371bc915b6091856c9bf336ec03d469180ae37e2302c6550d22181403c42f3859a0bca702cdd105fd380e17e8e0180f636e432a4dff8842145a316c3db07aa0eba30ec14b040a18b430e4dfd84ca078a6fdc237029937e66ed8dd11b3f047c6cf4df78972134a6dbc481059e0cbc6db4df5885a10bc0124dd19ba2195a6f9c3a907c934ce167847f065e34ca34ac04d1bb519c634d8671083915ee23b82cb04d60e5432b857b0cc61a520b4c12302d137c608f804b1b3f11e46cf4def897613c26f6c2c9005e0b7a6f5c4bb0a2d372e6e585a3034e340427b4de3859a378a6f4c5450b46158a6c7c1af04fd191e6c786469bcf00bc6e44de3807e378a6f2c11f08f605326f1c33505e537860e8814a9bbf0b2c08f847b029a0bfc11a838f0b21377632b8dd10295376e165847707220bfa6ecc41107a1375e006801d08c20dfc1794dd5801a00646e9c3810151374633186228743110424e439d87420e741f24dcf893a0bf46be86749b9b074c0a54dcb8b4613bc21885629b930b24226837105bd371e2c6850f0879371602e86a09b870d841d94dc18a8a118421e4dbf86e60b7a337c2cd0cdd0c1611e830484d711dc1ca82fe849b198c2fb424b849609ac1264dbd88aa12ca6b8c11d1ae10c1608f83049b7718846dcc6910c0936de1d2830a9b6b004400680d28cb7003406a430588de014c0a64233859e0c12117c23304c608ba2b6c05d0cb5036e19984570959035e06d801901ad159e04080a689ef15b4211856689e713dc21084f29b6711b424e4db188ca05126d7c37b07c936b615882449b57020406a4da98c7219fa096c11d006606ec0964da7810202b22c9c0a30459163e2c7842b0b251a961568d248c6b1a9434b86349b4b16342c582430761368e1b1854c8d1f1a6c3474da1824a06a40124d87809a361a6cfc2390299367600d843c9b3711ec17ec2cb05f93666165805705fd365e106827e9b2b099c13c81c29b27048c244843c98e7012c0268c729b23146c2f8461580c218546c7c69b0be518c634886309b1b126c6c5c14b1b13146c33a462d8d3218b26c3c2cb05fa194603086510d3217c26c2c1a703c52b2e10d8aca9b0710f42cd854907c9360619a84ac9aff11f425742dd85920b726bec6990ca135ee11c88669af304740964d7783c6145a6bac47d0959151e2cd85469ae717fc30b45478a8e0f926b8c21b088e00dc0974d6f888a0c7424e4d6d8abe16aa6b5c081015135a620082bb0b89359e2cc83fd0b0e170a6b2c2a1017204026b1c2a500ee040a142c29b050935862ad8555087916b615785c48163165c2d585ad0a8a116c21e40ab8156004405845e7807e0bba2f2c00b0bce17926afc4c1067d0c3602d830c9abb33c4332430d859e0eb4245830c9ab70ae42e34d5988ae0bb26abc459032a12c26aac52508d2127a6a9c447025934de1678d368b830ad42e04d5187060f3a699c3a3061500261bc83e4800300240008d329a9f085413f4d4d841a091a6a5c03f01590a1614282c09a93007c06a4d47810203622e3c5990b8d0c1e16783069a8b0b34090804100492a865508a9f07c9350e69f86769a83119402082f08c9b198c3264d3f8d36185269ec5450b210c1e1d2832b060d34ee1968d39890234b269bc3a506560c2a69ac0810c3700f411380ac8bd717ac30d406781ee019a699c445093a345416f46618d0e1982698c2cf060d34b616783088d430b3c696460b8d42182a307c4f903d117b62f6860e9a5f12ec2894d2d891e0c22695c48d02d105ae091816a9a53021c0694d278102034a350c6a10cc9026e050809b004934960d381e89a470b3c1864d21859e123c1864d1f89f2347626285289a3719242ffc6910bfd1a0e34886829a33165c2d6469d8d36191a32dc48f02d117b62f6865a8c4f1a74313465f8cd6197a68bc64d0cc618622e0c5990b813456323869b0ced1a2634485289a2712142894d11834e0792687c47f095912de20f858c896b12d420f84b69a1b10ac21885129a17107c21085128d3f14ac344c69f0d421a22684c5290d1717b43454d07824a049c13f4d05834e0722677c4fb19dd340e2cb829709d616ba680c131051e070a67fc2d105a60f9267ec20d19f7069c147827e8cdf118417946438c26146e34c861c8a331464214851a8bdf17bc321462b8bde18aa2f1c5e30cde107267cc361071533de31d8cf58d42182a679c6a70c2319ac3084cf18d421a7a677c29f0b6a33b6160869f0d4218ea675c29d020133a6261827907c9) (ReplayFast.packedGroup 6 0x17cc2f8869d1afa0b7c17f836f071e339c20683ce81f730d462780470a3e03ec0b6856704c63aec6628ec5186a011c7508c6900821194763833105e53b1e61a83811d3d3aee1318ebb064e3b1275fc4471d250bd6232804105e9098e0b6851f186a32c4190802f04c53aee02e8399091234b2757c32b1a59159e2b3839881f7313c64b839901f6159e66d853319cd03ee28f8c350732122402381911d5e03ec634802d1d423314696830f04c73a2403040fb986a03ec0b4c03d1d3d03ee1cc848902ce07840b48c351d76098c12480e918b203ec11285669d1309347444eaf986a01647574ebb8732122461a8bdb17b207840ef827f01c6317c02c824102d13a86236831b005a111c2f34e999d32317a670c44708d214947458e92893f00a4023806087333a8466d8ce11d763afc126867d073233847508cdb08d23a5424f4ebf986a3afc0238c4e9d8b3b046694ec3874a0c9c6ee4ec181de30d275fc399186a30f40148e9500c13af602082f28bcf36a4030439f9a2a0b721ccc39f0732317a1cfcea119b630d418d8cc506460c1c6694399861e3a8466d8c35063633141918cd3064232c45ed8bd901ba31641c0840f0bce0f341a2839f07320f9275dc525192d3ae62228eb49d6f00fc3374eb585be0fbe1f782dc9b9b11d46e64ea1989e3a8461e4eb388ea19ca754c21d1d513ab622a84ac9d4330d464b8ce103aa011c74a802900c63ac42f8860100f60d3c7508eac9d6330d403080ef01c603a46698c5f18b236dc6f18cc5062a32c2756cc351d5a3382757c0e318bd3ab61a780e3198a317c755c05b1a713a7623a80291d393aa6227812e9d4f0ccc2584ea58676130a751c20d04913a861968cc49d3f03a462c4e9d83b6018474dcd9102953a1602c8e849d33038c61a4e97891e059a74acc35031a325a73bce7707a13a4e01981b51af13a461c7830080a7014c11b8e2c9a8700ec189812f1a8636ca73cce790ced3a3e20f8d2c9d1b11640a04e8b9a7e19dc24d4e898cfa1282743c37305bd39ee2928e7a9c8f11f47234e8589061164741c16902ce050c67e81409d0311940a14e7f84da072273ec465028139ee71c8ce09cf334fc0974e77881a339a73ac46f0302052a6fbc5b71bed0b6e01c82da9c530864055464b80aa38a22fec48d048634f22bcc5431b9215e42fe864a9ce70aac1624e0180a2382c0ea8e009ce312340b34e6f8af217f433d4e6d842a368a735c1af0879373e23684451b9d39a621484ec9ccf345424b4df9890a37e205ac0b50bc9346e2248063006a06e40388d1b05b9394e3008e529ccb03fc731c4050235398623e84530a5a12ba72fc453095d0b6e1b982da9cbb0ad413f4e5b890e348a6fdc0531bf519ae25d866a9cb302740454e5788861272715c5451c55395622682de9ca702d403c4e519c5a374417f4e4f87020bca726c87101761fc2725c1d10295378623d81d11bc136ee0e88dba9c9302ec1804e478a6612b2708c47f1c21391620a82dc99df07ec67744a18942105424f4e438cea125a337c3850cdd390620081089c7f0cf40334b0596062c141f24e3b99ea040271ac04f03a211bc0a54e33888a126a6f9cdd11bc924ce22984ac925324cc12989289b3737cc6cd4e2788861282702c45d05e137e6686858a9bef34347154dbb80f636ec0a54df38cb218940a54de19bf2053a6efc23501ad3776247830a9b97015c6ef4dc788b6372a044ccff011137062428dc69b4b12346d24d8d88de36326c5c4411be536062378d8a9adb11bc7194d5388e637722bdc0550af533a602b8e048d371674674469980b238d234bc3171c451a4e0238e268d0f148c6fb467380963782335c2cd1b8109ae165826a8cd304746a946638b2e35b232bc4571b0104ae08e812a825f047409742d985920b6216dc2c905b50b8616482e0829f047c0a74149823e052217fc2cb05fd052e08f814a85f70b2c17d430185960c0231cc31d1c7518de33586688bf318e42fc45e98cc617a2304c6630cad181e331860680ff1a5c03f45fd8d0e1a4a2f0c69b0bf9002e34c800a883b19cc20e425f8c6e097a03fc60900fd002e2f0800a8bd317a40054e3d890e08ca705c0511c15379602b8de48d2b0c6434a4db1824236c26d1c59b1b4504b6225812c9b37015c6cd4d5f85a2357a6b8c18b1ae1179e16685e68b5b16642d6430780b60c1a6acc2cd1ab134de02d8d369aaf120c6ab408b81ea022a2a6c59b0a9906c609281b08b7f16642df45c38b32170a2e2c5990b89059e091816682cb048c0b2433f85a20cfa07ec0f101f905160908144828704840a1413f824204fa0a0c12102810bbe16682ee85eb0b3417a44c38b3a130a2d5c5970b5516a62cb85a88b4f165c2d3430b859e0c2a10bc127042d0db6169836c821303cc08445af8b2e16ba178c2cd05e10bb616682ec9a57016469543ad89160eb26b3c2b51acd35a62cc8d689a830b346a04e3184e609b41234d6f86c20eba0e6c31d1add0536237811f1c6205320e3c1c704ca07326dfc31d1b7d38ee01c8dbe9b1b05ec6c64e39890e34b271bc4bb09d933f61588cfc9c6b020471a46258c7218926f9c18f1be537ee0bf8dfa9c6b090c06c4d8b82f6047c6aa81d31b1538ae2428e2a9b1b047c0e985251b1936266c4849a9adf00e46b78d151b7d38ce0bf8d9f1c63362424e4d2b8246)) (q (ReplayFast.packedGroup 6 0x33607b80f51a8a2be407b80f5059a00946a2826f019a2a140e886e89ddb03dc07a82cd004a1b346a2819b086a10bc13c826f0a6a35da775c26704f207246c680f501ee29bc5998eed004a0484213842f161e06d40b786cd1de22ddc1948b931de63bac30f8d3f1d7e2ef477ac53509593bce090833303350ca6696832903353bc6133827903922ccc0908b0f02de29bc0da86cd187a184c28d8eeb172634ec0cd4eeb88f6015c7754eed84ce09e40e48d8d166629bc16682cf16ee2e4c01a847b00ae3bc458781b508a205bc6bc8eed0c253bc659982cf1726015c23d82cd16ee00d4212814102da28d418a8eef80c217c4776c51b1dd7392c54d4ee78922067a6c6c0f501ee048c01282cd059e10946c68a6f16ee2e4c01a8ee7161e05040b68195146a2ef41908ee9809a11b4222820b00c13b9e770818514693b861668b7708a200d41678b93146a0c547704ee5809a01826c6c3e3059a0d3416786f1036e112c37a8d8d14c2298c01d8ee514d6149c2368313030e3a2c3344ee587c60b341a681b70dea363424482670a6a1bfc26487030b5e3ab419b8a091dc703bc5334d8d836e112c21282cf059a1224133803306862dac6c68b730a6a1bfc2648b870e0616bc2d28ead02da0c3c5128ee1809a18526c6c1b7059a149c37f8537170d1bc621282cf059a36340dc86f506862bfc5b58141032a28945b9831b0a4e1bc41ad86fe9b1b03d40788a6114c62954224814102da06545048a6b005e0c84293846d093619dc34e82df06de03a40548a4c8ddb29cc537844104ce09e40e48a5d01ea09bc07b8a5903ca074c37481b714aa04846a2802514c20b3c531805706263632374c0f501ee1bb437480249dbf06dc52a45f78cfa00bc02685f69dbb00f450480e91499198e14986629db7117422d83869db31674260c4c107c90336092812303c5031e06380cd00493b5e0ac819a83d7089c0f54ed5835a07a2769c5570aba10f2768c60b080d37be2988dee9d9f05440f344bd897a0cfa766c2990b5507ae231814483cf07ac13681e69d9314347644ecb9c620792764c2b90b89022e1b4808a9d8f0a3468c4ec589fa16d615485b48c57117c0a041dd83ba18ac1a84ce583e23392314c1dd0c2218a2760c46308be16ba75ec2991a311a2614f84fb0d11137e0ae8dac89af137c26b843c8cbf0a7c2d943978cbe0e5a2e8c2970ba13aee0d382b903d13ac61548e4e9d3f120c2564e9989fa16d274ac131032d3a16106822c9cf711741794e778ade02cc12546358c6a16ca728c46105e10596244816499b705740f145d18ba2336a727c4fb0b69381e22f81429b7f04c467385a30389339e098822a99cb13f43444cdb89c63462272c4e503911a2634485b48bdb17b41a849f1891608ca4d8c5030b690f064d883c113e1334e26787e4998b15dc2d9462b8c56197232fc65f0d4d32c619f83e4995f0e2c1c38c97807e381263dc38309ed31a6059856f0491317e0a881e298b3227c28188dc9377116409f48d391a626ec03587ca9103220403b8858989f016c6984c3d88a23a4a61ac1831d252f6e22a8457195d2f6601d8ea91a2e3722337c47b0295185630a8e928c3700bc03040838106085a2edc02d0c2a3afa2d2c47d0a6612ba2b3c3fb0b850e6629a84b0864f0ddc72a408d871e08d472840858bee188a03fce95010a31ec74c807f08f611bc6628cdb00b634ea03fc08d186a313c023807f196200bc03085f10a36021463d8e4b192d023604685f10c02146c2f98c3500fe32c41908cdb063e334c18a8cc51b6e317c01782c9010a31ec08f8c4f008e325c61e81d104bf018c0a481d780f202fc2f2408d80fe32c461a832119b600bc62780471d6101fe61e8327007e021463d8c4f186a01fc66d818108de075c3378ce5088602346698323093e082e70a849c811b01fc66d8327007e075c3378ce50886021463d846f186a0604627806307020bcc1778465068231a4105861f0119082e61a80290bc234fc037812f01f238a20ebc30f03ad07662158e0683af021463d8c35189e01fc66d846f0302127c2f8851b011b19cc64b407f86660c9c6f18cd3186a159c6628319010a31ec23d82cb08ae0e6423e8c4f00c600a401f808d023e011c17883410a6a12c40b6849f0be617c42f085e50a3635f4038806f02963794325828703ae0764105807f04bd159e19383291bc6334c61a8d3900b6039462f43279d3e30d2131c02b063e3a1a095c21b025507862328ebc82d314d406d4085986a325c0c6816918d200b40428cdb189e011c75885f31a7e03bc0748cd318b2378c65884511d2630f20b4cc35010a336c5ed8bd9032a3a640b48e8481f700f423182270285021661a8c97032203ec62783990912011c5ed8bd904c6331402e8309064e32c401780610be61a7469f8d231a5a0cac6698dbf1b9231646728ce70ace02040428083076616ec204851903c2077c13f85a50586176a2b3c445186a00bc16f836f0322186c6348ebf18790c9e1318cc5186a313c64b80470732122402e8309186a06441938061049a19f425083251cf50c9e61a8027005a00ac6348c5908ca3b141938e4e84c730d47608cd304c632c42b380291879159e61a831b08da313c0238c97032201842f88d7d05fe0e3c1988e7684c73b04669846d186a0c6c64b8191189e011c017844500c2) (q (ReplayFast.packedGroup 6 0x3bd2268c02709a214ce23e816889a30d0c225847d0a6a3ab40c2830f065a18540268b6a82d706e4066826704f207241f180f501ee05ac26881971a8a00f41a688cd06861b0a280c8a9099222b2268c16b037201cc133827903921344778850108aa169458d450188fa0f8c13385af108e2c6c2998845099220f41a6835308ae12c2268c07304ce09e40e483e301ea03dc6a28459069a06e40c6850082d706e403980cd04ce09e40e483e301ea03dc0c684d102d6351422c834d0a0320f42d28343170d05ae542806302d513460ca8073037203340138a8500c614d426885f30bc201c41a18aff06661402268c047031a009c26880608a030d041af8413163505ae0c681b9004e14042f985e100e20d0c0b546cf8686346a342c6850c9a0b72357c5410bc517a669f862e8b3f28940208a1880e709e413781e900e511c619b8dbc840f03a455a416b95fe00fc0748aa880e71abc0b582071432099c13c81c9019a01cc2918ea708e2068428085f50c6201d45424501804e0f8c1ec83df09a20184026804901de2c145688db7160d134607480ef01c62aa45838ad1007e36dc57f8315160511c641a81d51509081e50c816d1de206440b38483161505ae357816b02da3bc40c2818702ce120c518416b82d6099c13c81c9019a1abc03984b91d4e148c225812d0c2e1a0c269863109a2081c1a08ea704ce09e40e48471057e03c4079835d023511c615f859f01e20f6413788d318b2171420985de82d7099c13c81c9019a1abc0398ea707b20f8c1ef869b004e2954504844b030a35e4309851b0bd205ac52c804b1b9905ae25c852314aa112c01381851af234fc33b8613023a004c00a826704ea1b3c535848302d6140453082c908e2178c2a0843d08aa129c53b822b043a22a2238c47108e629ec5318d331dc5140652a811d002600541338275007e115c5268229087a086c2a086ef112a178c238850114f615fc45746cf88d2126c190831b064629845318a67007e3b0c52680dd14a117a6133827903923b7c41a407583aa0802039cea7162628e4039811d14e6009c1f180f101e6061409686cf106a1ddc3f6861900ea2b1401f834d16f60d0c41e407594e62a7c0318075011e17a2039ca7302da04b430b85ff00e600fc51c86f181d22b12039ca73004e0f8c079834d16f60d0c44c87ff07c60f641ef807100e62a82357c0cd04ce09e40e483e301ea03c407b8d45007a0d343578b7b14e628e4562834303721e24378813501262292378c83d02f2064459b8bc10ddb120c0b346af87c603dc07a8d45069a0334133827903921abc76e81b90dda0d0c44c86f711320f641378167091a171c467850311891bb60dc8523144a1ba45918167091e120c5b58b730636064441d835b10891ba60e9817910691abe01e80f701ea351401381351dba1abc51286c381d22ac2360c3a304911abe0dc80f10686112434388990f12229434281d30c9a0b741708097155a28440ca832115790336133827903920f8c07a826f01ee033436081210252351437c8d8d004a0d3416786c30d5e06e43788a7314c2298c52c86ed03ca148c0e98a6b0e2612ac50483150e151abe16783e3069a09e4078826f14de2f445bb8b930dd2079459981d30e1a01ac35746e988e600d40b68195146a2ef418a804d00c2149470a8e328d87099c13c81c90d823634066826f0d862f4438b81e90dd11c5e0ea8a9a8d87099c13c81c907c603dc07a86c11a8a0d3409080251b1a04a4066826f0de2079436146c1819a099c13c81c904de1b0438b81e91d4e03d407b86e91dca1b0c5e88b0f03a62ccc0918025085a059c0b68ee08d871ba407a80f70dee048c01282cd0d853b963748a731dbf07545244ea79d4e3b7c53747178d820334133827903920f8c07a826f01ee0d3416680250246079437b86e91d4e1c5c5374ea7836a06e458746f78dee07540e88b368def0f8c1ec83df150e1bce0e98aa08d830334133827903920f8c07a826f01ee2d5c52e8b5b15f61bcc0dd834d059a009409181e5163e1ba4194c1db15150336133827903920f8c07a80f701e603345ab8a5d1b1a2bec0dd86f3069a0b340128123085e1b0458f8ea702da0ca40968b4b0c2611ec02b851b02961bdc03b8a8a9d4f048c58f842f084e1b340ba8b530a6a3a9a379cafb037603d407b86f306862d1c16680250246109c58f82f1066628840cd81730d99363652e8b5704ce09e40e480f501ee04846a286f9004a2d1c0b682cf0686112401a8b4b1b1a0b743278a210bf23b926c6c31514411c5e52c8a4914aa07440db86e88df303d407b86f8819b3bac13382790392363407a80f7019a06dc0dc8a55024200940dc80f701ea06dc52a8d4507c60d3452c827904de078c524871703a2133c3864717886610b452c827904ce09bc0f18a490a2e074429b8d190e2d1be60a08121084a0092066c26704f207246c68eeb019a0f8c1a686f88de703d407b86f30dea009237cc27901ea09bc07b80f303c61ba436180250dee1b0477686f28d8703cc37c86f50d863bb603b8a8f06862922066c26704f207246c680f501ee0b346a280251dda0332778cef102de061450e4ef195f205e450c4eed8666066c3668eed030e05ec57c4eed961605bc59740cd84ce09e40e480f701ea0b340128d8d019a3bb4217842702da061c0b78399165d) (ReplayFast.packedGroup 6 0x11742cf42e588d61272066c0cd16a60b940c98a2085cb03345a985390bd62d3c039827904ce193c1878a2106420c6c5a38b4b008200fc1a581c3155e0bb41bf82e5085213d4278853d0b551b6607a80f3074a0352327c0cd16a614e40138b4f1442193c36c80608fff04ec0e146d9849a19f42f98d3f0db22d1c222849d08d211b45ad847116951b66020803f15f635c4557464f809a012c0248b4b163e2b642478d368bd714e40138b4f019a2d4c039843f083e117422f845b168e2bec5af86d91442010c19087ff06de0b7c32785eb1d511ffe5a98a2106422bec07887ff0c3238a409747ff849a01840268049169634dc56c46d983162bea29cc0f701ea2d3c29c8025059e2d2c0668b5300e61c5c5a38313144201342228a5d006a1ffc1b782df0c9e17e40c980608d9b03d407880a88a7301cc38b8b47019a2d4c52e827904ce04840e185390642288229ccb5302422bec0918b1f02ea03c40cd86d90d9a14e435647ff81ea03c451080e901522aba38bc45d0662167e1a582f0819b033419a807304c6167a36dc53b095914e603583530db50cd607a80f71be90336039845314ba09e413380cd168e0cd40b68a210e2e2d3c18f853b0ffe226421484f1038600f429c48998a76397a3ffc53b08a61ffc1a984b08fff11f4241848116b62c7c5a5804b1516018c0ed8e0e8e2f288419a807302da114c29d83370962120c0be8b1e8d5f013418f85f30be21a746be8de71bb62d7c2a28b628d3703bc5104335866a167e51080ef169d14e60758aae866b03345a38a5d066a11f4241848116b62c7c5a58a2100ae0c5474e8a8a866b01cc131c4530a760cdc25640cd80e6114c020803f15f628840c48263066a14e406684ac8a732abc51080f308ce11f4241848116b62c7c5a5804b01ba2b640b4838f1b6a08d46f286230c120c041a78a8a82d708e4430416981ea03cc06a40cd8a722d9a039c0cd00e605ac5a3804115f628840c4826704f20724066807316ae29740b58b4704c6010401f8aaf004e05a45a98afb025a18641268a210662167c1728b4b009a0c6c03042e59a6e0b922cfcb5315f604b469f867708962884233859f06362d2c2388b5b0bcf148424c459f95f606ec51080f501e620ec06e8ed701a62b620b4c04115f62d5c52e812d0c26146c01f8aaf1442004c00a80f30b3e05a45a58483163e379406e82351b6a2b620b4c45715f62d5c096861308960474557859f169605a41658b5707c60f641ef869b16b610f425c84730d5d167e6db82e581ba2b62131ca21007e0b94557416b80e629745ab80cd02d606ec1318afa85cb03ac5a7416b80e603340b58263807a28840748aae82d70f8c16a834d00e629745ab80cd004e099c13c81c914422bec1a18449031204b441e86190342193416e830f062a34e45a5407380e628d403980cd04c62ddc0138a6f05ca2c3c01e816a88e30cac71c42e5830a30f430c824d05ca2ef42388b93009a0c5403042e5830a30f430c824d06420b92238c185187a18641268e1305cb127c54d4263807e28d40b5c0e9158101ce13180cd00e605ac5048a2d05ca38e451485e70686167c512844b08e234fc33b85331462149c0c3846d062e126a2f3c16b00e6033413382790392282413182e51c7228a451681b9004e179c2cf84710c2e17fc506865780c601c22f3c3e305aa0c441a688c085cb03340b58a0907c6179c16a8343069a0b922f3c30f0b3e28942258333064a28c45148527030e11b4745812c85cb0c3c066816b04ce09e40e48a090372283436780f10f12289401f8a1105ca0254463426382d6099c13c81c9141206e41f180f104c60b541a1834d0f12103c1f688c884c70334039816b141206e4013859f144a047401f8471066238e451482cb0a02283403182628a0301445064471889630d2131c7ff142105ae03980cd004e05ac1318a63090e11c45358527088206442f385011a7e34b433b830f0941179e01e8a4d090e34b419580eb14cd11c60b582631a76298a131c16b00e603340138a490bce29ac23e818d04c60c5418c8a6114ce14d432b4263804e179c535804d00c217cc2f8869d1a7e146c2388263032a296423d8e4a88e32954225850084c7009c07a80f71a8a00f45308a4d0892098c1938a6708e229da280cea71af229520b5c073019a009c1338279039205ac2808717152e179e02685270882064418d846d0bcd1c5e02682cb0372009c031870d0e2e2dcc020803f16162af408e8185025a1ffe3098617001617fc047806c8e2f0c54367470d8a4e11040c8831b08da36a424f45018a0206e45c785270e1a00fc103470d87c60d345b583430642232c1ad88c08ddf0d0c19082dc8a030f8c2438d2d061e0c941a6850103722a3c54b83430a4e0d6c46545018d9e1402361cd91093d14065b9852703220dd6744849e82d705ac0c2844b1d2618641268073019a009c69d83750c2a127c268c04d15250dd629a826709a211f40dc827903920dd418a83190a022dbc01f85a581d22ae2280c50116fe00fc0748ac88a0314d423e82670b5e04a41f182750456087428088a50cae0d321bac267037209e40e4837507c6195c1a68b6b068623321bacb9b0252099c13a83df17160c7c5b5803f04622ad41c5822106ea229a268c18508963a4c30b85ff08fa06e4013845509a201c40038615061e)))) (q (q (ReplayFast.packedGroup 6 0x12bc0e68a2d02da1a4452088cb1489073623e8262815f03dc07a8d45061e38e40578d75146102be18780af062a35d45c740af861e35d45b9406b80e609e407a826701ee02bc03581cd1a8a070c45741cd861e38e4048832306420c6c58a409194520c4c512406b815e0c3c066807304f2099c0e681c3040e0c8c190831b00d6299c5308a630696325c58d406b841601ac5bd834b192e1bc203ac221106d01ae0c88525012201ac5838075152902462928aff00ea2a3a035c5250322099c13a845d0e2e0d2c01f82ed06fe08c40358aa9150201d60da8ebf0bd201d2035c27904de07a40c8849101e202440da8a8503aa1344035809311c913465b3877881231494014819109a2178469f88c7150a018c02381d500da1b9c375889501221792268c62f01ba01d41008a831d861bda105c19107c60f641ef8b05172e111c75f852508d234fc33b8498840f07340668a091472286429281b5030e3afc30b863100ea28320e6c0af019a01cc13c80f504de03dc6a28207147228942928313145228340f481d5039a05b40bd8e971439073607b80f502420b3c012803d142203c448481cc840f03dc07a8d4502420334039819106420c6c5bd8b6b0a4a0b3c01282070a7a2e1a103c03d15622dec13c80f104de07a454781d5039b21643ce8135012623a2057c0cd01ea03dc057850103222b246a288ff0052082c10381cd08da013403085f30be2093434e8d7d0cfa2264268838f0b4a2dec22282df06de103c1e745a59c4a382c54742078416140406680af159223fc07b80f51a8a06442d284d10cfe17e410345a5819a09e4078826f065634b424781e50dee103c48383ed0f2d13465d78e2516dd081e014849f00c22a5402486d91505073601480f701ea35140c88b9716d6389422286770d3a0b7c1b781cd040d082e05780f701ea2b246a28add162a140406688ff005201cc2688191167e1694238820b09122c9c0258061152617c428d8692841711147108b9f08d6082c24f8a928b4b02bc2808ac915ba03dc07a812117160b3c012803d0b492cfe25d845f02420f641378b3f17160b3c243843d1a46144c2be85c2967f11c45d14b1596de11c45b54add8a0203340578ac911fe00a407b80f51a8a13440c8846d009a01842f88d7d11320e3c58a80f501e62e1c6fb8b8304d6035456e4b158a0203340578ac911fe06440148ee891ff03dc07a8d45019a299c53088ff162a29ca47fc0cd0a4a23fa58ac02f08e22cfc5314ac9819a1404057807304f2099c0e18ac90a4a2c545338a5514e600b42388a63167e2d0e53088af88ba22ba59fc04d032201842f9869d1d712c560668ac90a4a14040c880af092200a458a8b4308da01342ed8061160e17c41268d7d0cfa22641c78b3f06622bfc5bfc44509392cfe07a80f301aa2b440d08e4c962b03340c883e307b20f7c59f84711626176c0238aa0959313440668501032202bc2488073159200a458a8b4316fe2cfe59f8b0696ff0cac43a8b678d42066a58ac46d009a2ab40308b07049a19f424d8e33087e110c57f8b1506620d2c5afc37f05d92b26066819114ce2954223802d156a03340c8847114e611a424d8e1515912d0e0c883e307b20f7c58285db008e2a4a59fc1910bb6011c54a4ac980c2012456448ff832223fc16780f501ee0484012803d1637293406e8ac98db2294247fc0f501ee298c55a846d009a3514530802f1c3638ca268c50111fe01cc29e85310a3e03340c883e307b20f7c2688ab515922c146708b969593147c0c88aad16352ad652a8a63155b013475044d180e614c4066819101ea03dc6a284d114c229cc531802f1c4a013470d44d181ee03d46a2851f03222ab45bd8b9708da1342556c0f701ea351428f819108d213445b588c1151d13460148e330cfa093424f84d100c123fe03985310a3e03342808191015e03d407b88ff14ce2ebc2348ce1160e35145b78e330cfa093424f8a9491ff01cc29880cd065609e4137835d06ae34b424781e50dee241c1f488fe8a0301cc28089098a7a2912280caad0a0228e40668525015e28b41958a3904f209bc50681e903aa2422556c0cd0a0228e45048a2911a72834460c063069e3802280c0cd031e01cc52288c1144a02bc5168a09019a14bc25d8471145211b44658a4111a6140407a80f304d60bfc50a8a77871e0352469c035088a194c304869d1a7e19f416e88c71c460d0450c8a3d08be385a465c52f090a3882464c0511c05231e0c38ebe91832824066807304f203d413380f71a8a070c50c818719c228e425d88c10a5e2912460c45d069613c2057c0cd01ea03dc05780ef141228946a28a19030e3afc6708d3f147219dc07b80f51a8a28640c384471b6628a41928e38915f0d2c6f740af819a02bc03948a9915212242428b3e91532f8c2468b369133013417f41cd81ea03c401e80a8815f111407a80f1031e226424e81cd0cee1a7469f80ef1412284401a8c3d05be372450c836f147a00f411380ae9133063c233846908d622a433b889901de128425d8a410a3e387c52248a988de11b40c780f501ee1a7469f863901de28245148a1d142230f40918a19007a0b3c012489981de28e234dca411c422912327c64f17be2fac7108bec8c9f116c3278be31c322fc2327c45b0a8a37a45f38b430bd712ec6c940cd8d3603322cfcb470a73) (q (ReplayFast.packedGroup 6 0x28c40348279015e09bc03981e9012e29ac54b8bc1157a2dcc0b386a1165d059e1648063008e00a408f8e9d1b9a0c7c30f8ba70bca0c1c03e8ae6812f05b40bc8e97165d01ce55e832b01d62e9a034c06b012602bc13c826f171e07a40358093146202bc5e08a6b019a025c091806916e60c540b44069819a29ac039827901ea099c07b82cd08ba35141a58025038600fc0348167174e0c640b4c8c1152d059e1988b5e80d32af458581b5030a047402682cb0052099c0788275178a08c422782211d2622943c2808f0c2601a40054097815e01ac0498bc108e628c402680cd14d600a413c80f504ce03dc597817903a6052c311824d00c20c545b98d4503862c2c0cd81b50dd1024e05780cd00e609e413384530a76024c0e18097141228e40b38431145205a44694167947203dc07a8d4504f209bc241848108fe0cd450e81e5026600f40e98167039b0cdc25a4167942229045148a2507b20f7c51683af07120dcc1c88912812f099c13c8093038601cc29d8453015e033413781e906ee025c19b81cd1aae12c437b8481109e05e4321409786ee033413c80af04de07a407b80f504ce024c0e18d4501b601cc29d83e307b20f7c04b84670906120423f86f70c8610d42e38179040e217c42c885309f62a8204bc377019a09e4057826f03d203dc07a82670126070c6a280db024201cc29d845301e20f7c218843502ce1bdc30b8025027600f41c4864302f2012c3bc884900c221542f880970a362b147598a808c87296459b8b2711822a1a30bc6f70da61c3c0bc8b37164e0d3c5434435815e033413c826f03d203dc07a82670126070c0908133032a009437b87148863048407a80f7059e0cb4012813309610dde039853b061e12d40e6c0730a76099c13c80930386114c09983350959036e014802f14c1024e057827904de07a42188377015e01cc06d81cd06a614ec22980cd1d3e063437b807301b607341bb835306aa34ec049853b0857065c25a409381ea03c41ef80f7024210ac268870b0f2e241c4278025026a00f447183890126240c1df8ab88857099c13782c504c60cd401e853b08a60f7c13184b507a610ac09a8e2f071910c61bb80f101e60d5408d437780e6036c0e680cd031a01cc29d843101ee03d422984f1086610d401280270852036c0e680af06ee00f4256830f066e0cb430b85f30be21a746be86510c8603bc5b7465197362f7c7058aa28c870c9c6f38ab886ef01cc29d8267086203dc07a845309e210cc21a802501b603c413a83df008608ac1bb8337070e02aa317cb13160611cc6c3461780c201340778b8a886309bc1bb80730a7613cc2d1826701e203cc1ac82c502350dde039853b08a613c421484ac840f011c3398623049a34ec268806081b714ec229834b09e210a406d41cd815e28e450480cd039a287423a8a0d00c6013c10381771b75081e1a78d3b1451073606680af00e6114c29d8a09039a13cc277842901ee03d421a8433004a081c512837706a612c407b80f500e6114c2778435086600942188195008629146e380a50ac90dde1a0803502ce06545068a1900c606d42288c3505b735cc0384207947209e41378207141a07a40ea8a3d04ce09d40b38195143208ac0da821d1129081e5128a3d089a28e413c826704de09d41ef8a1d03ca074c506804f040e00f4508838d045a0dda103ca1d14323bc474986431b99073651c853b08a609e413782db040e0794229853b040e28740e9826f04ea29142d181cd08fe2904123823911e107360908a2507be28f430b81cd007a04d4508838d06ef0ddc10f88e6839b14ec22980f501ee009421981cd09e1185e13382751376185c37c42078906081a30bc03d04590b6e50c81b5148a286413382750b4628f4115821d115505a618784ac815f01cc298816905b602ba268c4d106320c545b744d196d60c7c5c54471805a00a452a42db88a637bc23e81cd86a612b209fc185187902be0398169115e01ac0668a6b14622dcc014818d015e2c2c61e8619049a04fc24f8a96827f0c3c18a8e39171d02be518818d0a62117c057813f08ce121c2448c73165e01840e685f0827f12ec298845f09de37bc0c6813f09a20b6c0238a9685b7117c6f78341097614c4277818d115e2dcc1ec826f00c217cc2f8869d1afa0b7420a844d178a168c0f58abd05b62e9c2388b8f11320e3c28985170b86054469e41eb807a07aa268cb2f06a6012c71c8061171e17c423d81cd8a3619cc54b413f8242099c13a83df0df204fc00a8ed3087a16ac70f854c82d301cc03580cd04f2099c0e181cd09a229ac0c681b30a62117c05781690052185c2428e211799185e5d3845f024214c425d83d904de09d41ef8bc903fe2e3c16784871c7210f4289854d0b86168c1a984ec83ff0134328869482d300a42388b8f009a07fc2338335091200f45978abd02f203740308ae70be205a46be838f113107fe2388b8f005207fc5e4818d08ee013407a80f300c217c46be826b113229dc57341ff88e22e3c298818d03fe0afc5e685b7081a17720ffc04d005201842f485f5039e18c40ff45e98a6237aa280c47d0a25134623e80730a62099c13c81c308be12bc0ca8531097611f413c826f1aed073603580730a62099c13c81c308be02bc5188d3b08fa117c29881cd143a081e0ca84ae839b28a423e845f0a62) (ReplayFast.packedGroup 6 0x192c5d5840f066a0d341af43358a3e14d47198bbc86132d5c0478069008a2ccc51a802f02f20c245c9847b1ddd0c265ab8b33146a05e4017808f00d2011402d8a9b15d6074403085f10292018c537408f946a0c545c9806900b6023a17cc06f0bfe17d2103c0f501ee048c02e80248407378c06e8ac08293047c300851b0296052403c8419017e002a0b4cb5306362d2a0b2c05d1d2d058607a80f11ba504ae55a8a6a8123103c08d408f81c62baa001c003141901f671080b08007288403480031452017402d826f04f2078c50e81d100fa285450e826f04ea09140bb8237109501f65108069000628a402e8a1d03a209bc13c81e31412099c03e8481011e072451a81b9065a024444f85231472145c21084ac812314fc522408f80fa14ec0018a2900fa0cb403e8453000628a424084ac80fb01a40018a2900ba067a03acd4100630d2c0e4400380ea00c4510800303aa28e424481cf040e28b41658a0900c601a4006827904ce09d403e81951462023c232871706620bcc6eb81c9070208b40a2408f85ee2894101809102d101f6244806900b228545048a21008a0f8c13c826704ea070c50c81b500fa28440d08de30a6a0cdc5128ead00d628f41158a35069a08741a188a480fb00cc0da811d02da01f40058613025501d65108003141209e413380f300ea070c50c81b5030601ee3f68077107d01d60188a210006075451c81cf02ca01ec5188235091201a402c8a15040e28b417b8a09003a01d4512809104061b3c51a84bb08be14546c985b10a8215fc2bd8a4080f701a4006827904ce3a3473081c8800701ec034803102a6081c5168a0900ea289401a800280eb28245108069001a09e413380f104ea1c5c1988dd51bae072451a8a11147a06e473e8a190462060c03a400380d228845048207145a00c402c8a1500f6054c13c826f03d201140b0801b001a007404783530005023e17b8203144a103c1af830f066e1b3c5188a35088a12ec17c86130c8a231c0478a1906de117c36684ed02862844769832714790be66be826b0d35080e51285310a6a28d451880910d9d000e51280691442282417b8207145a00c402c8a1500f6054c13c826f03d2011400182cb00c600341f1834106ae0d3417c83090cae17ec0058417023a0b741018a18861306cc21842f98c8a192400585ff023a01c450c81b30c55000e2078063008a0034078800300fa28443668dd507060dbc5128a3d089a023c72986448407355c0488a3080f7081c516840f00d200c402c8a151412018c02280f101e6046c15f82f900f636e432a8203147211cc7248806840701a40228a0900c601ec30386330062288424482031bd62884504827904ce072451a81b911350be61038a2d081e03cc078811b057e01a40188059142a0bdc5048a21069e28e424482f901be284217cc40f001a03c43668dd507060dbc5128a3d006a113404786490bfe18c41018deb146a06e41a186568407147c2988203037228d2047ca2505be0b841878091068228c429a835e8063081c51682f7059628240318a2100d20114006827901e209bc0798a1d03c6017c08f847b03a2103c08d82bf06120d3c51c83350a320ddc06b8235029e187c34e843505f200c450886cd1baa0e0c1b78a25147a00d472a40318bc200c42f2808f00da01bc0d981b9036a0d0451a8a1908be37ba21ac79907da24621bbca1d14420f6413780d1074e29042e181770472212c0cf819708b20cdc72343358a3e14d430e817b14610c260e8847b1bc201ec11a8db901ae1954748420780d20cd450e8059142a0e4c1db83d907be0bdc1d88a09144209e413380f3040e073c0ea8a390612072451a81b9100201dc4684309891217a2103c069066a287402c8a15076e0f641ef82f70762081c0ae830907262824510827904ce03cc0e48a35037222cc05c8800861309e413781e900d2054c02c8a09144201140068377061210c60da862b14310c264578a25062228541c983b707b20f7c17b83b111860c24706833886ef09e413781e90a6212ec034816102a6016450a83931412011400d800d003a099c13a83df0366070c22f8d9302860c242768ed30a9a38842d5430986820d2c51280350622195c2fd85ff1afa192472282fe840f01a402c8a1507260edc1ec83df05ee0ec41038a39069e243a103c06900b228541c983b707b20f7c17b83b1144212241038a31062e24141ad891b1bd6149c51a4207891201a402c8a1507260edc1ec83df05ee0ec45048a210612081c4824335944205dc034814704de09e40f18a2108f6282403180451c9636ec311851b069e182433a8a3906120bfc6ed838f14820cd45188697147a38ac52243358a6a14642db8a4486130c5c1888a310a662892103c3330a6a28940b4cdeb0d9e28d20b3c31919d1033620985aa815f10942138024812f29ac0da8b0a80e701cc530409387c60f641ef8a63036a2c12039c1b515fd01ae229852d1ae901a603580cd015e024c5358bc1146201a40398167165e05e40258dcd0c3e188c69f824d152e025c19a803f007a2dcc09f8b0a82cf0b3c07a80f70246123c012803f007a2dcc5858185187a18641268a97012f0c2424f407380d201ac0498a31019a29ac0578bc104f203d4133826f01ee01cc0f48a9703aa025c0b38d4503862c2c0da8b671069059e066806b0126))) (q (ReplayFast.packedGroup 6 0x1a402c808f08be006c006801d04ea0f7c031834f00e62bbc25d84890a62364c28b851302a6050c0a081b300e20d042768af5023b3b4c2db854c80e711b40228147011e117c00d801d04ce09ac32588a9023a04ac5d78b6f176a12ec298834b00e504ae0a388a9001a023c38b8b7b170614c47108b86823b051c236801d02e6111471982dd05be147c1a0836f115205cc0478e570c9d030e0718a50816f11b418d8069008a00340b9808f04f209bc0f180c301b600a452e8a4914b21a4c6a9862314e6182425d85310e2e0bfc05b8a67072229ea061c06900be11b418d804502e603cc03085f10a3635f417f838f0186047454340c3863611b4034804502e601842f88d7d05fe0e3c126867d0a3617cc34e826f04f2078c02f800d01e6382c0618b1f023b377c6f240c382e60c6c04783d904de38d432184bb0a62145c28c80b71152170c71181ff16762cac2d1871709da2c8c060c3410127111416e407b80d201140068173011e2d4c5358a9700520c2403085f10a3601ec5738059165e11ec339407b811e2d4c54b8a6b00d2003418488c1178201140b9802900c217c46be800b012e02cc135805f1792122403d81cf179a12ec2db852f0a2901ee047800d061223045e084890976011422f801b003a01ec0d981410a6201f60a9851680f7023c25d8063005205cc13380610be617c42fa85e11afa18c4038826b04020d045e4851f00e701f4276400b812e01a40228173011e09e413780f31b2a11c403d80610be617c469f8d7d01260b2c03981cf03c605740f4805902a6002c5a98b0b14d62a5c573811d0c2a06d403185e5082a1fb406082fe80170b2c034804502e611c403085f10c0235f46ca846d05fe04ac5428a5515a2018c03c80c101861b54005412b80d201140b980610be235f423682ff059618042f9811d02562a2c52e8ad900c6179406080788257111c0b9808f0bb605845a14093971e2d2c0498669160501ce03480730336056c022817308e2023c04b807b00c217c46be812b02d2105c55682310bb6149453941698bd2023a095c0690336056c02c804502e611c4047809700f601842f88d7d0be634fc00d8b53161629ac54b8ae7187a1854460826b16e6113c5e08bc90cd62f1203dcd9500d200340b48309171e298c1908b6b115e082a039c4711b2a025c034800d02e6023c0798073046204ac1848093152601ec41a430986360c6418a8ba70e2e2dca095c173012e11c4039823107c60f646ca8069008a0f7c03085f11afa0ddc184812b082e2c12184c84f06b20c22095c069008a11c403085f31a7e08c409584ff03e219a45e0412b9b2a01a402280f30256176c0da807b152d105e5428e0b16250dde238883f10a618bc0da81f1025508c60b48b4b15162d4c5ad8469069e361a039c09708e23654034804502e6023c25d8531115e01cc0b48b53168e018422285f30d3a0b7428b8341083e37ba039c097011e3654457853102e608c441a8859012601cc0fd8315109a213c08c830986a6215c1f48850846336540798231025621143fa81b511022a12118c1f503e220e408c884301e20fb43bb409780d20174118819b04de09e40f18045001a05cc0478221064a025c5978af9163e29641848b22864b0c9429c409780d2011404b8b5b17822c4c5398b7b06130c842ed409788e2365403480450652188c12680610612076c41a837700e60c8404b437796a60c845a3432988ea3734194814a846301a402e819f04610cd619282fa86132a5c1908a8e84630c245a98a5d00d22a2c02e8b1f008a05cc04783351d3a08c45ad4335861e0c8417d8b46861301a4006808f08be0504137827900ba078c0b980f104621bdc3bc830907ea2142184c4eb07ee217217dc34b1a8108c6137806904f201740f1808f044312ec24385310a2d05ce0018173031a038c56c4173800601a402c81728407190c58f417382fa063458f41499de22c7c57d8173144102fe1a788c8815f03d407b80ae816f121428b408f811e02fc5de8337016e28d205fca35066a02fc5bb802f088a023c1878a6f1536052424f4161809a00bc03081498be61a7475a40bf811e28d419880b781de2eaa047ca9b017e2ccc05b808f16ee01a4006827904ce09bc13a814915d6016c51a8b9306360c645de8bab1bc6375c5608bd502c22c3c0e5823104422d5c0f181d11d4e22520b0cde304f2099c13a81c9045a36c20a4ca35011e2ddc034800d01ba03945608161175502fe05b808f16ee01a402e8059172628d4575831b06322ef41018baa816f023c5bb8069008a003413c826701e60c2451a814900ba016454d8b9315d60b2c5ab81c914de00a424f80630be617c46be82fb02ae02fc3628815016e179217dc83b1cfa3a9a05fc2cb008a055c0a980bf0bca106c7048704817f02fc06088ed00ee0bea0a4ca9b166628d4184806902922bac02d8b9308f62d5c53786c30ce505265998a35061201a40228b5714de0744014849f00c605242f84309946a0cd41848bbc866b06445ab430980d200340b6827904ce2d5c0e481851d1a2c3a047cb57146a06340348309146a00bc5ab8a9b00ba2e4c047804500c217cc2f88d3f1afa382c5e88335082a11b45de85351aae2c3c7538d78866b01a4184805d17262a6c0478a35005e011403085f11afa382c5e8824d0cfa016457582d507c6) (q (ReplayFast.packedGroup 6 0x266a328c651111508be0d68e3e827b04f411743c98b6e0f22369c15d03cd1b461fe85c68d9b08a420a81408c2f185c6b246c588be13ba361c59d1b1d1abe2db827f0793077c12342e386c20f2417183868d43032c06280248d3701640f144738b3611ca34bc0f11d7a17f425d8d688bf7346426c85fc896f151425b8562813f0a4404f85fa85830a0416045e58abe1522268c2a919ea33c42f244158452118c11641bd820a02220d2c20d0829068e0d284d0825308ac13f8129034606f2349c22b08be142a270c4e10b5d191606786448d070ffc084467f87fe033c084467989161632339c5871d45134627f84d08b9f0abc2e782c48cdf0f741c4466b880233fa318c47d0c6119a634186788bfb165c0b98d69080212142fe46078c0e266a32ac42d0866144a328c2551301193e24184ae8bd315bc05985e88c8b083412240e181c22fea321c633031e28ca319ca2303262d52318c47f0b8d18be5e78193148d18a623f858c8c3b088c13f4619992232342908c8e8c2f33cc2da4575856e33ea2b9c5730aea18562f18e428c1f161c2e3460784b6222a141c28305021e3a300c131038d17f667f80b08bf704d411445f58b4608b22f9c4e11a3117a61058cf3020117961058c690201176e1ed834c8b97049c28345b38a1a35a22d8c15f1a21169630785b48b3f16740d5827e81eb03d41078cfa8b27026404f80248af7094c4c045498522164a2a0c41f1bfd14e6139826504f211d2297c27304ca08aa28ac2110a99142e115822d007a0502283c20f004913466b182a50c5110c62c2843086770cec19e81b088eb341c735827e88e7084413f44718846107c2c8401f803e0362227c5490879113620082bb0b8d10d6288843c886315fc21e441b83563a9220cc50f1d49105e2f782c0882b0acc13f43e3814603f21efc13103410ee6283850b08790dde1538ce4830b061430a414b8626052a06dc32301b50dd62288d4286930c4c6e7432f854e3a62196c28f19cd0ca601c8e86809f013c725432785463312192c0570cdd0c262298bda860300e419342fb874e17f213ac17b1c6909ae02a826a84c7010473e425f80ba3772118c0411b6108866a081c28287117c0a180a1814203f2105c2a90b65081e0a88dac840b02e4675420394d2299c1f24201817604020ffc3bb080d075e1588c5e82e7100415d85c282d313ac68c4161857639020a6c34907c9052e23684451b6600bc33b86750d3a35f416f813f8772226207bc04b1ce9036e2228e671bcd030e2d180b7881a175204bc5710ce102466c4814a80fb08dc0a6400b869613b2001c00b000501ce02b807280d7015c6a9401b807611446bc400b811e002c29d808f0036002c0358483061e24ca035c08f0016006c187806b011e025c00d80910016036c07b80b70186074c03e40f7964e0c5438b8b2281b70474268407d8036024413c826f03ca023c0058097023a02dc06181730a76036c18a8b2700963734310863108ea0c3c22983d9081e01f454982bf00d2298c03184ad07a2081402f8dbb08fe034427d8b9f0b8e08e447940db96d60134591866f0c4618240b08b6b009a0c3c547834f06020e3c6ec8b8681872e5c18a831916f61c5c5d740918016006c047845309020c3c36d407d81e203cc048401b816e025c047800b02e609e407a826f01ee05a400d82cf040e0cb40f182210dee1c1c012804500b609bc13c81e30dee1c14384827500c217cc2f8851b0c0201f41948a59150e2b54061824511d901f61f183d907be29cc59b8aa104be2bba00dc3d900360f8c1ef808f0016025c08e8b6b14c602dc0b4817300d2011403085f31a7e04fc58285f10c02146c164827904de2a4c03e8063172e07a419481d5164e01e40ca80590da202d4570401b8016006c014802b01b629346f18ee282d3047406d412b803a367200dc08f0016006c03ec47d097614b413c826f1aee01f473040c380c6075a03ec47d0a5a12ec03e8068803704ac026817300c217c428d8069016e002c061805902d211cc00d4169809a01842f88d7d1b0e0bfc0b48aef07260cdc5d74169869e2a0c19b839315290586239847b166d04ae047800b00d601340b980610be2146c05b84530a763a7c061c2f704061bdc33740b7811e025c05b8b4b0186002c22981730a7604745a3812b066e2d3c0178b4b009a0f641ef806900c207fc2f886af16c6146c6be847f1b9612bc58f815700b20ec42c8412b811e002c04b811d168e00bc05b8b4b018601340b980610be235f40358b5b1c162a2a08ec3330a71030e18783150b3d02de04b808f016e030c5a7831f064a2d1a061c00b0902098c04740b795160b3c04b8207163e012c0058173011e02dc5a7832f00d62d6c74e8a5c816f01a402d80e515b1025e006806880f70f6413785cb0b8901ce23d8d9a8037038c577400b812e002c0398b8f15262d2c0b98a63011e02dc24f85f10a3638d459385f30bc200a4031845f00d2006c006801d04ea0f7c03d84bb0912364c29885170a26054c0a18141036601c41a084ed023a2e8a03dca631526023c5cb807b016f0c3c19082fb16d501ee292817306e901ce047800b08be025c0348045001a05cc03d831b08da02dc02c80c3005201846c385f30be2093434e85e11afa19f40958a8b1506192c54a8073153e1c5c2d2407380b22a0c27c80728257) (ReplayFast.packedGroup 6 0x5b42cd85990b1602342c643b39456288c50f859d04e2166413b856f0472091c56087210e1612ac1d94ac1861e12b455ec53f148d20e62ce859b059e20e255cc59d07c209f41eb8b8516da2ad616785e8956303bc0748aba955b03b45094aa981de2cb2551c0ef17192a7e240819e8ebf166432a470b82da09ec138859909f2074c03981e50e321c2c27d84ab0ebd1bbe01484410ddd2a6e1bf8562952f2c94594833516692a560718aec951f012c6b643b38a2628ea03ec04b059e16742cd8599024229dc21e843f151e2a4c03e859507460eca03ec07d15e50ece2cd83d70b320f742c683b29527038c5744a8f8b3616645478bcb16ea165418f83a317512a3e2cd859906460c845c28b7115170e8c2ca497f86360c845b6497d87022afa2f3c4410bcd23c60718a328d232ea418d8a2e82cf09dc138824507ae0f740cf86290d22128c23e8481076a23c45218b4115e62e840b38bb7016e2fca478c27104ee0914478897b84f609c40f28b4d16522a045cc48f184f609c40f2859912fa2b5c59c823b072a23c44bf84fd12f525f611c897d15e223c40e98ada92fb08e41ca897c950f2a1405b8ba50e832e2418a8a468d23048413b8271048a067c22c86290b3a166c53b843d033e1a44167827704e20914543874115161c8c5218ba1062a2e12545ca1f16520c545924a8784ee09c412284ab016e2d145f9872384721c9a05bc5970b3202da348c27704e209140b683d707ba0b3c1da869115ae2ca45968b41072208ec3914691859e2a145438af315ca1a445714a87846e1c9a3a0c3d707ba0b3c1da827704e209142cc87210e6e1d042bb8b41046e2bca542ca85145e2e3418a8b70950b2a14513831916d92a16188831f145518a62cd85990c512a0e1c18562950308e40e988f094f7121428e4a778b3a166c09082cd08ca10f2537c2cf0b3a166c0908a6f087a119c2438b7f1aaa2df2539cbd31c4a2de2537c45f08c629ac2378b35167a149c7134a6b9b16395c5eb407383a601ca533cb9116ea0c545194a63888a110c5c0409182f6015c0484a61802e0cfa52ac445062636ca111c223010502462378090834701dc0d148c78562231a528ca5114aa309252ec04f0cae18862ff862094b3296461580ed17f5296607780e918ad2956651831f197529465288c2b062a32a2528c31106323072526c04b02f20182343c47b1b311a161a180350d0a1a1a524cdc503c5291660583111819270e46c84cf13851c1600c87049483045405442e180763aa468b82e0908f13344234a3d878e33e251ccedb09da167470e4a3583f60b02294c5290d16199a518c28d0ba617ca516c481046528a66ae8406944b136475249b189ce156c2d745ed80ee17b24cac99506420c6c63f469785321a5a061c53d018510660d78418854f0a9c4d84a2184f2000c2628267039122961478dbe90d73594435430b874a0c2a44fc89f1886312c0e98c46913f229444f8c6c943b063c0c68183180528661bf822c942b0a741004a1180b236aa2a6c2110ab21532259c8d109650af615e827e8617016c1854a0d891e10f2504c3c3136d26ee69583ae932b320c18a8c88920f241c6468193181d24ce4878913982e244c61348e99822302c1898c0c91cb0a4c2d746438422368a319c6430c65083e008820f013a1b321f1c29107c50d961b288e89167084447241a581e60692321c18d0c850d26319834882ef05dc459490f921e329418a8cb69233243c60b89138626307a487c31b064232721a4cb4d14462d541a48b488ea70fac1f387529213117c27a4349809a0d2245cc2910b2603f245ac8b505ae22e2483c18d031e309a482c45508b208aa31ac3eb07ce265211fc635047d240e67b82c08eff0fb41f3877e8e870fa41f3874291ff0a4c76985ae91e708e44344177831e06340bb8c0891a3048446848ed826a010a474c20f1cb1234e6a088d291cf0fac1f683e90f8123962ac8da291c70eec1e189aa91a70e2411383868a17156428547d587d60fb41f387d491a3048c0cb48c988ba0bb2463c4310b8d230e2cc820d1cb922ce4598c6f0326301a459c17d02fe3042454c3bf078626a2283cd070a0e09fa452c1d503a231d244fc1db1921226e1df8826912b0efc4c9488187760efc4f5401f802e007a2fdc2bb0bf5217e14f829d105921766b085aa90b30ff42e2444f99fe113c1f245fb81e6166468385fa90af0a5407e40a1852a028242ac0591a512006158880090a7076c6384851857e20fe41f8956909b303c6088317181917a62458d8285430a841548982840f0ac40a882a9040e17a41234169852e05a2424c45f09d917f615d859901e6341c68c84db0bf9169667885a48cd319a426948438242048c0cc483f84ae266a41dc19f0a02079a307c2b50c1d20e6240843c8cff0acc33f43c982a2075c0f38273079120d61588151106a1844353820b0b6a15bc27c8eca906b0aa408080b3102b075c1398206900f054471881d6900333c426882730b491fb622c81c68f3b0a8c727479980823a023cbc4550ac91e1615682c48ef30b4c16683868eef00f46b5470f853e393a21ac50f08691c2624485128e0f111c0974705801a02a237cc2930d2616ba37bcd6b0d991bc614980151da61bae116803d04551ba615481008dcf0a4c2af85ae8db70aa408146d985d202941c446d58af6))))) (q (q (q (ReplayFast.packedGroup 6 0x4cc22f8463027204dc5ca8b9d0ae6128433b869d04620c041b78da7156d04ce17e8073032a00042528b91088a2d3416a813307be13d22a8c537174913d65ca859d07c2166c532834d0d0a06e41a18b990dea364a1efc27b04d20722099c073032a00042528b9100160bf4017859d0b2e154433b869d0462024c071836f068203a457184f5156e0f7c0998da68aa3131c00084a500e606545c8816d0941131e00084a500e62d340ca8b910b3a166428f85250e122e62252c12100e6059c09b813908c6117c24782fd05aa002c0ca816d07ba131c5aa8b590aa212942b945518b3a166428f85210a262d72263c12100e6059c09b813908c6117c24782fd05aa002c0b6859d0b32154432c84c70bf119660398195001604840b3846305aa123c09c81370aa22a4a2fcca950ae7128433b869d0dde038c529455187ba129669b83870949131e28f85270a4a144c5e944a59b4e2ac217ec2d5001600040398b6d05b3123c07180ef15be34dc5b842d580160004039812108ca059c0208aa282cf16742cd82cf1419002e0008073032a16742cd8121146628ac167848f00ba29dc21e845f08c628dc757816d147e288c29384a10cee1a745138a2f1b9200d450540058a2614dc523400180e606540b6859d0b36002c5198a2305fa001433a8d7d0002289c16684651b260b62000c0730016000451782fd032a0bdc1ee82d50672059c2318a3f070e0dc44d44167801601cc0ca8a3302da000417b82d5067211140b382fd1446001433b869d059616742cd85990242291c2528a37098e1cec4d987391b2610f451d8159091a12e44b685731485131e519816d1446001433a8d7d0a6e0b62252c53d05ff16742cb84ed0682282c01a809282cf002c03981951466288c2ce85990a3e14943848a3a800b36cc52a84a1087e1294513400185fa01cc0ca800b146611b4511816d0b320004304867d1b16395c51b8a3f0186291a000c1210b36167400080730016065451982fd000a285c0b382ff087a008c02c80d9141e0544705867914750bfe24482d98bf228ea0b3c46d071e0bfc02ac051141d001617e8073032a002c519846d00aa09ac17f8a43071e1a1a000c073032a002c5198659144e111417e846d14460b2c0b6845f08c604e409b8a37147e29ac33b869d0602284c00082ff071e001450b826b0d0e290a002c69d0602284c34782430102290c056854306de154416c82df098e0014338400188da01540008167142d196617e8073032a002c5198a2302da16742cd82cd08ca12946c98a3b094219d46be85f99c16283a020c26904ee0cc4020408d811a078217ec073032a002c519826904ee0c3c1898317144e28bc020c04103c102361c08a1880170bdc039819504d209dc005808d061e0c6453381e1175201061bf8381045a0102046c073032a002c02682f705fa19642fc808d005229b217ec00b00e6065417e859d0b360b342328d930e250bf603981950016013417b8b75005e0bf4046c073032a023217ec5f11afa0bf4389cbc30e17382c54c42fd8b3a1664244802b8a2614dc5e7400b80e605b42ce859b08da0c6c17e82cd08ca364c015859d0b2e0e84250851f02b635540058bd282b716742cb800b16b100ae03982fd14ee12340ad815902da0c6c23686751afa22641c7867d049a0134030802900561c4c059870a8e2729f41358a528e17293c6a38a5285fb0c6c0b682fd005e3ba228ec3a70d0d0bf617e8b8101de03a40718b7115662b7c1c18d348487166c2cc848d0486165217ec31b08da0134039816d0e16395c33a8d7d11320bf41c7859d0b3203a40718ab315be1a6402c808101b2201c0ac8a910a3a0d3c5be470b82da0c6c026802f1c36388a343c59b0b3212342c546798b3a166428e45d78b36166433c44a58b3a165c28f8527001628da118c445064237b2020c231008209ec13484a48b1b11042218bd7066a2e72255c59d04f609c42cc848703c61472252c7170391128e13d8269066a0722039c073033d059e1b78da68227166c2cc858b0b1a0e3c11a8686811b2e440b68061061e299c18c80e903c225f45d4408581de2ea2039c08d02ce09a41eb827104ee0f740908459107201cc251847f094a11f4123808502260ebc05b82c512de094c4c34113822616644b789b7135615dc5f941138b2e16642ea85d70226035a042c27704e2091c090845910722a1c0f0808512f62e82042c319010a165c2cc811d88261752042c04104f609a413b8bbb1bc60dfc08e822d039208c2039c12108b220e404681670b3a166c53b843d00e62db40178085061e12b41d9c53f174902160b6859b0b3202142c583a715450216594804b174202146f840738e160c54390807304ee09c41238723076612ac39e43b38b320ecc3b583d707ba15dc3898756876709dc13883b28e270ebc05b8b4480e705b413d82710b322d945a0873d09561d7c0f28be503a601cc38c84fb0e251c86385831502da166c2cc858b0b1a0e3c1d3823515521a1e6f986868e1705b42cd8599164a11ec3858b850b1616341c783a7046a2a146f28dd111311c2e592827104ee15bc11c83b3848e1c9a046cee702ce04845198459076629dc04643b3943e288c13d827104ee11fc23e8247148607945408a3a811b20e45158a1f0b3a166c2cc843d0766290c0468a85074e162a046c47b00ae) (q (ReplayFast.packedGroup 6 0xe4509405780ae2ecc05fc4630601015e23680410002015c07d80bf0936147c05b8acf01d2291a05fc055032605fc0c78b21000203ec5218a1305f6037c50b40578082015c0c78b6080af126c28f80b717dd015602b80730082000402a8ba906b621dc04bc18f16a1015602a80730002015c03f8041179e10342cb835b10f202461f5887280ff01cc319405580fe015c0398633008211dc28f8e330cea35f433e824d0cee1a7402a8e0b154e11dc28f80411c6619dc34e867d049a015429e80910082111451b8a230d0a282a048c4770a3e17dc719405580aa14f429b8bd314761bbc53a40558082291c02a861a80ff2e240398b7500ae11dc16580410002166429e853716f22d245be84410972362c0c786770cea35f451388990dbe025c4494057812202dc03f807317522dc45d88445008216742cc80570e122cb202bc0571ad901560268054812301fc03980410b3a16645e78be91712111405f8bdd16d2149c28c8513039e12240488b44817f1114020859d0b2e117c27686c514fe0d040d9803505ba19242ff8657154d01fe05f807f026614945b4413380e601fc000862f111901fe05f80b716e2111403f841f08ee01042ce83e107ae165c1ee813309da080c5a88341006a063c1cf8b7e826702dc05f8bad0a4200045a8818f0826165c44783eb111102fe039825f175101fe039859d0b36048403f80bf087a04cc12fc0b7179d04ce000807305ee166431986dd0dca149427d8348817f01cc22f80bf026614842918b54826701cc5df852516b102fe039845f087e11dc02080bf177e125c33a8d7d1c162a7205fc4b908c610fc23b8073059601042cb80bf178e150c38586530ce216843b040bf897211dc16584970cea35f4705875d0bc6150c552407f88ee15bc03982f7059601041eb83dd17522dc41d7844500fe117c2318bad1766148425c8543092e19dc3ae867080ff1114020859d07c2166c1eb85970b320f74090843d00fe2eb4276820316a20d0401a85251cce0b7203fc52109721aac3b287550ae21852039c0bf08b20d6c00084af0b320d642cb85d508fe2fcc05f833708b20c041ad8001095e16641ac85970baa0d4c17e847f00fe01cc6bf825f17760f5c17b83dd075e04cc2918b68865303bc5a84133872227ea03fc3dd070e0f5c17b83af17ae2de45d6813300fd0c06000859b0b2e03ec337856284bf01040008b7d17622f4c5f2802f08921a54329869d1b920ca411ecbe101f62b1a0e6cac301f62f5a0c0cb8500fe0d0c53e413997122eec6f38bee817f000422c823d04e209ec0f48041017e297c53a8a4b03aa0d3c48040bf8002116411e827104f607a403980410b3a0f842cd826907ae0f74090813903923a3400a800d087a1bb423380bf16ba2a845be86cf17a504e6014800108b208f4138827b03d201042ce83e107ae165c1ee853b05fa04e43628d570682119c0d980bf16ba2ce4550817914b902fe0c08b21151a018c0ed80be83032304544817903a6213a039c45905ee00041eb83dd144e2af40398a3f096a12bc19b847f070e28bc1d78a4302670dc41c889ea80e7000407d81cd142603b45174041861e01cc02081331a822a1412f81810e810bf62ce85970a7613b212fc30f026635040398041150a2e940c0c40d030108f623e83988303165c2cc853f0ba904ce020830f000212d400083e10266098c29d834c826709ec13484e4808304cc0398a6714662e4418c80410d21056e4bf8a2b0626289a099c073061e000413d826902662a1403a8262826704cc18d83130082289a099c07314560c8409941398a7612c2039c30102720b5403982fd16e901ce09c830f06460f7c03981910302056c6e28b2482b704842328167164101ce16782f7000216741f0827d07ae0484039826308ca1e6453b8d4103c206cc0b385e90432119c243834106de08f40ad8bb117ca0dfc5f085430aa61a3428d8305060e2bc20adca7708ce119412f84990bce147c292815a84bf35041a0800104c606cc33b86750d02146c12f84b90a42134a12fc3d7059e04842ce83e104fa11942f4833500fe2eb4182830715d908f654b8b390972148433485e680e700045b88493170201cc592856d00ba097c11a8e39071e0e8c5be8b8508d212842a18e6e80e7051c237804b09562df425086750a3638b411a830700e62b7c11e8b84894312642928b4889270b3c17b80010b3a0f8413e83d704e209dc090846302ce17a455c824711e62c921efc139059e0bdc187859d07c209f41eb8599024210fc249844102ce17a454b83df083b2dc45318b7901862e221efc00104e209dc0f0858d06fe091c4798bb6860304e451382fd8002128c131413982720c8409082fd02ce0c7450f859b0b3a0b3c21e848707ae0f8413e85e9148628bc000827104ee0c1c50b824f047a28ec50f827b04e20794511817b03290bf609c831d06420c3c08fc46308be1114164827104ee3a3c022805b00ba285c50f8a2f146e28fc507846f095628ec25c81db023e290c1228072823f047c2a1823d083a18940a7413985aa04e451942d58242116441c4139863e04e45d4419583a6212a09cc307152501ce2cd859909162a2a005c56d0d82097a000c07300160c3c6e2800b000201cc0ca8a2b17220c8c1908b8d026701045b6400b800201cc0ca816d00160bf42528b91098e) (ReplayFast.packedGroup 6 0xb3c039807501860b341678073018201d2089cc81062a321a061c53f14a101d6487831906460c7c64f407380ea044c29f80730185044e16682cf14a101ce16782cd00e603de18883171831036e14485ce81870b3c166891280eb0b34167830f085a109403a8919095a309a03ac425085a0c3c167807506220c742568c2080eb0b34212842d061e305c1678c15062e12b460c4073982a015618e8c208093103c02a82cf00e60124209807506222e8a039c055059e104c0398311174903061878093885a1094256408d851e04c46808273045101f61ac873c80eb104c5dc407388262eea02ac41300a901b61dd875680c316641fd8cfe80ab0b345c38b890093102c67f4041897612fc0f44039883e10a42784031932a23a2005c3891ca20e2a003c34b08b60bb41bc853d0b4628e4204835e800b00ec16f40018016000400280fb000e2ac4556400b8002001407d8007001500ae3dd83f71369002e5588a2e800b0004002826300160bd413d82690061002e002800b066600043cc82770a9218cc3c0859707ee2242005c001000a09a4131827b00e9001e00080050f3209a413b83310119001601c8005000e28cc16a8a2a800f001401c800b172200e4000827104ee001c23f848317422ca4123817d11e5001e01c8459000e00042ce859b0b32048421e802b169a0ecc36e85230a262e62015c039031a2d32005c2d5000a002c5e18b75000e112402080c316a9002e00282d50b3a1664243802a800b0124005859d0b32015451d84870009015601c8a2a80170124005805500722e6424880410002064c03083390aa221d2030cb990aa202dc5d24055800e00e42938b4c80170124003844100aa0cac04b832b09220104000827104ee064c0308d37001609145788b3910ce08ec03e4061891e122c59c8a8f17c90156024800100aa11bc23580ef165a2edc0718d2b15c901562488633000e010402a869d0cee0e8202ac2cf008216742cd8599024203bc5d88487087a144c23185370271012600384410922010400084b908d2012402a8b49144618cc164806101c62b6c194859906560e9443d86d7075a21c4338857116c9018623485210882010433b81930935015601c8b4c8093012423480070a4211040208055144e064424d86750a36018416c8b2480c3074c07b4055800e010422086850092124400086331c4a19dc33a869d0a36282c01780e30126294c02a81cf03a6059452d405580b600bc2348007098a0104000812101ee296c247856d02ce34ac1838d23046a118c0c08a69071e15e453c404b81de2eea024c007088200e40208b6d0d0a2992003c03900aa2db45ca8a2b14ca00d40258b91169a01042ce85990322001c7128b990a6201cc02483411652024c3238a4c809314c43844007888a299401a80410cee19f434e85e1049a030416f806103660dbc003804900da2b8c07c80950eee2ada025cb4d08be010417e853b1456012c59483531aad012e2ce859902f2012c52685f10a3637342808b9880ab01042ce859b02420b3c16a805516ea2efc22f8a6d02ce10f45aa80351662119c2438bc303a628cc0bc804b1d36293202ac2cf0b3a166c2cc812100aa121c21e851308be14dc5ee40979b8a12aa02ac121012e01fc0b3845f00a901fe03f80bf82f6064450f4097826602fc04b8b590226345406040978b3a165c06d8bd30d8a0d5c04b40db808211a42928e250cee1a7406080db005e28da06dc0c1088a010400082df01b6050420f846317ae37245d6832b1a6e2a5408f40db80820004134803d01b62b0c07e832b012a1df2060c041000218ac04b8027018104ce020812116f22df45a4845f02ce2c946c0804b144d02fe0208121017e044c539845f02ce29ba089c44500822d74234849c817f010433b869d017e2d6452f803501260d04039853d16d102fe33a851b0cee1a741678041000216741f0827d07ae048405f8bd308be29d40b385e9006a2ce45f2830515e20c1c5d886391b9208f205fc6770d3a1114020800108d2149405f88750656036c22f807305fe0d0401782dc81b700045d68a370c72036c0e640bf8cea146c05f82cf04f6166c1348121091e135c0e440bf84f609a405f853d039102fe5a281d301ee291a04bc59d0b2e242203fc17f164101ce2ce8597109100e601c83b7017e044c236807f007201cc17b804114c604cc24e86751afa025c09f8a26812f0edc1ee8387012d04ce089807f0072052c0998371147d04ce01c83b707ba0e1c03f807305ee025e0208001012d044e03f8039076e01cc17b804100020f745ba8113070e2f1c1b88096822701cc5ba807f00720edc17b8041000203ec3378abf06e6025e19c886e80ab28dc0c88b588073010401c805502262dc404b844308da395c33b869d026628ba089c0550072010408982cb148e110c2368e570cee1a7412f42cb822601cc317425f82662e22089c0730002103431985971116015e1f5889080ab01540398bcb1752015c28e88f115d1015e0208b31146605f40898485178601ac54c4039807201cc5d48bc700ae2efc5ba804116aa11245e780b70a6e2f0c061c68514d9015e2cc80c3179d00e62cc8039088a110420e40398082015c33b869d00722e0451f8133805e0fbc6f64039800203ec01c8ab301d2289a01cc00101f6118c020859b0b2e158c1b782df0462))) (q (ReplayFast.packedGroup 6 0x2fbc3a0821d10c501ae1388277048e01641244053948e014c02c814080a701ac5f980530bae2e92029c06b17e62d140008b1d148e06242ce859900a6188c19281cf154e076c53d8be880a72d1423d806b17e6000458e8a47031200b42cd85990c9a03bc5dd80bb17de3aa4309851b064a014c57b83a7154e16540ed848517d102ee2cb8599096e375c314836f171208c45e7406b968a01140008b1d148e0624016859d0b32367c30f86231a7e18247548bef02b6016c5538ba5027e01ac05d8be9033a14d4280415b948e05060718af6827f291c34a87411bae2eea099c0010b3609a42cb8277026504e60008b1d0b36165c10c821d0f2e2fba099c45502721e5a083c001163a165c10c821d04362fbc63d8ace820b37145d240bb84e209dc2b782471af5024e1b083c7070d023e5108cfc80fb0abc368407b8b7a162a039c27304ca08a2036c86504ae21b2030c01508be17aa024c0110cb500c63c784cd0fb900761538cf31ac5005600e81110eb6097c07980490b2e33fc1ff806d080e199400a8cf10ed61d3c1538714802b007407980490b2e33fc08380310222097c1ff810505ee042c00a85dd0cc608fa00ac66519e2005421684370b160bdc1ab82c704d607a432f8273049207fa024c1410039008e15b8d24803b0074024813f0eb6008c1a982f700f61b2400e8049027e1d6c2cc80f119fe0ff403681eb080e19b42f7866519ea005414e8ceb0206285405d80770eaa1c441118ebb0df9008e011873c8093007401882f7023601f40308132804700742cc82f700e6012408d80f105b9007617b8731003a00c401183c70eb60bdc08d876b0d920edc203866519e233d467586db0b6a00c4167823f01be038c3a780a3069e2fda011c2f700fa046c3ad807300461ca41a9807b87d21caa011c0310366028c03e875b00e6008c12b871a80470d4c047401d80620bdc00e807b00461d6c08d840302fe0b2a011c3cb00921cda00ec07b006200743ad83cb00921cf200ec023003a035417b84050236100c078817f19fe0bdc21682cf086e17642c58ba515ee0e545f9407b80620bdc212843700fa046c20181b30ef205fc0518564806300c40ad875b06ae1d0a030c01500f60182018c15b05ee1d6c01883e70e5900c6183875b059e0b341f383010e861cd43a881810df6024c0fd80308283042c0a043078ea61d6a182c3fb0b7d0c061a98742847f0bdc39882570e3d0826104823e85ff0aac75142fd9892214c64d42fb8b9a16b217bc1190eb60fb408a86ba85a70aa410042d198c2062460842cb87d61d62135c6bf07ea1d2a131c1b716a107fe393876b0aee1d5a0bec26904f600040e14015802a1d6c0adc40f00f9005600a808e82732a0c114411f851239ca047c3e90e8d00561ab8014805f30741318c24802b04e40be80150caa00bc047806104ce3462017c17d02b6005401783b709f21d6c0ff870105a20b34135834d023d09ae16882cd069a0b1a111c29d146907fe0ad8655044604e40be8ebd01e21d6c2cc8cff07fa07fa111c25f0ca904e632a85bb0271047e08f83f50445047e35b811f04d50b1e35883f50e55088e1f686b482fb19542cc84c502fa16ec111426b83f605920bec655002a10cc21284ef0b3200bc135813f02fa0a6476683fd1aa203f2135c4c50caa09ac3ad800300c109ae32a825f02b6398a131c3131861088e0018cfe82f70d4c1e9411f8d6e133435a408f8b320fec219842509de0b441668cff069a023c08f87630e0613343a4415b82b6195409cc599027233fa0adc6550b76045400a817b086610942788ec702b505ee32a83fb005e0ff40a1c35307a1005600a8655027e0a540788599005e10cc21684370a2e0ae40d3827f19fe0ff41e780fd07c6070c0f18d05044605440a140158272050432a8599086610b428b82b9052e069c13f8425003a00540f1817b1d06070a0bdc1a7004610dc0bd42178b9a05a20bdc1d71a02085a0b2c529080d056e0b2817a81a7056c533402f80fa1d6c1f6802f00fa1d6c03986b306a6098a05ac5cd051a0b2a017c433085a144c08a807d005e16ec0bf85de805f01f43ad82cf05a6042c017806d07fa034c1d7402f8b320b3c6268cbb185630ec028806302fa0b34654802f059e32ec03982c7004600741fe85bd01aa336462e826b072a194c35480b50d8d034e03e875b059e008c00e82d300da0ec42c380d285ab03a462941ff83fe0fac36541ff87d61ccc3ac82d50c1607fa17ac2951a090b6615f811a85ab28543ac41eb8876008c00e82d905aa172434b817f07fa035436482991d9a3af427181eb01f902ee05d874c83d701b420281eb1aa230ec6338c5d05ea02ec37e42f5836a324a16ac35705a90b7e2868ece85b30b6415f84050236097e079825e85bb0f441fe8cfe85b30d5c398811504c50b561f583e90e910b2e15782c485930a24162426387da0fa435a425f8b3219aa126c29709c616a211ec28d058907362e9866283670b34169838883230a6407e418d85123a120c0c2d1059a13ac1a6417f8b2e05f60788cfe82f71ad41f986bc82f318dc2034167841a0aac122416587ee0fd43a4413380920f2c09941418d760fdc3b4413f81e2018203ec07300f904e600e806882671cfc1fb86b2823f047c3a284cf0dfd047e26484cb0de9030e1fc83b081830ad41e44073859a) (q (ReplayFast.packedGroup 6 0x18c17c849e825b121468c84bb004904761fc8d6e821b11842d74015802a231a083c01511fd041600a85ca81d3005445c40d5802a141a069c01510b9031e00a85928177005435040b7802a10d2058c01508e9026e00a8538812300542184085802a17aa040c01509ad01fe00a83b880bb00540634053802a3b4a026c0150135012e00a8dc0807700546d04037802a364a016c0151ac1009600a80b08037005421e4007802a0092002c007000a0134248804b000209ec138819903c602dc016801b16422a240ea85371671006e00d8a8d03b614dc5ae402d809a001c03f885a803714dc02e4007809a124400081a1000a001c319859710f2012c2088090800f01346e28491000218cc0d080d302fa012c002840d000209a413b80b7010214f411580070176014c41b400787020f4a002c005009a00040c5818f15f900160038dc5000e006c00283dd07c200041eb8b05005a035401b856f075e26aa01bc007000a0f7400083d70b3616646d28b18805b00041c7839107262c641218ad2800b00540268007000a035409180010b3a166c13483d70b3209dc1ee8447005a118475b843d0452119c246849d075e19dc69f803b10c624f449c812f02b200dc4928577159900ee00a804d088e001c06a859b0b3a048c002802d08c210f4233849d0cf619842cb800104ee09a475b82290ad60dbc1ee83d7091a0ebc00d808500760e444d683eb078900ee10d8ab6805b00540268447000e006c00280d50246051c000859d0b3609a41eb859904ee0f74115802d08ba10f4233848d093a0ebc33a89ab10ee26dc49d8d7d02b20414325896f07220a8c104402d800209dc134822b01aa00b45eb821d127500b6026844701aa00b40828db30cee34fc096821d14f100b6000827704d208ac06a893a8037001406a804d00020f841eb83dd1612111c0c580e9171a36cc33b8d3f1ae22aec75b8bb31d5200cc101400581aa001c026802d16e237140008b090316111c2cd8597171a0dd46d98219020e19dc34e8d3f000a006c1b7856b08b6098c5d6402d81aa001c02680e9021a00b40778a26805b111c2cd83d70b320f740c58bd90266052c5ce811d0076111c2cd85970d3a34fc002801b025e0dbc10c856b08b600b45ca4133888e165c5158a3f06ea36cc10c86770d3a00141b784f6823b19dc1728da51741043600083e107ae0f745808b0500022bf4000818f0296286a074cdc5000d0356026800701aa371424886911719035619183171b8a28aa016c1b71699001e02684910096000413d827d04d209dc03f819d021a0354016811d143628bc51f831d144e3adc0038229142628dc50581cb01d10476000827b07c209f413483d704ee0f74191832116122ecc5b88eb7000e08a455d8bad0396080c074c21b037620da06aca1f06462cb2016c00104ee09a42a7822b0922067403f8271005a286c517821d062e03a451583ad048a285c11b8860805b000413b82690a9e08ac03f832306362c245c6802d020e3aa406a8613075a146c6fd8ae4821b013403f84910002067443b4107843a2eca082c21d1739035613b8271048e2cb406a8bb681d3290c0008a1b04e209dc50f824701ab05c40b5404d809a165c025859901aa03a4253811c81d314fc25a40d5802a00042ce859b01aa10f4241853f0855035621784b28177000405d8b17043e2aaa05dc21d1595014e000805315fa297c0dd8b58810b000458c821b159901360258001161a2d540c1826904ee0684026822b178e08745aa8001161a05f441b81b514d901360428001161a28cc0168b55172203a402680bb16ea11440c28a6c810b28cc1388277010a371406a8246810b00040d08a330ada03545988bcb04720212074ca331722034c18c80811751021600081a114662c345aa818304f609c40a380850a6e2f0c0f28194810b02dc04240d5875a2a4a05dc0010b3609a42cb82771d6e118411485648103166c2cb8461153501ae0c3816f166101761f083d707ba07443794053800201740298b1080bb06dc0da8a7080a706e452b404b948e012c5e7805300ba2e941d6814080bb000458e8447031200b418d8db301de19dc5dd8d3f00d5014e5f9804b179e014c5238001163a01745d28081034215b2040c001163a291c0c48b45033a23ca02ec447031200b418d8db312de094473c404b948e012c029805d0c522fca02ec0150272014c000859d0b3609a413b8133045624ec496871d047208ec5a28af709060c2c21e8ba508ae1d02029c05d020a005402e812300022c742ce827b0b3609a413b8053179e120c21e845508ae114c4828bef0e822f745b481c5043a06dc4514053948e014c0a0406b820e04ba029c46d00022c742238a470636014c0c4802d1b6603bc07486770cea2eec5678d3f1afa0204754812f11322fbc10c838f070603541e6810d0155017611a8001163a291c0c4802d04e2166413b8b45048e09141d68ba51bca187c69f8ea901de2fbc5dd8107074e04bc7088447179d014e0008b1d148e062401682710b3209dc029823500d601745a2824501a2016c5d28de50c3e34fc75480ef17de2eec70881070e0e2f3a02ec05300022c745238189005a16742cd83d704e216640ab805d00b2058c0ae8109174a04ac05d8bcf063611b443d884f0fe200746c340bb80022c74523818904d209dc22a8457120a) (ReplayFast.packedGroup 6 0x8a61f4811506e9077e266899e81bb04d40d040d1853203c415c8587069e230c0d681df045203441454081834e037203fc2b101e20a540d38d0506860bac040807f0b61074e75e81d30bba15542ad80b7069d0f1e0a981e681d3079c76a815301d10f1615880f1052a069c17a82eb0686021219bc5c9066d0efe3ce87ee877313346694399899e281210fc3e9121a087c1f48399077e0fb41dc43bf822a056c47343b9822a1f0a1ccc21f021e0e621d9c3bf122d0eb61f58830874f0f0c40e413d8ac2029409e43a187da1dd209cc22b098a000c09c434d80a61452187c03f069908961b0830e825f00a40974001844a000211bc2ab046d0e7e1408cee8413114c104407b890a01ea120c24110a90606158818086ff17240c382cb8526014c2d5421f843e0fa4486421f843e0dfc165839987d20e6400e89bc85970fa44e8421f85ee0fa448683e9073e0dcc1bf84050742172410f8d6704a625c416588b08747094c4ba43a186e60e7c1f489cb024626f21cfc37f07330fa4410439383ea20ba10fc21f02350e4614d838087130fa41ba438183de0b021bfc3e902160dd61f687be86e70fa44c4437191ba132447042fd89fa263217bc3eb07d2273a145c0c7032105160a2803d032104ae24083ae80770a2c10682370b3e00ec068812b1d45093e00d82f7049d02fe05f82fc86cf0fa41f389c486b70d841c4435188a61fb21a7c3fd0c1d019e0d48066869b381475b85ae819337141a6408b8192022a1a6ca9f0657067c19581968693107c73443438392117c0e1433787fa3b22192c56106490cd61b083af00b6370a199c0b70329060e1fe818286630fac1f687b4861f0a5c1b385ab061e3462195c4590959093e0d581c8824316640d381208437093c10d896a849f086c127432981a20324003424f84ae24b2114c20d049d04ae2c4858102550006000861c805f08a401741b39db206ca192c2e7070d0c3e2748568861b0efc4fb430b877e275a183c1311a02071c2d1852e815b006400680ac860322044fc42fb810e078a17cc1a313150bde27484db00350bae2cd8d4e85cb103c61540f58826103c65440d981ea33f406c42dd87da1f6a16dc2ff142206da168c4ff027d0b3614f81f519da0cba043c08705990b3e14f8281054e07bc67642cd80b20362091c1f502450b2e14e81ef1206358a163c26d09a1082e30686a304161ba42b780b305fd0abe2c382fe84cf0ff41b085970b4e34642ad826104ce05d426085c485470c340b0427d856a15fc2e3427786ce14520c3c505030d060e2c3818280bb0ffc02e426f835606a4658426384c60642135c5b7025909a65148eb084c700fc75b8e7b03a5097e15a8672828314240a0405d80ba042212ec4eb1a09092631884ac840f083410342458abe340a121c00507c908fe1198d31083e0034178423b85e2024a11cc2ed119211842d342378512365a118c559003508a61148cad062a3302114c3210636328a10fc4e30b923af210dc25104a624d2104c53b1a1d05c61a588c8824f31e40b88c6680430084093415b8042056a0bac02102e906560108194830b00840c2414b8042052a096c021025900560108014820f008408340e9804203a2101c021089d034e01080d2818f0084063419380422ad205dc021017502de01080b68123008404840818042020203fc02100fd0176010805c80a70084029404d80420132025c021009500b6010802c804b0084012401b8042006a003c0070043064c12d80210e5d07fe149856882c7058c142412389fe01dc09141eb84de0f642e2403380c6112c01941dd99e233d40808e77041502be6d782eb015d076e2b689ba83ab31dc2d18c788117084c04541d3853216ba0e8c011001a03620c5c29d031628d20a3c2970b2e0ac40d38a211a9e051a036c06d03970f9c44241c190ae06fe2758d0301f6071a036c2bf00d904e60008138837703cc2ba40f7863203da0d1c1f10345061e2e48186823b0f1c08e41838572060a0dbc2ab1a99026e136809a8367137420d401380261bc20cec2970bf9026e13d809a80db39941f1806c832b0ff46ad816b029505d61fe814b0b85056e1fe8127851a0abc2e6815b05f504962e485f282470a6c1a881dd0cba097420b40bf817e31440e88c7c82430ae413f40dd852a070a019c03305b635e2051c2b30c8901ae6158c5d01ba315a010c12100d609840918127045208ac21384390042158c051876707ee1ae2010c123024201ac1308127045208ac2af801300422902091c06b05561c94128871c817f13e417e81d503a63112035c8d100d60494134842f084e12bc29f82c480d7210c092806b0b2e1b8c08a83f70d5901ae091812100d62d5457e8175164101ae0918121017e01ac5864125824a23443708289032904961628125024e0b0c13f8121024605240c9419584b21c720c9c1230242065c370418b9c7618ea0c4c5dd1a31061e26a81870b8a0f5468c82650985061e1308d18830b02442e041418b0605020c1c50d0b8d06060a88d4c82ff28840bf408583d202140f1417f8512069c156847300c21a920bec0f7182905be50e82d10316064c600416b835e28920b1ccf71ac5056e09685c28297160c2be801a80c3069c0304147834e3494030c1e31a0a01840e1414187fa16fa09fc5ed1ac504e60df81c104fd04ce0dc8070825f)))) (q (q (ReplayFast.packedGroup 6 0xee00a803109d620fc3008606806300ec08786070062022c00a803b033a1b5409880f3052e165c10682b3034a167c196805302b2028c7188e110331022e00a803b00621b5407982b3047a051c2ee403b802a00c4045808f012a00ec3284095852e0b141368d00811f005401d8031060e1942045c6d50077033c05a882b0062005414b808f022a047c0c2820d055604e40c3855d0b46174c2cb87df032a04ec07d803b111624740f989fc80770aac4fe8a0113da093404a89f9155e022c01d4195838e005209cc2970abe04e43734187841a06343758d6b0152059c17f80191ce106161068187114a06ac196414789c61802067c11b006200540d486068063255c0678015028e065400a883f052e0aac01885d3058900c641f810f030a00c44e4890b103e00744dc4031907e04541fa8030839b00340534185816a20fa018c7dd0f361dc416887c8802b00541ab803082830b1c0ee81571c7e001a018c8db0062074c00a8115039a07b200fc5c9030a0a4c6b481410a12007a0e9c1d302160f244e341d39336074c36a41ed848e1f7a0e9c03103da074c303882b040e24720f6c1d3002a00c40c2885f070218ec67882a713bd074e00a8031030a2802018c215002a00c451881d312e607b41fa87a683db0454018c1d31252074c12b803083a700540e9883e802b00544fe41b7841a2414257864f08fe06da0a6cd2b0a5e07b2056c2930bf6157c37389b1015a04a64658643016d02b60b58161052611340f3869902990056056810f002902b646d882b015a04a415082131302359430886a71c9e277a10ac25112ad04a600a8215041a04a408a8213106a087c3ef83f113d9084e0568a008417047c37388cb03cd04a600a821504260454155820d0416189c09481f1123909361698cf304f904a61468597056a0a1c1f882810abe1b9c26280030251091e1f883f51381084e0568212842b02b41668957140220d412c888a8427247c0d189e0815b02d405686d4835f0604109809111c906564ab80cf84a22602056c24d002b00544cd403184a225a200ac9fd002a236a00dc55f05c500562bd82d9006202b44e3801b05060054067410782a2075c40381e7035e344a067ca0119de277a00ac2b301e60afc200885105260834361801504260604303401591ca041c2ae85110029006e16c80ad00360acc07981fb05060afc2cb8215053628d431e8627032a033c1f88293041a062426282470abe04a2123c9ef19de2752067c2f700370b642008031138e0acc079859710a20a4c10688c306760f941358161019e03141b686e713621364109801b089a122412342d9815a0b62166c3d510550626149818881230a4c15c855d012109f6500832f123909de20084d909ce084c00a8173016e168c736426b83b209f20cac7e1059a1e6a0b5c16b09b2139c199814b0aae09da0b5c8e50832041c2ae8511032902462ab8091016e35340b5815f00a505364d882b90b2e05ac0f481e704e609e40aa80b101a600b41b18da30b5e0e342dc814c812309ac0b58090856b1e6c0d187c8850324540d189d4842713642738090815b236c056821302160e8c085885f146a18ec67a8281056a35944c18cef12f10ad6085885f146a18ec67a810101660ad410a822f06cd0bde12b82f686cf095c17b820d09be0a2a17bc28112b633bc4a142b58502068c16689e0842b0a0448f8cef1221084e056803106ce2722056c57b05ee0a641e680fd0b2e0dfc111863b19ea0f54109820d0159084e1a78d67056a03c435740ad8b0e0d3c1fe829d042a084c05b84e7136202b46a581010bb602cc1a98e3907690f5648e81a313bd0f3601889c68797139c08343c987ea1f7a1d1c823073e20b21c4cd1d0dcd00c601883f50fbe0bde085882a806315ec4fe82bf06820e2417b85dd07ea0e8c01887e087470ac475e8ecd08b60104278438993fa0a741c488db069e13e426681fb146a342431f438991b60dfe14e8a350c7633d410089f8828b0a647608144810b09cc1088084828317240a0837e86cf0e7c4dc43378b461a4a018c0310f1e1f240fd8688858f09cc1634327852e341217bc9df05a22472165c29504650aee24181e6835706ac029417d926601d40be4295890e37140f3418782b23a52090c0f1052a048200fc173003e16420c2c5c9030e0b2c20f8184849b0a342e68e72830b14240c240bd877602f210fc55f0df1060e1c482f707d20d9c08a898903060cdc1d140bd864e02f410f401f9ad214142d98173057603cc2cc85450a96093413f801f03610e5e20a809086eb07d43c8423d852e08f21b9c2bb05f6058206cc2bb01e6166406c423d841a167c11e401f803e058219bc20d0bc90bae1f58998853f270c4f940d9834e03640b0423d841a0ad411e40bb814a02ec0b0423d865a014c2c281591a9908a61f687b2835304c468080730352031c0ab8e94811f165c047421f8aee0e5a02cc2ff036e012402c8dab0d9907de0ae819681b31a6c06c41d38556174c11e40d1866e0d3c68f81d280ff0bac085822907d20e8c11482eb07d2087c17b807f13a203440c1c257127d01fe10f82f700fe051c11483e9119a272c1cf89bc80ff0bac1f4821f00fe060c4e888cd04520a7c1f4821f1042200431d8257058224fc0fb820710f908a6114837285d70fa411482eb0cfe0e8c4c442eb9cc6) (q (ReplayFast.packedGroup 6 0x9c1c784050bba05842ef8293056e01842af86e71362091437c8277010e023a030c4050bba05842ef8293056e042c011815b00c2083419b40d9826a065a047c273042202dc0f2408b8b32165c2ea407f9bee153405b407987d61e0a030c1d10dee017613982fa804f043c013404187d6221a01ec2890f0900ae01e816f0efd009e0c183570306042c04580270432006c011802b0081011e15b80439a42079c0f18d0d1a16121c04d4041880a177c017c2b701fe073c1a982cb11c632ec06c8c4d1876324c6158421085201042568cd50e1a333a011c2b701e6069c147802308e60182015c10b0116009c2028142804f10142ef821900360adc03f8683045e0174013802f0056023c1a082b701fe073c1a988a9030e313461d8c2b00c6011c03c80710c0601042f0813319a900ae1d2802a805f069c14787fe805701fc20285df06a60f4c05282e9008604d425a802f005503661a0835311c6313465d805100e330ec6498c2b00c600a403c86030bc201c409981b519aa1b14633408b8306040c1498219003603fc20280d90bba022c0c485ab06021364098805281b3040c03b81030526086400d82b70bf6058406c814b0abe1b9c4d8812904ee11340e880ad0c5605320a5c1030216052a0adc8e5083215742ab8053016e11340acc48d03cd055e02d8198829710141e78219003605841a982cb029610042cb82b701e6055c47284190112014c31883451265055e273834b049224ca0a5c9a707e21ee2081c2930b2e086400d840500fe05ac2ee808b031216ac26c80530206051e1a988a882630d4c1e98130820701fc20285dd01fe040c098cc4d1876018c6268467039e0d4c1a582951856294465d80470c0a2262081c2b700fe1a0c07983470739023e1b086d880430b545fe401b8036008401d801f0776023c081411f822a1f9a081c18306ae05940c18405020604c40a38245023d051e098810302ca060c1c78405028e047e2ea811e828f083414485970dce157c4d886f9098a13640c686eb013a0b6c0a381671b56005c0d88003046d051e0ab8159000e01a419e8403040504c60818817017a20ca081c3eb02ca20c4080c5cd0cc5036e1f1811a81670a4407e4021803e101408d801f0042006c01d838f07c62204047c2a51da20802010c3e302f1006e051803b003e02cc00d8021011e0454080408f905204540c182170349008600f803b0166006c41483ed004101de1a988e2804304543ec878d03461f1a00dc03b0166056c03f81150036036c51883eb07da1f3c00e87ea803700ec01083eb00fe0454081807700361a9c3088d6313ce09140d9401b8036281c0a38ec5003a04c203bc1150206023c03b814b00fe04540d2c2450349040e08180770296069437384c507da1e2c3e883770f95040e15281030c221a9c047801b0356237a00dc07f0366006c5048ec5003a278a0d9c30b003a0c32047c2a503a5008608a81bf14420fac03f83fd00420a940e083610366023c1db81d300ee052e1f687ce811f0d841fe83250296023c03e41d39da2040a0e0c3fd00421f520dfc3eb07fa00841f687e50f9e068c3ca41ab9406068c4f3415b816600ec00f807f02b628c408a819c82f30f9c413415b875a056c03f811502ca09141f6876c82cb04540bc415b82b60454417807f02f2006c37383a7098a05941bb8824816702cc0c141a587da0f9c3eb801d0f8902ce1ab80b2833b0fac1d0417987da0f9c3b7410187d60b7205cced11ac502ce00f803b1cc605e405980b903060694175819d13f502e61f18101017206fc09183eb07ce2762080c29100fe06ac07e40b382f202cc08083e3033a0f9c4f4419d82462772080c8bb05f2265a05cc3e30c6902ce1f180b9016607bc0fa810081670f8c15280b3033a33d46b189e2833b18ec160810187ce2362059c3e3054a048c0ce863b19ea33c4080832f07ce02cc4ed825f040a25da0cec2c111a902e61f18895133a02e4332840681730a9467a8cf11ac604041978991016602e412f896682f320a40ce81790726206a0bcc3e31136206c0bc8285106105e60bc8640837f0f9c1f589f2833b0a4403f80fd033a06ae2758601037d06760ce81ab03ea07bc40141ab903207c43fe419d87c6226c203866d0bde206c14d82c1100900ee01d88ea82830aa40a0403b833a045401d419d803e060c1ab819d07d6248a0cec183033a00ec0d2c4eb0c0207020cec405033a022c1f38916833b06741f18e62833b0ecc20386650cda33d42f788fb10120a7467580b3040235940ce825f1236088c44e419d91de088c44b41998546396c2264195892a14aa0b2c4ff03e205920c3c40507a622a464941858a060bf200fc01f07da043c08587b282d313fc4c84147865e1f8a098c3f713c9007e00f810b012b0fb43d1408f8a2e121c1d7408b8526022a00fc10b003e00ee1f6879e803f02540c1808f003e042c275860107da096c3c0401f811e042c00f83ed0f2604c43f187cd072213fc31f868b071200ea09cc3eb07da1f9a098c1ef06e9025604a808e819f13ac0c440958146025415f84050bba05a40c140a386ae060a04ac09507da042c3c982cf0f9902561f6810b0fd1023e1f6810b07d61f9a045c55f0cc613842ee403b87da0f9c3e94031807e0bc200ac03b021e0054018803b052e13ac6828217123a20ac4ef801d1401) (ReplayFast.packedGroup 6 0x17e1f5805e80c30174114405f84ae268c02ec0b507d60fb408f405989d60c9a02bcd3100a712d402a405184ae206a027c2570f49012e0c28168808f0e2c18783868037086400d4043899e077a01ec4cb13a500ce14c8124805f0a6475e84d901a500ae0f78162805323ec05c898e8047203440587fb073e204a009c371119d000600080130432006c15c802302420a3c0d381c906860212011c21900360004202817f0045004e0c18001051e086400d81a709ca101410c801b002600040bf80db07d6101410c801b0002060c01483e713e900a60bf80ce800300040c1402784b601b2011c013023500061ab81830432006c00084050026008c1f1803d0235008e0008219003608bc00984050046009c08d80f9052203f4063815d068210141a983d31152061c61d8c4d18f2018c01584b5199e09d430f85e100de00a4615402b82ba079c0c084850655009e15882c8804700040178881080a004c06b8219003608bc011811b052203f406383530056009a017c219003608bc20280130046046c14880fd018e000401782b910b205ac1fe850f0b8605d410c801b00020d04202835307a622a40c3804302a604dc0cd82090065010e454840507a612d4667818f00ad00be0a38219003608bc20280130046046c14880fd018e03e40008341005e05b40a9835303ce0f4c0c38d0d1a16012c61d8c4d185631e466c8063005211e402780418c4201ba017c001004f10141a983d3030e12d4667818f0395008e10c801b055a0a24162800180460f8c202808b0026086400d811b0002009c01780c1041a0ab4144822f041e01442db857f0b0a1b4c0348007027a02c2017c4050432006c011801307c6046c000820d0baa087c0a8820b0301009e10682ad051208bc017834f055e01f4287810306510006202801300460f8c08d8219003600041db8077055a0a241b0802f064a0102000c02307c6004c10c801b080a046c14482ad008e035c1b28001004e010c03f813d00be054c02940439daa0f1c00382e9014a23b2013c4050026008c1f1811b0432006c14482ad008e035c000810106a60f4425a890700ad00061b285d50dce157c01384c5043e1bac116822b000600040d6800700860172023c21900361014009802307c6046c14482ad005e05ac20380130cca33d40ce83eb07da35943d4404180fa011c4598070805f022c2ea86e70abe131426c8003004e087c375822d04fe02740d6800702a620ea013c6e713620212011c1470432006c01180270182009c202802f079e01642ef8289022a06dc483804107e201e202cc0270432006c0438022804f086400d8023005e004c20280d7004e0164056405f826e065a02cc2b90526173403a811b01e203a405b8473035a0a2c1a9802b85960172013c2190036008c202802f002602b41e785cd00ea046c015864f0ada03e406b8341120e0d4c13180551c9a009a015c2b9011e1be42ab80b703cd008e20285d50bba045410c801b005e004c0158023041a0a2437c855700a2162c0af816700921bda028c20d05120162015c013005e035c2c784050baa01d42ee81150432006c156828901160d4c165822f00560174034807b01ba067c003810501aa0554361809b06d60d32015c4070cca33c410c801b059610142ee82ad00260f3c25a890700a2017c02a806103c20bcc0158072805f086400d802f080a05ac056c5df022a1f52023c2b90b6e15f4023407d8a22160c03e402f880a175403a821900360d4c017807b895a391c15d402f80f60d4c05684050baa01d42ee80dd05e604540648055005d02b625a8907039501ee202817a80eb107c21083ca80e302dc03e405f80be1fca030ccf50b4a21aa02fc7f9077e1fd202ec15300bd0156499817d00ea03dc02a405180a221c2029c22f000d014643380bd10f5011e04d81e88067049c6498c67189a335461d81b9006500be1f383ed0f6d009e5fe8c41025e30e2009c18306ae042c0094023830205446fc81e68027086400d80610026009c1c7802302c2011c40a858f005e0d4c0c1402f871e10140844023830600bc013838f0432006c0308663004500be10c801b056e009c1c78013080a0184029805d03a20f3c440802f1ad635a40b981570a2216442a28183189a32ec0288d690a1e2eec0dd80ff039e0d04116829300e1014e0a881d7019603140d680d9000d00be0308027071e220420283cf1776086400d82b700ba06ec0c18061004e0e3c4408405079e086400d8053005d004e085807b02c201840b98219003635a42878027071e02b4288859903760adc69581e304ca06b405d86f7002603cc0c140bb825202ec1cb412988e2142c2c8410991c60f4462e8cbb072a336203dc07b0305040e375813d046101ee03d8061004e0e3c10c801b0047008c017c40506a60f4401740f3804610141e7802e80f70184013838f0432006c2028663079e22040c180538cc60a4c2cb838f056e34642d584d9008e155c0298cbb068e03cc0848c5d072a336403d815881e703cc0de406180c2060a03fc0b706c601fa056c273041a0dca030c405021e177403081608123186404885230a4a332a048ccd10a4e3332030c2190036101408785df0bba01840568027071e086400d8405021e177c2ee8061035e0adc02e81d102160a4c6b585f502b5021e10680910df1018610c801b021e))) (q (ReplayFast.packedGroup 6 0x11c20981110cc6013c00d804900b2294200dc001022e0d640038081008e104c3318355009e0a5c2d58d1909b600b42aa84e914420444205807f005217442cb8033061e0df402a804d1a1e120c23e81e7049616fc00d404f9a62313c00c800d014e00ca023c0010816000414b80cd0002104c0008359052e0d540308081000e00a408b85d10b2e346426284db09d204440018047006602ac113870500ea015a023c089067e005c6a4403380ce00ca003c001081e00041fc835906aa174414b8597000e0d84023804d010608841ad804f019203ec0e1404f80520ebc6878054800f0a5c00084131a3213a426d8a210b560d641aa806107f200a408b85d10b2e001c00b8705067e0f942a38225049e02341818052800f00041aa83f90b2e0a5c2098d1909b613a4510811106b2018403f80290ba2013c1f28225000e04ec03a81c3096a01546e281931c620142027c0850192371469c8d2d052a05dc0274085805218b41048054810700041aa82970b2e13a42318d19038a10240264081881e0002010c067004101fe08c800080bf017c446406781be039c0718bf880b3381408682f0800f0f6c1b48067000d014602c805080fb043c088801480f70154014407985ae00a203bc361147100a6014807700f20fd44d2407986aa00a203bc1170f7501d60d08e9f032d01ce0398075108e21fa03ac4cb099220f2039c9cb108a133c44740718562336a036c11900c7045403181190002017201fc23b012600fc51e406185da2324086405f84b62672028c05110d9016612d825512d5014612d825310d1013e3fb8883111a0b4442d404d84f209ba01ec03d148a303a01ec113063e0c6463f403b909a00ec6438323191100ee18c831b191900ce2078021804203bc0768bf48027004c01984cd007900ce1cc89cc805f1e2426587c080571e441dc87bc802b017c030804f04ae0134036806100be013c12b804d00e201140158357002900ae027800100ba042c028802f05be00ec0158032805f083404f800100ba013c017820700760e441f9863b00b2050404c80b280e3013c12b804d00be018400085df00e201b4022803503f6304a038c04f04ae0134030805f01c600d40378051031601b4022406f800201741fb810b008101b6000805d0352018e1fb8040802b01641fa80408003000400a406180021b5202fc0010c0d017600089fe80b300044e34051800220aa027c001133501360008956809700044ac40458002236a020c0010fbd00ee000891c806b00044fe40338002277a017c001140100a600089ae804f114c71b40238572159a00fc2611cfd007626584c9116d006e04182bc800300041f6801d0f460fb400d801d03060f0c1a987ba80370fb400f801b004e094400e804e803f0fb400f801d0271007e0c1801f005e28c400e87e304d21f3200fc01b07da007401482510f55006e1f6801b003e007412b8330803f00cc00dc10f003e008c00e801b106a09643c040338306006c02c801f0052028c0838257030600743c387b10f5e1dec20384fb03f2199c1a9868b032a1eb2017c01d1cc9009e0878023803a1dca00fc3ed00521fa400ec183000200bc00e83c306a624ea00ec0a3003e008c00e802f0002009c1f5895f073e017a013c027003a00bc00083eb1159009e011801d006a060c00d822f005e0004085885701020f1405082f5009a381c0a981e707d613e44088617125d008e00e802f000200a41f58964803b007c0148183003600bc000805902160d5c0118183007600d41ab801b000200bc00f801d00b20514129802712560e7c4934027830608bc0c8804d03ee009a00ec18300b20fa40198357022a00a4202801c807700d400d802903060d5c00f8115005e00041f4840504a624c400ec5dd003900d6000802f006a0f9c1f58950806b060c1ab801f005e000401d804107ce00d44a640418306006c02c802f00020f9c453403b80520f9c4a94035873e2502017c257003f04541f580a3003e000410d401f80da0fa40148183003610142ee801f13460076117823501f2073c0178ecd1d7a0644233815f0a9e0e141c1804d008a007200fc18307860d4c4c3401d995230ec0ea8c4d00c600d4020814e8037006c087801b003e007412b8228803b042c00dc01b003a0fb43b9401b80360074407811500a200761f6803b003a1e7a01dc01d009600ec12b8183022a0d4c47b88f506ae0f0c13488f880970074014804b07da1e82025c01d005200ec08a825711f900761f6805d009600743e6405d809600a43f4404b83060d5c025801d0036060c030835304ae251449b805d065d018600e811503060d4c0c289850b6a01761e18a288097060c1ab8115003600a402e80291342012c09f899080bb095c4b08123129500a60518001005100ce12988a0805300a401983eb12c500ce014895d006600a404a40338052042c407803303060164030802900ba101414e88ab03f6088c129863b0c7e24b41f38cf50d16253c10080d112a9018602e8029126900ce014801b003e00cc407405f87d62522019c033003600a401d895d024600a44a340338052017400d89348053095c030825700be042c0c1806f053203f4019821900ba206c4ce898f005222fc0a281a311f608bc026825112d609640fb886c8053060c12e835300520f0c4c3406f84ae0174036c3e71325) (q (ReplayFast.packedGroup 6 0x1ec027807f1b8a001471e80971c720d8400b800d0016357c01d83e511a602340018a210292066c039400580ce01e40378001000a01ec027807f0012001c00180391a5a08cc00b805d06c212f42cb83e4800f00440048006800301d403f8013000201ec176800f0e0a38e4048400f80fe003c000807b05da01bc03c802c8027003c03f807b009e01dc03c807f00f600041768005002601bc01a8041198e32cc0248cd48027003c03f8d3b1d560064006806f00ea02a4035401180123372007c07f00f600041768028800f338c2928c988003001402780071a1601e4000800900fe00440078cdc8023001402780071a1601e4000800900fe0044292800f19310046002804f000e342c03c8001001201fc671800f82e200a2004c0090a42149c64d400999be148c64a400180f2001c248845308aa0d4400085a7001e01b4004400f80da114c03c807f00020d4422c8457000a01ec6358cb3187e32640da804503fa22d445b4009800a01ec027801d00e6004c04481fd0095001e210841f009e02040038079012617141308025009e001c03c809303d602042e2826d04c20d0c007807f00a2001403d84f300de0022007c421083e01ec03f89f11a5a298404c4009801200fc01a40099ab2010c019400780f201fc0278541001201ec00b8d5f01260ae42cc80071b8a38f40f182790755002603f8e39000f01bc003804f00fe011c03140078102166403d807f05de003c0068d5f00d238e41f2807f00f60bbc0088423009e0db4003839b0129001e03f807b1ab20182002c07b009e01fc003801b1a82071c037807900ea00146ac82ed05de08e420f800d1a5a015401583f1053d0016033801b00ae01ec027807f000a11841bc82f1001e00346af806900123b642a3859904e209ec01b8518800b01bc03d807f0036015c2998005010e08fc0304005809e01fc002806700f201bc00d805700f600c41bd8d0b0a820ae4049801507ca02bc13c81e300e2054c0478470802b015c027807f00f6006c018854100f2342c049807d00de01b400a802f00ca11c40eb805e803701bc03f804d000e015c03d804f00fe38f404b8e39010a005c03c80751abe008428c81d90a82011c02c801b0046288400f83ab0b85006e133801a8043013c02b807b00fe38e400b8d5f00ea01e402d8e3d010a025c6e2800701063464682802300060eac19a87050041008e4e583f50055001e02b807b009e01fc03c80391bd634bc15c8023000e383427988af025a09940378a4900c5001e03f807b009e015c01c8deb1a5e0ae400380271c6e117404d806f00c5026e6e28d84808f11f4023408b80fe01bc030402980fe01bc014405780de015c03f808b1b8a0182045c08b00f202fa045c1e7009e248202bc04f00fe026c240847f090601bc0f38057113e248202bc3c100ae022c4fd409b809e01fc023409180de013603c804c80ef00e4023405d810a01da029c085008e0174095404380aa02442938523197e014c617403f8086149c6608ccf009232b200ac03f0029026604c8014811f023c00a4095812a0052049c0930029008e01180148117047400a4087947a0052042c3f9002902061fd801480ff0d6400a407b86aa005203cc4130029019e20580148053005420980288073019c01c403783c607a4685803680eb045c00a406b80d601d40708bfe80eb03ac0728c5480df103c00a4063867201ea030c0750029011e25a8001095900560318014805301bc01480f500c2333a014c047005232b2037c07f1855017625a80011a1d014600084b4809f0d7400a835d00c501360408ca9013630aa025c70f09f61a7a022c83d00f22102021c045010a010c0288ca0808b329c665804d197101062918cd71992012465a4035990a322c0248c928003116422b845308aa129c254843f02da027c6e2809d06be00040378341006a022c04380a10bbe045402083d306de012c170804480973194602804f18c5011610e808b0002306c07183f718b60b0c0258241045500d6253809d08a611640e3803500020114265805c813b103c04e40a188a611546618309009e30ca04ec4a9013e371422b84130102027204fc4a70952107c19540818102014c0148ca2813b0b9407a809b809e32ea04cc3f90752090a04ac40d01270c140118540811302244df84cd11ad00fe1b083f9007e024c20f802f002e34b41d883af0b0e349a046c6e70abe32ba02ac08d012a014402a8c28812b308c0238cb8811f0fe42b681db018502366168ccb00a632f2045cc37198e013c6594059811630a460d80591859022e0458ca7008e32aa045c0610052332a044c4cb09922312043c087184630a40248c1a810f021c65380531941021e014804f1971010e0428caa805f1084173833e805700ac3c984cd005d00764d1801d117a132c02189ca810b01640248cbc80eb104c03a808500a601546674085984a330420780471975020e1308dfc810330740248c2480ff30c402c8c1c80eb30ac61880511849019e003834880530c7c0144061864200a202cc31d0051015e1de802880ab0c6c0144053863200a2028c3170051013e18a8028809b0c4c0144049862200a2023c3230051009e2968026807b115c018403b80320732019c029007a356401d402d805200847558a50803734640ff85a6800f00041ac802906aa045c14b80070102) (ReplayFast.packedGroup 1 0x1fc027800100de000c0028a2d06c2014a002c07f000601ec037804d00f200f452c4003811601d4033806f0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24015 : (runProg 6 (evenMask 217) (s24015,get4 s24015 0) p24015).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1.H4 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 35] [16] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4257 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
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
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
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
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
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
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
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
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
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
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 58] [12] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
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
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h12 h28 h46 h60 h64 h72 h76 h80 h88 h103 h104 h124
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u71 := (R u104 (R u80 (R u72 Z388 72) 80) 104)
  have u70 := (R u104 (R u80 (R u72 Z394 72) 80) 104)
  have u68 := (R u104 (R u80 (R u72 Z397 72) 80) 104)
  have u16 := (R u80 Z777 80)
  have u92 := (R u28 Z1413 28)
  have u29 := Z1466
  have u93 := Z1467
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u46 (R u45 Z2297 45) 46)
  have u41 := (R u46 (R u45 Z2298 45) 46)
  have u37 := (R u46 (R u45 Z2299 45) 46)
  have u61 := (R u46 (R u45 Z2300 45) 46)
  have u13 := (R u46 (R u45 Z2301 45) 46)
  have u110 := (R u46 Z2329 46)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s24015 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5216,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1224 u8 8),(R (R Z5867 u60 60) u124 124),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u109 Z2424 109),(R (R Z6794 u68 68) u88 88),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3382⟩,⟨⟨(R u65 Z434 65),(R Z5393 u103 103),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1502 29),(R Z6102 u71 71),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2604 113),(R Z7645 u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3811⟩,⟨⟨(R (R (R Z747 u13 13) u16 16) u47 47),(R Z5543 u103 103),(R (R (R Z747 u13 13) u16 16) u47 47),(R (R (R Z747 u13 13) u16 16) u47 47)⟩,⟨Z1791,Z6364,Z1791,Z1791⟩,Z2805,(R (R Z4360 u60 60) u124 124)⟩,⟨⟨Z999,(R (R Z5699 u60 60) u124 124),Z999,Z999⟩,⟨Z2177,Z6560,Z2177,Z2177⟩,Z3041,(R (R Z5085 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5282 u60 60) u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1327,(R (R Z5982 u68 68) u88 88),Z1327,Z1327⟩,⟨(R u113 Z2507 113),(R Z6850 u68 68),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3501⟩,⟨⟨Z503,Z5431,Z503,Z503⟩,⟨(R u29 Z1565 29),(R Z6156 u71 71),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R Z2654 u60 60),Z7736,(R Z2654 u60 60),(R Z2654 u60 60)⟩,Z3881⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5581 u60 60) u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1834,(R Z6404 u88 88),Z1834,Z1834⟩,Z2841,Z4476⟩,⟨⟨(R (R (R Z1041 u68 68) u88 88) u92 92),Z5749,(R (R (R Z1041 u68 68) u88 88) u92 92),(R (R (R Z1041 u68 68) u88 88) u92 92)⟩,⟨Z2222,Z6596,Z2222,Z2222⟩,(R u46 Z3175 46),Z5114⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5320,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1400,(R Z6022 u68 68),Z1400,Z1400⟩,⟨(R u49 Z2523 49),(R Z7061 u71 71),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3618⟩,⟨⟨Z525,Z5464,Z525,Z525⟩,⟨(R (R Z1630 u16 16) u64 64),Z6214,(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u113 Z2719 113),(R Z7786 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z4194⟩,⟨⟨Z932,(R Z5625 u103 103),Z932,Z932⟩,⟨Z1924,Z6444,Z1924,Z1924⟩,Z2893,Z4588⟩,⟨⟨Z1139,Z5797,Z1139,Z1139⟩,⟨(R u12 Z2257 12),Z6658,(R u12 Z2257 12),(R u12 Z2257 12)⟩,Z3259,Z5163⟩⟩,⟨⟨⟨(R Z164 u8 8),Z5340,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u93 Z1484 93),(R Z6062 u70 70),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2556 113),(R Z7506 u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3729⟩,⟨⟨(R u12 Z569 12),Z5508,(R u12 Z569 12),(R u12 Z569 12)⟩,⟨Z1737,Z6258,Z1737,Z1737⟩,⟨Z2774,Z7844,Z2774,Z2774⟩,(R (R Z4302 u60 60) u124 124)⟩,⟨⟨Z981,Z5649,Z981,Z981⟩,⟨(R u109 Z2110 109),(R Z6484 u88 88),(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z2992,Z4713⟩,⟨⟨Z1192,(R Z5831 u103 103),Z1192,Z1192⟩,⟨(R u109 Z2325 109),Z6692,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3317,Z5186⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z5232 u60 60) u124 124),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u29 Z1255 29),(R (R Z5954 u68 68) u70 70),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u104 Z2469 104),(R Z6812 u68 68),(R u104 Z2469 104),(R u104 Z2469 104)⟩,Z3405⟩,⟨⟨(R u65 Z447 65),Z5408,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1527 93),(R Z6120 u71 71),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2614 113),(R Z7654 u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3826⟩,⟨⟨(R Z776 u71 71),Z5547,(R Z776 u71 71),(R Z776 u71 71)⟩,⟨(R Z1814 u103 103),Z6376,(R Z1814 u103 103),(R Z1814 u103 103)⟩,Z2818,Z4383⟩,⟨⟨(R u28 Z1003 28),(R (R Z5722 u60 60) u124 124),(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨(R Z2184 u110 110),(R Z6568 u64 64),(R Z2184 u110 110),(R Z2184 u110 110)⟩,Z3045,Z5093⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5300 u60 60) u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1354 u92 92),(R Z5994 u68 68),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u113 Z2511 113),(R Z6864 u68 68),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3542⟩,⟨⟨(R Z507 u76 76),Z5439,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u29 Z1569 29),Z6178,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨Z2670,(R Z7753 u64 64),Z2670,Z2670⟩,Z3950⟩,⟨⟨Z883,Z5593,Z883,Z883⟩,⟨Z1847,Z6416,Z1847,Z1847⟩,(R (R Z2864 u40 40) u64 64),Z4516⟩,⟨⟨(R u93 Z1076 93),(R (R Z5771 u60 60) u124 124),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2229,Z6632,Z2229,Z2229⟩,Z3206,Z5136⟩⟩,⟨⟨⟨(R u1 Z90 1),Z5327,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1409 u92 92),(R (R Z6030 u70 70) u71 71),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u49 Z2528 49),(R (R (R Z7117 u64 64) u71 71) u88 88),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3635⟩,⟨⟨Z554,Z5476,Z554,Z554⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6222,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2748,(R Z7793 u64 64),Z2748,Z2748⟩,(R (R Z4244 u60 60) u124 124)⟩,⟨⟨Z957,(R Z5630 u103 103),Z957,Z957⟩,⟨Z1956,(R Z6456 u88 88),Z1956,Z1956⟩,(R u113 Z2933 113),Z4616⟩,⟨⟨(R (R Z1145 u70 70) u88 88),Z5810,(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,⟨Z2270,Z6666,Z2270,Z2270⟩,Z3292,(R Z5167 u103 103)⟩⟩,⟨⟨⟨Z256,(R (R Z5360 u60 60) u124 124),Z256,Z256⟩,⟨(R u93 Z1488 93),(R Z6076 u70 70),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u49 Z2576 49),Z7559,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3762⟩,⟨⟨(R u28 (R u12 Z579 12) 28),Z5517,(R u28 (R u12 Z579 12) 28),(R u28 (R u12 Z579 12) 28)⟩,⟨Z1756,Z6272,Z1756,Z1756⟩,Z2778,Z4314⟩,⟨⟨Z986,Z5658,Z986,Z986⟩,⟨(R u109 Z2122 109),(R (R Z6492 u64 64) u88 88),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R Z2996 u124 124),(R (R Z4724 u60 60) u124 124)⟩,⟨⟨(R (R Z1198 u71 71) u88 88),Z5839,(R (R Z1198 u71 71) u88 88),(R (R Z1198 u71 71) u88 88)⟩,⟨(R u46 (R u45 Z2331 45) 46),(R Z6700 u64 64),(R u46 (R u45 Z2331 45) 46),(R u46 (R u45 Z2331 45) 46)⟩,Z3325,(R (R Z5191 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5245,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u93 Z1287 93),(R Z5962 u68 68),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u80 Z2480 80),(R (R Z6823 u68 68) u88 88),(R u80 Z2480 80),(R u80 Z2480 80)⟩,Z3465⟩,⟨⟨Z465,(R (R Z5415 u60 60) u124 124),Z465,Z465⟩,⟨(R u93 Z1532 93),(R Z6132 u71 71),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨Z2628,(R Z7669 u88 88),Z2628,Z2628⟩,Z3854⟩,⟨⟨(R u80 (R u72 Z812 72) 80),(R Z5561 u103 103),(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨Z1820,Z6384,Z1820,Z1820⟩,Z2831,Z4400⟩,⟨⟨Z1008,(R Z5731 u103 103),Z1008,Z1008⟩,⟨Z2197,Z6580,Z2197,Z2197⟩,(R Z3049 u124 124),Z5098⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5310 u60 60) u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1358,(R Z6006 u68 68),Z1358,Z1358⟩,⟨(R u113 Z2515 113),(R (R Z6873 u64 64) u68 68),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3547⟩,⟨⟨(R Z511 u76 76),Z5445,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u93 Z1590 93),Z6194,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2677,Z7761,Z2677,Z2677⟩,Z4148⟩,⟨⟨Z920,Z5597,Z920,Z920⟩,⟨(R u104 Z1855 104),Z6428,(R u104 Z1855 104),(R u104 Z1855 104)⟩,(R u104 Z2869 104),(R (R Z4544 u60 60) u124 124)⟩,⟨⟨Z1091,(R (R Z5783 u60 60) u124 124),Z1091,Z1091⟩,⟨Z2237,Z6640,Z2237,Z2237⟩,Z3211,Z5144⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5331,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u28 (R u12 Z1416 12) 28),(R Z6038 u70 70),(R u28 (R u12 Z1416 12) 28),(R u28 (R u12 Z1416 12) 28)⟩,⟨(R u49 Z2532 49),(R (R Z7169 u64 64) u71 71),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3642⟩,⟨⟨Z558,(R Z5482 u103 103),Z558,Z558⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6238,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2756,Z7823,Z2756,Z2756⟩,Z4257⟩,⟨⟨Z967,Z5636,Z967,Z967⟩,⟨(R (R (R Z2001 u37 37) u40 40) u47 47),(R Z6468 u88 88),(R (R (R Z2001 u37 37) u40 40) u47 47),(R (R (R Z2001 u37 37) u40 40) u47 47)⟩,(R Z2967 u60 60),Z4660⟩,⟨⟨Z1154,(R (R Z5815 u60 60) u124 124),Z1154,Z1154⟩,⟨(R (R Z2293 u76 76) u124 124),Z6674,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,Z3304,(R Z5171 u103 103)⟩⟩,⟨⟨⟨(R Z270 u8 8),Z5376,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R u93 Z1492 93),(R Z6084 u70 70),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u49 Z2586 49),(R (R Z7577 u64 64) u88 88),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3767⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z5529 u60 60) u124 124),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1761,Z6280,Z1761,Z1761⟩,Z2783,Z4332⟩,⟨⟨(R u28 Z991 28),(R Z5672 u103 103),(R u28 Z991 28),(R u28 Z991 28)⟩,⟨Z2150,Z6544,Z2150,Z2150⟩,Z3011,Z5068⟩,⟨⟨Z1205,(R (R Z5847 u60 60) u124 124),Z1205,Z1205⟩,⟨(R u46 (R u45 Z2336 45) 46),(R Z6710 u64 64),(R u46 (R u45 Z2336 45) 46),(R u46 (R u45 Z2336 45) 46)⟩,Z3351,Z5198⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5264,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1307,(R Z5974 u68 68),Z1307,Z1307⟩,⟨(R u49 Z2497 49),(R Z6842 u68 68),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3495⟩,⟨⟨Z491,Z5422,Z491,Z491⟩,⟨(R u93 Z1536 93),(R Z6148 u71 71),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R Z2650 u60 60),(R (R Z7681 u64 64) u88 88),(R Z2650 u60 60),(R Z2650 u60 60)⟩,Z3866⟩,⟨⟨(R u80 (R u72 Z823 72) 80),Z5572,(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨Z1827,Z6396,Z1827,Z1827⟩,(R Z2837 u103 103),Z4420⟩,⟨⟨(R (R Z1037 u88 88) u92 92),Z5741,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z2217,Z6588,Z2217,Z2217⟩,(R u109 (R u93 Z3147 93) 109),Z5109⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5316,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u28 Z1369 28),(R Z6014 u68 68),(R u28 Z1369 28),(R u28 Z1369 28)⟩,⟨(R u113 Z2519 113),(R Z6925 u70 70),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3613⟩,⟨⟨(R u12 Z518 12),Z5457,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u93 Z1594 93),Z6206,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2682 49),Z7777,(R u49 Z2682 49),(R u49 Z2682 49)⟩,(R (R Z4178 u60 60) u124 124)⟩,⟨⟨Z925,Z5611,Z925,Z925⟩,⟨(R Z1868 u68 68),Z6436,(R Z1868 u68 68),(R Z1868 u68 68)⟩,Z2877,Z4573⟩,⟨⟨Z1111,(R Z5791 u103 103),Z1111,Z1111⟩,⟨(R u12 Z2246 12),(R Z6650 u64 64),(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z3243,Z5151⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5336,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u28 (R u12 Z1427 12) 28),(R Z6050 u70 70),(R u28 (R u12 Z1427 12) 28),(R u28 (R u12 Z1427 12) 28)⟩,⟨(R u113 Z2552 113),Z7285,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3651⟩,⟨⟨(R Z562 u76 76),Z5490,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1733,(R Z6246 u88 88),Z1733,Z1733⟩,⟨Z2768,(R Z7832 u64 64),Z2768,Z2768⟩,Z4274⟩,⟨⟨Z971,Z5645,Z971,Z971⟩,⟨(R u104 (R u72 Z2074 72) 104),(R Z6476 u88 88),(R u104 (R u72 Z2074 72) 104),(R u104 (R u72 Z2074 72) 104)⟩,Z2982,Z4688⟩,⟨⟨Z1165,(R Z5821 u103 103),Z1165,Z1165⟩,⟨(R u109 Z2321 109),Z6682,(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R Z3313 u124 124),Z5179⟩⟩,⟨⟨⟨(R Z321 u8 8),Z5380,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R u93 Z1496 93),(R Z6092 u70 70),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2590 49),(R Z7617 u64 64),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3795⟩,⟨⟨Z671,Z5538,Z671,Z671⟩,⟨Z1770,Z6350,Z1770,Z1770⟩,Z2787,(R Z4340 u103 103)⟩,⟨⟨Z995,(R Z5682 u103 103),Z995,Z995⟩,⟨Z2170,Z6552,Z2170,Z2170⟩,(R Z3023 u60 60),Z5074⟩,⟨⟨Z1214,(R (R Z5854 u60 60) u124 124),Z1214,Z1214⟩,⟨(R u109 Z2409 109),(R Z6757 u68 68),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3359,Z5207⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5218,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1225 u8 8),(R (R Z5869 u60 60) u124 124),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R Z2433 u103 103),(R Z6800 u68 68),(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3384⟩,⟨⟨(R u65 Z440 65),(R (R (R Z5394 u60 60) u103 103) u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1503 29),(R Z6106 u71 71),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2605 113),(R Z7646 u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3813⟩,⟨⟨(R (R (R Z748 u13 13) u16 16) u47 47),Z5544,(R (R (R Z748 u13 13) u16 16) u47 47),(R (R (R Z748 u13 13) u16 16) u47 47)⟩,⟨Z1811,Z6366,Z1811,Z1811⟩,Z2807,Z4364⟩,⟨⟨(R u28 Z1000 28),Z5701,(R u28 Z1000 28),(R u28 Z1000 28)⟩,⟨Z2178,Z6562,Z2178,Z2178⟩,Z3042,Z5086⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5287 u103 103),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1341,(R (R Z5984 u68 68) u88 88),Z1341,Z1341⟩,⟨(R u113 Z2508 113),(R Z6851 u68 68),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3505⟩,⟨⟨Z504,Z5433,Z504,Z504⟩,⟨(R u29 Z1566 29),(R Z6158 u71 71),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2661,(R Z7740 u64 64),Z2661,Z2661⟩,Z3882⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5584 u60 60) u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1838,Z6410,Z1838,Z1838⟩,Z2844,Z4492⟩,⟨⟨Z1042,(R (R Z5750 u60 60) u124 124),Z1042,Z1042⟩,⟨Z2223,(R Z6598 u64 64),Z2223,Z2223⟩,Z3195,(R (R Z5124 u60 60) u124 124)⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u70 70),Z5322,(R (R Z87 u68 68) u70 70),(R (R Z87 u68 68) u70 70)⟩,⟨Z1406,(R Z6024 u68 68),Z1406,Z1406⟩,⟨(R u49 Z2524 49),(R Z7100 u71 71),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3619⟩,⟨⟨Z531,Z5467,Z531,Z531⟩,⟨(R u80 Z1648 80),Z6216,(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨Z2731,Z7788,Z2731,Z2731⟩,Z4196⟩,⟨⟨Z933,(R Z5627 u103 103),Z933,Z933⟩,⟨Z1943,(R Z6446 u64 64),Z1943,Z1943⟩,(R u49 Z2895 49),Z4596⟩,⟨⟨(R (R Z1142 u70 70) u88 88),Z5798,(R (R Z1142 u70 70) u88 88),(R (R Z1142 u70 70) u88 88)⟩,⟨(R u12 Z2260 12),Z6660,(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3260,Z5164⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5342,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1485 93),(R Z6066 u70 70),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2557 113),Z7526,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3756⟩,⟨⟨(R u28 (R u12 Z573 12) 28),Z5511,(R u28 (R u12 Z573 12) 28),(R u28 (R u12 Z573 12) 28)⟩,⟨Z1749,Z6260,Z1749,Z1749⟩,⟨Z2775,(R Z7845 u64 64),Z2775,Z2775⟩,Z4306⟩,⟨⟨Z982,(R (R Z5650 u60 60) u124 124),Z982,Z982⟩,⟨(R u109 Z2115 109),(R Z6486 u88 88),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R Z2993 u124 124),Z4716⟩,⟨⟨(R (R Z1195 u71 71) u88 88),(R (R (R Z5832 u60 60) u103 103) u124 124),(R (R Z1195 u71 71) u88 88),(R (R Z1195 u71 71) u88 88)⟩,⟨(R u109 Z2326 109),Z6694,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3318,(R (R Z5187 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5239 u103 103),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u29 Z1266 29),(R (R Z5956 u68 68) u70 70),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u104 (R u80 Z2470 80) 104),(R (R Z6819 u68 68) u88 88),(R u104 (R u80 Z2470 80) 104),(R u104 (R u80 Z2470 80) 104)⟩,Z3460⟩,⟨⟨Z455,(R (R Z5409 u60 60) u124 124),Z455,Z455⟩,⟨(R u93 Z1528 93),(R (R Z6122 u71 71) u88 88),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2615 113),(R (R Z7659 u64 64) u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3829⟩,⟨⟨(R u80 (R u72 Z805 72) 80),Z5554,(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨Z1815,Z6378,Z1815,Z1815⟩,Z2820,Z4384⟩,⟨⟨(R u28 Z1004 28),(R Z5726 u103 103),(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨(R Z2185 u110 110),Z6574,(R Z2185 u110 110),(R Z2185 u110 110)⟩,(R Z3046 u124 124),(R Z5094 u103 103)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5304 u60 60) u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1355 u92 92),(R Z5996 u68 68),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u113 Z2512 113),(R (R Z6868 u64 64) u68 68),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3543⟩,⟨⟨(R Z508 u76 76),(R (R Z5440 u60 60) u124 124),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u93 Z1580 93),Z6180,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2673,Z7754,Z2673,Z2673⟩,Z3958⟩,⟨⟨Z904,Z5594,Z904,Z904⟩,⟨(R u104 Z1849 104),Z6422,(R u104 Z1849 104),(R u104 Z1849 104)⟩,(R (R Z2865 u40 40) u64 64),Z4520⟩,⟨⟨(R u93 Z1077 93),(R (R Z5776 u60 60) u124 124),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2232,Z6634,Z2232,Z2232⟩,(R Z3207 u110 110),Z5137⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5328,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1410 u92 92),(R (R Z6032 u70 70) u71 71),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u49 Z2529 49),(R Z7154 u71 71),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3637⟩,⟨⟨Z555,Z5477,Z555,Z555⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6224,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2749,Z7818,Z2749,Z2749⟩,Z4248⟩,⟨⟨Z959,(R Z5631 u103 103),Z959,Z959⟩,⟨(R u104 Z1962 104),(R Z6458 u88 88),(R u104 Z1962 104),(R u104 Z1962 104)⟩,(R u113 Z2934 113),Z4620⟩,⟨⟨(R Z1146 u70 70),(R (R Z5811 u60 60) u124 124),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z2279,Z6668,Z2279,Z2279⟩,Z3293,(R Z5168 u103 103)⟩⟩,⟨⟨⟨Z267,Z5362,Z267,Z267⟩,⟨(R u93 Z1489 93),(R Z6078 u70 70),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2577 49),(R Z7560 u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3763⟩,⟨⟨(R u12 Z580 12),(R (R Z5518 u60 60) u124 124),(R u12 Z580 12),(R u12 Z580 12)⟩,⟨Z1758,Z6274,Z1758,Z1758⟩,Z2780,Z4315⟩,⟨⟨Z988,(R (R Z5660 u60 60) u124 124),Z988,Z988⟩,⟨(R u109 Z2128 109),Z6534,(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z2997,(R (R Z4728 u60 60) u124 124)⟩,⟨⟨(R (R Z1199 u71 71) u88 88),(R (R Z5840 u60 60) u124 124),(R (R Z1199 u71 71) u88 88),(R (R Z1199 u71 71) u88 88)⟩,⟨(R u46 (R u45 Z2332 45) 46),Z6702,(R u46 (R u45 Z2332 45) 46),(R u46 (R u45 Z2332 45) 46)⟩,Z3328,Z5192⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5246,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u93 Z1292 93),(R Z5964 u68 68),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u104 (R u80 Z2481 80) 104),(R (R (R Z6828 u64 64) u68 68) u88 88),(R u104 (R u80 Z2481 80) 104),(R u104 (R u80 Z2481 80) 104)⟩,Z3488⟩,⟨⟨(R u12 Z471 12),(R (R Z5416 u60 60) u124 124),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u93 Z1533 93),(R Z6134 u71 71),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨Z2644,(R (R Z7672 u64 64) u88 88),Z2644,Z2644⟩,Z3855⟩,⟨⟨(R u80 Z813 80),Z5566,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1821,Z6386,Z1821,Z1821⟩,(R Z2834 u103 103),Z4408⟩,⟨⟨(R u28 Z1009 28),(R (R Z5735 u60 60) u124 124),(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨Z2198,Z6582,Z2198,Z2198⟩,(R Z3050 u124 124),(R (R Z5099 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5311 u60 60) u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1359 u92 92),(R Z6008 u68 68),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u113 Z2516 113),(R Z6875 u68 68),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3550⟩,⟨⟨Z512,Z5448,Z512,Z512⟩,⟨(R u93 Z1591 93),Z6196,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2678 u124 124),(R Z7762 u64 64),(R Z2678 u124 124),(R Z2678 u124 124)⟩,Z4152⟩,⟨⟨Z921,Z5603,Z921,Z921⟩,⟨(R u104 Z1856 104),Z6430,(R u104 Z1856 104),(R u104 Z1856 104)⟩,Z2871,Z4548⟩,⟨⟨Z1095,Z5785,Z1095,Z1095⟩,⟨Z2238,Z6644,Z2238,Z2238⟩,(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R Z5145 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z5332 u103 103),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u28 (R u12 Z1419 12) 28),(R Z6040 u70 70),(R u28 (R u12 Z1419 12) 28),(R u28 (R u12 Z1419 12) 28)⟩,⟨(R u113 Z2549 113),Z7181,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3644⟩,⟨⟨(R Z559 u76 76),(R Z5484 u103 103),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6240,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2757,Z7825,Z2757,Z2757⟩,Z4260⟩,⟨⟨Z968,Z5637,Z968,Z968⟩,⟨(R u104 (R u72 Z2069 72) 104),(R Z6470 u88 88),(R u104 (R u72 Z2069 72) 104),(R u104 (R u72 Z2069 72) 104)⟩,(R Z2970 u60 60),Z4668⟩,⟨⟨Z1155,Z5816,Z1155,Z1155⟩,⟨(R (R Z2294 u76 76) u124 124),Z6676,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,Z3305,(R (R Z5175 u60 60) u124 124)⟩⟩,⟨⟨⟨Z314,Z5377,Z314,Z314⟩,⟨(R u93 Z1493 93),(R Z6086 u70 70),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2587 49),Z7599,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3774⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5531,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1762,Z6288,Z1762,Z1762⟩,Z2784,Z4334⟩,⟨⟨Z992,Z5675,Z992,Z992⟩,⟨Z2151,Z6546,Z2151,Z2151⟩,Z3012,(R (R Z5070 u60 60) u124 124)⟩,⟨⟨Z1208,Z5848,Z1208,Z1208⟩,⟨(R u46 (R u45 Z2337 45) 46),(R Z6712 u64 64),(R u46 (R u45 Z2337 45) 46),(R u46 (R u45 Z2337 45) 46)⟩,Z3352,(R Z5200 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5265 u60 60) u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u28 Z1321 28),(R Z5976 u68 68),(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨(R u49 Z2498 49),(R Z6843 u68 68),(R u49 Z2498 49),(R u49 Z2498 49)⟩,Z3496⟩,⟨⟨Z492,(R Z5423 u103 103),Z492,Z492⟩,⟨(R u29 Z1555 29),(R Z6150 u71 71),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2651,(R (R Z7684 u64 64) u88 88),Z2651,Z2651⟩,Z3868⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z5573,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨Z1828,(R Z6398 u64 64),Z1828,Z1828⟩,(R Z2838 u103 103),Z4432⟩,⟨⟨(R (R Z1038 u68 68) u88 88),(R (R Z5744 u60 60) u124 124),(R (R Z1038 u68 68) u88 88),(R (R Z1038 u68 68) u88 88)⟩,⟨Z2218,Z6590,Z2218,Z2218⟩,(R u109 (R u93 Z3150 93) 109),Z5110⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5317,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u28 Z1370 28),(R Z6016 u68 68),(R u28 Z1370 28),(R u28 Z1370 28)⟩,⟨(R u113 Z2520 113),(R (R Z7021 u64 64) u70 70),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3614⟩,⟨⟨(R u12 Z519 12),Z5458,(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u93 Z1595 93),Z6208,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2708 113),(R Z7781 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩,(R (R Z4180 u60 60) u124 124)⟩,⟨⟨Z926,(R (R Z5614 u60 60) u124 124),Z926,Z926⟩,⟨(R u109 Z1905 109),Z6438,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u104 Z2878 104),Z4576⟩,⟨⟨Z1114,(R Z5792 u103 103),Z1114,Z1114⟩,⟨(R u12 Z2249 12),(R Z6652 u64 64),(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3245,(R (R Z5154 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5337 u60 60) u124 124),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u28 (R u12 Z1430 12) 28),(R Z6052 u70 70),(R u28 (R u12 Z1430 12) 28),(R u28 (R u12 Z1430 12) 28)⟩,⟨(R u113 Z2553 113),Z7357,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3684⟩,⟨⟨(R Z563 u76 76),(R (R Z5500 u60 60) u124 124),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1734,(R Z6248 u88 88),Z1734,Z1734⟩,⟨Z2769,Z7835,Z2769,Z2769⟩,Z4278⟩,⟨⟨Z972,Z5646,Z972,Z972⟩,⟨(R u104 (R u72 Z2075 72) 104),(R Z6478 u88 88),(R u104 (R u72 Z2075 72) 104),(R u104 (R u72 Z2075 72) 104)⟩,Z2989,(R (R Z4700 u60 60) u124 124)⟩,⟨⟨Z1167,(R Z5822 u103 103),Z1167,Z1167⟩,⟨(R u109 Z2322 109),Z6684,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3314,Z5181⟩⟩,⟨⟨⟨(R Z323 u8 8),Z5381,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u93 Z1497 93),(R Z6094 u70 70),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2591 49),Z7625,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3797⟩,⟨⟨(R u80 Z709 80),(R (R Z5539 u60 60) u124 124),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨Z1787,(R Z6354 u88 88),Z1787,Z1787⟩,Z2795,Z4344⟩,⟨⟨Z996,Z5694,Z996,Z996⟩,⟨Z2171,Z6554,Z2171,Z2171⟩,Z3025,Z5077⟩,⟨⟨Z1216,(R (R Z5857 u60 60) u124 124),Z1216,Z1216⟩,⟨(R u109 Z2411 109),(R (R Z6763 u64 64) u68 68),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3372,Z5209⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5219 u60 60) u124 124),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1226 u8 8),Z5871,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z2435,(R Z6801 u68 68),Z2435,Z2435⟩,Z3385⟩,⟨⟨(R u65 Z441 65),(R (R Z5400 u60 60) u124 124),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u29 Z1504 29),(R Z6114 u71 71),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2612 113),(R (R Z7651 u64 64) u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3816⟩,⟨⟨(R u80 Z757 80),Z5545,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R Z1812 u103 103),Z6368,(R Z1812 u103 103),(R Z1812 u103 103)⟩,Z2815,Z4381⟩,⟨⟨Z1001,(R Z5709 u103 103),Z1001,Z1001⟩,⟨Z2182,Z6564,Z2182,Z2182⟩,Z3043,Z5089⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5291 u103 103),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1350,(R Z5990 u68 68),Z1350,Z1350⟩,⟨(R u113 Z2509 113),(R (R Z6855 u64 64) u68 68),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3506⟩,⟨⟨Z505,Z5434,Z505,Z505⟩,⟨(R u29 Z1567 29),(R Z6160 u71 71),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨Z2664,Z7748,Z2664,Z2664⟩,Z3883⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5588,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u104 Z1845 104),Z6412,(R u104 Z1845 104),(R u104 Z1845 104)⟩,Z2847,(R (R Z4502 u60 60) u124 124)⟩,⟨⟨(R u29 Z1044 29),(R (R Z5758 u60 60) u124 124),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2224,(R Z6600 u64 64),Z2224,Z2224⟩,Z3197,Z5127⟩⟩,⟨⟨⟨Z88,Z5323,Z88,Z88⟩,⟨(R Z1407 u92 92),(R (R Z6026 u64 64) u68 68),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u49 Z2525 49),(R (R Z7106 u64 64) u71 71),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3632⟩,⟨⟨Z550,(R Z5473 u103 103),Z550,Z550⟩,⟨(R (R Z1654 u88 88) u92 92),Z6218,(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨Z2734,Z7789,Z2734,Z2734⟩,Z4213⟩,⟨⟨Z934,(R Z5628 u103 103),Z934,Z934⟩,⟨(R u104 Z1951 104),(R Z6448 u64 64),(R u104 Z1951 104),(R u104 Z1951 104)⟩,(R u113 Z2921 113),Z4608⟩,⟨⟨(R Z1143 u88 88),(R (R Z5799 u60 60) u124 124),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R Z2263 u60 60),Z6662,(R Z2263 u60 60),(R Z2263 u60 60)⟩,Z3261,(R Z5165 u103 103)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z5349 u60 60) u124 124),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u93 Z1486 93),(R Z6068 u70 70),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2558 113),Z7534,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3758⟩,⟨⟨(R u12 Z574 12),Z5512,(R u12 Z574 12),(R u12 Z574 12)⟩,⟨Z1753,Z6268,Z1753,Z1753⟩,⟨Z2776,Z7846,Z2776,Z2776⟩,Z4312⟩,⟨⟨Z984,Z5652,Z984,Z984⟩,⟨(R u109 Z2116 109),(R Z6488 u88 88),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R Z2994 u124 124),Z4720⟩,⟨⟨(R Z1196 u88 88),(R Z5833 u103 103),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R (R u109 Z2328 109) u110 110),Z6696,(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,Z3319,Z5188⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5243,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 Z1281 93),(R (R Z5958 u68 68) u71 71),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u104 Z2478 104),(R (R Z6820 u68 68) u88 88),(R u104 Z2478 104),(R u104 Z2478 104)⟩,Z3462⟩,⟨⟨Z459,(R (R Z5412 u60 60) u124 124),Z459,Z459⟩,⟨(R u93 Z1530 93),(R (R Z6124 u71 71) u88 88),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2616 113),(R Z7667 u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3842⟩,⟨⟨(R u80 Z807 80),(R (R Z5556 u60 60) u124 124),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R Z1817 u103 103),Z6380,(R Z1817 u103 103),(R Z1817 u103 103)⟩,Z2822,Z4388⟩,⟨⟨(R u28 Z1006 28),(R Z5728 u103 103),(R u28 Z1006 28),(R u28 Z1006 28)⟩,⟨(R Z2187 u110 110),Z6576,(R Z2187 u110 110),(R Z2187 u110 110)⟩,(R Z3047 u124 124),Z5096⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5306,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1356 u92 92),(R Z6002 u68 68),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u113 Z2513 113),(R Z6869 u68 68),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3545⟩,⟨⟨(R Z509 u76 76),Z5441,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u93 Z1581 93),Z6182,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2675 u124 124),(R Z7758 u64 64),(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z4126⟩,⟨⟨Z906,(R (R Z5595 u60 60) u124 124),Z906,Z906⟩,⟨(R u104 Z1850 104),Z6424,(R u104 Z1850 104),(R u104 Z1850 104)⟩,Z2867,Z4528⟩,⟨⟨(R u93 Z1082 93),Z5777,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2235,Z6636,Z2235,Z2235⟩,(R Z3208 u110 110),Z5138⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5329,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1411 u92 92),(R Z6034 u70 70),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u49 Z2530 49),(R (R Z7157 u64 64) u71 71),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3639⟩,⟨⟨Z556,(R (R Z5478 u60 60) u124 124),Z556,Z556⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6228,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2750,Z7819,Z2750,Z2750⟩,Z4254⟩,⟨⟨Z960,Z5634,Z960,Z960⟩,⟨(R (R Z1975 u70 70) u110 110),(R Z6460 u88 88),(R (R Z1975 u70 70) u110 110),(R (R Z1975 u70 70) u110 110)⟩,Z2942,(R Z4628 u103 103)⟩,⟨⟨(R (R Z1147 u70 70) u88 88),Z5813,(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨(R Z2290 u76 76),(R Z6670 u64 64),(R Z2290 u76 76),(R Z2290 u76 76)⟩,Z3294,(R (R (R Z5169 u60 60) u103 103) u124 124)⟩⟩,⟨⟨⟨(R Z268 u8 8),(R (R Z5370 u60 60) u124 124),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u93 Z1490 93),(R Z6080 u70 70),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2578 49),(R Z7571 u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3764⟩,⟨⟨(R u28 (R u12 Z581 12) 28),Z5522,(R u28 (R u12 Z581 12) 28),(R u28 (R u12 Z581 12) 28)⟩,⟨Z1759,Z6276,Z1759,Z1759⟩,Z2781,Z4316⟩,⟨⟨Z989,Z5668,Z989,Z989⟩,⟨Z2133,Z6536,Z2133,Z2133⟩,(R Z2998 u124 124),Z5058⟩,⟨⟨(R Z1200 u71 71),(R (R Z5844 u60 60) u124 124),(R Z1200 u71 71),(R Z1200 u71 71)⟩,⟨(R u46 (R u45 Z2333 45) 46),(R Z6706 u64 64),(R u46 (R u45 Z2333 45) 46),(R u46 (R u45 Z2333 45) 46)⟩,Z3335,Z5193⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5248,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u93 Z1293 93),(R Z5966 u68 68),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u49 Z2490 49),(R Z6839 u68 68),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3489⟩,⟨⟨(R u12 Z472 12),Z5418,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u93 Z1534 93),(R Z6142 u71 71),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨Z2647,(R (R Z7677 u64 64) u88 88),Z2647,Z2647⟩,Z3856⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z5567,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨Z1822,Z6390,Z1822,Z1822⟩,Z2835,(R (R Z4412 u60 60) u124 124)⟩,⟨⟨Z1019,Z5736,Z1019,Z1019⟩,⟨Z2209,Z6584,Z2209,Z2209⟩,Z3051,Z5100⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5313,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1360,(R Z6010 u68 68),Z1360,Z1360⟩,⟨(R u113 Z2517 113),(R Z6876 u68 68),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3575⟩,⟨⟨(R u12 Z513 12),Z5454,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u93 Z1592 93),Z6198,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R Z2679 u124 124),(R Z7765 u64 64),(R Z2679 u124 124),(R Z2679 u124 124)⟩,Z4156⟩,⟨⟨Z923,(R (R Z5605 u60 60) u124 124),Z923,Z923⟩,⟨Z1858,Z6432,Z1858,Z1858⟩,(R u104 Z2872 104),Z4564⟩,⟨⟨Z1107,(R (R Z5786 u60 60) u124 124),Z1107,Z1107⟩,⟨Z2241,Z6646,Z2241,Z2241⟩,(R (R (R Z3235 u47 47) u61 61) u64 64),Z5146⟩⟩,⟨⟨⟨(R u1 Z103 1),Z5333,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u28 (R u12 Z1421 12) 28),(R Z6046 u70 70),(R u28 (R u12 Z1421 12) 28),(R u28 (R u12 Z1421 12) 28)⟩,⟨(R u113 Z2550 113),(R Z7187 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3645⟩,⟨⟨(R Z560 u76 76),(R (R (R Z5485 u60 60) u103 103) u124 124),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1712,Z6242,Z1712,Z1712⟩,⟨Z2762,(R Z7826 u64 64),Z2762,Z2762⟩,Z4265⟩,⟨⟨Z969,(R (R Z5640 u60 60) u124 124),Z969,Z969⟩,⟨(R u104 (R u72 Z2071 72) 104),(R Z6472 u88 88),(R u104 (R u72 Z2071 72) 104),(R u104 (R u72 Z2071 72) 104)⟩,Z2978,Z4680⟩,⟨⟨Z1158,(R Z5818 u103 103),Z1158,Z1158⟩,⟨(R u109 Z2319 109),Z6678,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R Z3311 u124 124),Z5176⟩⟩,⟨⟨⟨Z317,Z5378,Z317,Z317⟩,⟨(R u93 Z1494 93),(R Z6088 u70 70),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2588 49),Z7614,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3793⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5532,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1763,(R Z6290 u64 64),Z1763,Z1763⟩,Z2785,Z4336⟩,⟨⟨Z993,(R (R Z5677 u60 60) u124 124),Z993,Z993⟩,⟨Z2152,Z6548,Z2152,Z2152⟩,Z3017,Z5071⟩,⟨⟨Z1210,(R (R Z5850 u60 60) u124 124),Z1210,Z1210⟩,⟨(R u46 (R u45 Z2338 45) 46),(R Z6748 u68 68),(R u46 (R u45 Z2338 45) 46),(R u46 (R u45 Z2338 45) 46)⟩,Z3353,Z5204⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5274 u60 60) u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u28 Z1322 28),(R Z5978 u68 68),(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨(R u49 Z2505 49),(R (R Z6847 u64 64) u68 68),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3498⟩,⟨⟨Z495,Z5425,Z495,Z495⟩,⟨(R u29 Z1556 29),(R Z6152 u71 71),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R Z2652 u60 60),Z7734,(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3875⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5578 u60 60) u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1832,(R Z6400 u64 64),Z1832,Z1832⟩,(R Z2839 u103 103),(R (R Z4458 u60 60) u124 124)⟩,⟨⟨(R (R Z1039 u68 68) u92 92),(R (R Z5747 u60 60) u124 124),(R (R Z1039 u68 68) u92 92),(R (R Z1039 u68 68) u92 92)⟩,⟨Z2219,Z6592,Z2219,Z2219⟩,(R u109 (R u93 Z3151 93) 109),Z5111⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5318,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1380,(R Z6018 u68 68),Z1380,Z1380⟩,⟨(R u113 Z2521 113),(R Z7029 u70 70),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3615⟩,⟨⟨(R u12 Z522 12),Z5460,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨Z1604,Z6210,Z1604,Z1604⟩,⟨(R u113 Z2713 113),Z7782,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z4184⟩,⟨⟨Z929,Z5616,Z929,Z929⟩,⟨(R u109 Z1906 109),Z6440,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u104 Z2880 104),(R (R Z4580 u60 60) u124 124)⟩,⟨⟨Z1117,(R (R (R Z5793 u60 60) u103 103) u124 124),Z1117,Z1117⟩,⟨(R u12 Z2251 12),Z6654,(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3254,Z5161⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5338,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u29 Z1470 29),(R (R Z6054 u70 70) u88 88),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u113 Z2554 113),(R Z7382 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3688⟩,⟨⟨(R u12 Z567 12),Z5505,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1735,Z6254,Z1735,Z1735⟩,⟨Z2770,(R Z7836 u64 64),Z2770,Z2770⟩,Z4300⟩,⟨⟨Z979,(R (R Z5647 u60 60) u124 124),Z979,Z979⟩,⟨(R u104 (R u72 Z2076 72) 104),(R Z6480 u88 88),(R u104 (R u72 Z2076 72) 104),(R u104 (R u72 Z2076 72) 104)⟩,Z2990,(R (R Z4709 u60 60) u124 124)⟩,⟨⟨Z1172,(R (R (R Z5825 u60 60) u103 103) u124 124),Z1172,Z1172⟩,⟨(R u109 Z2323 109),(R Z6688 u64 64),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R Z3315 u124 124),Z5183⟩⟩,⟨⟨⟨(R u1 Z408 1),(R (R Z5387 u60 60) u124 124),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1498 93),(R Z6096 u70 70),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2602 113),(R Z7629 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3799⟩,⟨⟨(R (R Z722 u70 70) u110 110),Z5541,(R (R Z722 u70 70) u110 110),(R (R Z722 u70 70) u110 110)⟩,⟨Z1788,(R Z6356 u88 88),Z1788,Z1788⟩,Z2796,Z4348⟩,⟨⟨(R u28 Z997 28),(R (R Z5695 u60 60) u124 124),(R u28 Z997 28),(R u28 Z997 28)⟩,⟨Z2172,Z6556,Z2172,Z2172⟩,Z3037,Z5078⟩,⟨⟨Z1219,(R (R Z5863 u60 60) u124 124),Z1219,Z1219⟩,⟨(R u109 Z2420 109),(R Z6772 u68 68),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3373,Z5211⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z5227 u103 103),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1227 u8 8),(R (R Z5872 u60 60) u124 124),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R (R (R (R Z2460 u16 16) u40 40) u47 47) u64 64),(R (R Z6806 u68 68) u88 88),(R (R (R (R Z2460 u16 16) u40 40) u47 47) u64 64),(R (R (R (R Z2460 u16 16) u40 40) u47 47) u64 64)⟩,Z3388⟩,⟨⟨(R u65 Z446 65),Z5401,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1508 29),(R Z6118 u71 71),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2613 113),(R Z7653 u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3823⟩,⟨⟨(R u80 Z760 80),Z5546,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R Z1813 u103 103),Z6374,(R Z1813 u103 103),(R Z1813 u103 103)⟩,Z2817,Z4382⟩,⟨⟨Z1002,(R (R Z5714 u60 60) u124 124),Z1002,Z1002⟩,⟨(R Z2183 u110 110),(R Z6566 u64 64),(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3044,Z5091⟩⟩,⟨⟨⟨Z35,(R (R Z5295 u60 60) u124 124),Z35,Z35⟩,⟨Z1353,(R Z5992 u68 68),Z1353,Z1353⟩,⟨(R u113 Z2510 113),(R Z6863 u68 68),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3528⟩,⟨⟨(R Z506 u76 76),Z5436,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u29 Z1568 29),(R (R Z6168 u64 64) u71 71),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2667,Z7749,Z2667,Z2667⟩,Z3885⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5590 u103 103),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1846,Z6414,Z1846,Z1846⟩,Z2853,(R (R Z4504 u60 60) u124 124)⟩,⟨⟨(R u93 Z1070 93),Z5768,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2225,Z6630,Z2225,Z2225⟩,(R Z3205 u110 110),Z5133⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5325,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1408 u92 92),(R (R Z6028 u64 64) u68 68),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u49 Z2526 49),(R (R Z7111 u71 71) u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3633⟩,⟨⟨Z551,Z5474,Z551,Z551⟩,⟨Z1659,Z6220,Z1659,Z1659⟩,⟨Z2742,(R Z7790 u64 64),Z2742,Z2742⟩,Z4232⟩,⟨⟨Z936,(R (R (R Z5629 u60 60) u103 103) u124 124),Z936,Z936⟩,⟨(R u104 Z1953 104),(R Z6454 u88 88),(R u104 Z1953 104),(R u104 Z1953 104)⟩,(R u113 Z2927 113),(R (R Z4612 u60 60) u124 124)⟩,⟨⟨(R (R Z1144 u70 70) u88 88),(R (R Z5808 u60 60) u124 124),(R (R Z1144 u70 70) u88 88),(R (R Z1144 u70 70) u88 88)⟩,⟨Z2269,Z6664,Z2269,Z2269⟩,Z3263,(R Z5166 u103 103)⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u71 71),Z5353,(R (R Z244 u70 70) u71 71),(R (R Z244 u70 70) u71 71)⟩,⟨(R u93 Z1487 93),(R Z6074 u70 70),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2575,(R Z7551 u64 64),Z2575,Z2575⟩,Z3761⟩,⟨⟨(R u28 (R u12 Z575 12) 28),Z5514,(R u28 (R u12 Z575 12) 28),(R u28 (R u12 Z575 12) 28)⟩,⟨Z1755,Z6270,Z1755,Z1755⟩,⟨Z2777,(R Z7848 u64 64),Z2777,Z2777⟩,Z4313⟩,⟨⟨Z985,(R Z5655 u103 103),Z985,Z985⟩,⟨(R u109 Z2121 109),(R (R Z6490 u64 64) u88 88),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R Z2995 u124 124),(R (R Z4722 u60 60) u124 124)⟩,⟨⟨(R (R Z1197 u71 71) u88 88),(R (R (R Z5835 u60 60) u103 103) u124 124),(R (R Z1197 u71 71) u88 88),(R (R Z1197 u71 71) u88 88)⟩,⟨(R u46 (R u45 Z2330 45) 46),(R Z6698 u64 64),(R u46 (R u45 Z2330 45) 46),(R u46 (R u45 Z2330 45) 46)⟩,Z3320,(R (R Z5190 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5244 u60 60) u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u93 Z1286 93),(R (R Z5960 u68 68) u71 71),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u104 (R u80 Z2479 80) 104),(R (R Z6822 u68 68) u88 88),(R u104 (R u80 Z2479 80) 104),(R u104 (R u80 Z2479 80) 104)⟩,Z3464⟩,⟨⟨(R u12 Z460 12),Z5413,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u93 Z1531 93),(R Z6130 u71 71),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2617 113),(R Z7668 u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3843⟩,⟨⟨(R u80 (R u72 Z811 72) 80),(R Z5560 u103 103),(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨Z1818,Z6382,Z1818,Z1818⟩,Z2828,(R Z4392 u103 103)⟩,⟨⟨(R u28 Z1007 28),(R (R (R Z5729 u60 60) u103 103) u124 124),(R u28 Z1007 28),(R u28 Z1007 28)⟩,⟨Z2189,Z6578,Z2189,Z2189⟩,(R Z3048 u124 124),Z5097⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5307 u60 60) u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1357 u92 92),(R Z6004 u68 68),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u113 Z2514 113),(R Z6870 u68 68),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3546⟩,⟨⟨Z510,Z5442,Z510,Z510⟩,⟨(R u93 Z1583 93),(R Z6186 u88 88),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R Z2676 u124 124),Z7760,(R Z2676 u124 124),(R Z2676 u124 124)⟩,Z4136⟩,⟨⟨Z907,Z5596,Z907,Z907⟩,⟨Z1852,Z6426,Z1852,Z1852⟩,Z2868,(R (R Z4542 u60 60) u124 124)⟩,⟨⟨(R u93 Z1083 93),(R (R Z5780 u60 60) u124 124),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2236,Z6638,Z2236,Z2236⟩,(R Z3209 u110 110),(R Z5140 u103 103)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5330,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1412,(R Z6036 u70 70),Z1412,Z1412⟩,⟨(R u49 Z2531 49),(R Z7165 u71 71),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3641⟩,⟨⟨Z557,Z5480,Z557,Z557⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6232 u64 64),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2754,(R Z7822 u64 64),Z2754,Z2754⟩,Z4255⟩,⟨⟨Z962,(R (R Z5635 u60 60) u124 124),Z962,Z962⟩,⟨Z1996,(R Z6466 u88 88),Z1996,Z1996⟩,Z2946,(R (R (R Z4640 u60 60) u103 103) u124 124)⟩,⟨⟨Z1148,(R (R Z5814 u60 60) u124 124),Z1148,Z1148⟩,⟨(R (R Z2291 u76 76) u124 124),(R Z6672 u64 64),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,Z3299,(R Z5170 u103 103)⟩⟩,⟨⟨⟨(R Z269 u8 8),Z5375,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R u93 Z1491 93),(R Z6082 u70 70),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u49 Z2579 49),(R Z7572 u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3765⟩,⟨⟨(R u28 (R u12 Z585 12) 28),Z5528,(R u28 (R u12 Z585 12) 28),(R u28 (R u12 Z585 12) 28)⟩,⟨Z1760,Z6278,Z1760,Z1760⟩,Z2782,Z4319⟩,⟨⟨Z990,(R (R Z5669 u60 60) u124 124),Z990,Z990⟩,⟨Z2136,Z6542,Z2136,Z2136⟩,Z2999,Z5066⟩,⟨⟨Z1203,Z5846,Z1203,Z1203⟩,⟨(R u46 (R u45 Z2334 45) 46),(R Z6708 u64 64),(R u46 (R u45 Z2334 45) 46),(R u46 (R u45 Z2334 45) 46)⟩,Z3339,Z5196⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5255 u60 60) u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1304,(R Z5968 u68 68),Z1304,Z1304⟩,⟨(R u49 Z2494 49),(R Z6841 u68 68),(R u49 Z2494 49),(R u49 Z2494 49)⟩,Z3491⟩,⟨⟨Z478,Z5419,Z478,Z478⟩,⟨(R u93 Z1535 93),(R Z6146 u71 71),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R Z2649 u60 60),(R Z7680 u88 88),(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3861⟩,⟨⟨(R u80 (R u72 Z818 72) 80),(R (R Z5569 u60 60) u124 124),(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨Z1826,Z6392,Z1826,Z1826⟩,(R Z2836 u103 103),Z4416⟩,⟨⟨(R (R (R Z1036 u68 68) u88 88) u92 92),Z5739,(R (R (R Z1036 u68 68) u88 88) u92 92),(R (R (R Z1036 u68 68) u88 88) u92 92)⟩,⟨(R (R Z2212 u41 41) u47 47),Z6586,(R (R Z2212 u41 41) u47 47),(R (R Z2212 u41 41) u47 47)⟩,(R u109 (R u93 Z3141 93) 109),Z5105⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5314,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u28 Z1368 28),(R Z6012 u68 68),(R u28 Z1368 28),(R u28 Z1368 28)⟩,⟨(R u113 Z2518 113),(R (R Z6877 u64 64) u68 68),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3593⟩,⟨⟨(R u12 Z515 12),Z5455,(R u12 Z515 12),(R u12 Z515 12)⟩,⟨(R u93 Z1593 93),Z6200,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R Z2680 u124 124),Z7776,(R Z2680 u124 124),(R Z2680 u124 124)⟩,Z4176⟩,⟨⟨Z924,(R Z5609 u103 103),Z924,Z924⟩,⟨(R u104 Z1861 104),Z6434,(R u104 Z1861 104),(R u104 Z1861 104)⟩,(R u104 Z2874 104),Z4568⟩,⟨⟨Z1108,(R (R Z5787 u60 60) u124 124),Z1108,Z1108⟩,⟨Z2242,Z6648,Z2242,Z2242⟩,Z3242,Z5150⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5335,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u28 (R u12 Z1425 12) 28),(R Z6048 u70 70),(R u28 (R u12 Z1425 12) 28),(R u28 (R u12 Z1425 12) 28)⟩,⟨(R u113 Z2551 113),(R Z7277 u64 64),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3649⟩,⟨⟨(R Z561 u76 76),(R Z5486 u103 103),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1723,Z6244,Z1723,Z1723⟩,⟨Z2764,(R Z7829 u64 64),Z2764,Z2764⟩,Z4273⟩,⟨⟨Z970,(R (R Z5644 u60 60) u124 124),Z970,Z970⟩,⟨(R u104 (R u72 Z2072 72) 104),(R Z6474 u88 88),(R u104 (R u72 Z2072 72) 104),(R u104 (R u72 Z2072 72) 104)⟩,Z2979,(R (R Z4684 u60 60) u124 124)⟩,⟨⟨Z1160,(R (R (R Z5820 u60 60) u103 103) u124 124),Z1160,Z1160⟩,⟨(R u109 Z2320 109),Z6680,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R Z3312 u124 124),Z5177⟩⟩,⟨⟨⟨Z320,(R (R Z5379 u60 60) u124 124),Z320,Z320⟩,⟨(R u93 Z1495 93),(R Z6090 u70 70),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2589 49),Z7615,(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3794⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5534 u103 103),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1765,(R Z6292 u64 64),Z1765,Z1765⟩,Z2786,(R Z4338 u103 103)⟩,⟨⟨(R u28 Z994 28),(R Z5680 u103 103),(R u28 Z994 28),(R u28 Z994 28)⟩,⟨Z2156,Z6550,Z2156,Z2156⟩,Z3018,Z5073⟩,⟨⟨Z1212,(R (R Z5851 u60 60) u124 124),Z1212,Z1212⟩,⟨(R u46 (R u45 Z2339 45) 46),(R Z6755 u68 68),(R u46 (R u45 Z2339 45) 46),(R u46 (R u45 Z2339 45) 46)⟩,Z3357,(R (R Z5205 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5280,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u28 Z1323 28),(R Z5980 u68 68),(R u28 Z1323 28),(R u28 Z1323 28)⟩,⟨(R u113 Z2506 113),(R Z6849 u68 68),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3500⟩,⟨⟨Z502,Z5427,Z502,Z502⟩,⟨(R u29 Z1557 29),(R Z6154 u71 71),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R Z2653 u60 60),Z7735,(R Z2653 u60 60),(R Z2653 u60 60)⟩,Z3880⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5580,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1833,(R Z6402 u88 88),Z1833,Z1833⟩,Z2840,(R (R Z4460 u60 60) u124 124)⟩,⟨⟨(R (R (R Z1040 u68 68) u88 88) u92 92),Z5748,(R (R (R Z1040 u68 68) u88 88) u92 92),(R (R (R Z1040 u68 68) u88 88) u92 92)⟩,⟨Z2220,Z6594,Z2220,Z2220⟩,Z3158,(R (R Z5112 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5319 u103 103),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1386,(R Z6020 u68 68),Z1386,Z1386⟩,⟨Z2522,(R (R Z7030 u64 64) u70 70),Z2522,Z2522⟩,Z3617⟩,⟨⟨Z524,(R (R Z5461 u60 60) u124 124),Z524,Z524⟩,⟨Z1606,Z6212,Z1606,Z1606⟩,⟨(R u113 Z2714 113),Z7783,(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z4188⟩,⟨⟨Z931,(R (R Z5622 u60 60) u124 124),Z931,Z931⟩,⟨(R Z1920 u103 103),Z6442,(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R u104 Z2883 104),Z4584⟩,⟨⟨Z1128,(R Z5794 u103 103),Z1128,Z1128⟩,⟨(R u12 Z2255 12),Z6656,(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3258,(R (R Z5162 u60 60) u124 124)⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u71 71),Z5339,(R (R Z139 u68 68) u71 71),(R (R Z139 u68 68) u71 71)⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R Z6056 u70 70) u88 88),(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u113 Z2555 113),Z7390,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3722⟩,⟨⟨(R u28 (R u12 Z568 12) 28),(R (R Z5506 u60 60) u124 124),(R u28 (R u12 Z568 12) 28),(R u28 (R u12 Z568 12) 28)⟩,⟨Z1736,Z6256,Z1736,Z1736⟩,⟨Z2773,(R Z7839 u64 64),Z2773,Z2773⟩,(R (R Z4301 u60 60) u124 124)⟩,⟨⟨Z980,Z5648,Z980,Z980⟩,⟨(R u104 (R Z2077 u103 103) 104),(R Z6482 u88 88),(R u104 (R Z2077 u103 103) 104),(R u104 (R Z2077 u103 103) 104)⟩,Z2991,(R (R Z4712 u60 60) u124 124)⟩,⟨⟨Z1187,(R (R (R Z5829 u60 60) u103 103) u124 124),Z1187,Z1187⟩,⟨(R u109 Z2324 109),Z6690,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R Z3316 u124 124),(R (R Z5184 u60 60) u124 124)⟩⟩,⟨⟨⟨(R (R Z429 u13 13) u41 41),Z5388,(R (R Z429 u13 13) u41 41),(R (R Z429 u13 13) u41 41)⟩,⟨(R u93 Z1499 93),(R (R Z6100 u64 64) u70 70),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u113 Z2603 113),(R Z7643 u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3800⟩,⟨⟨Z724,Z5542,Z724,Z724⟩,⟨Z1789,Z6362,Z1789,Z1789⟩,Z2797,Z4356⟩,⟨⟨(R u28 Z998 28),Z5697,(R u28 Z998 28),(R u28 Z998 28)⟩,⟨Z2176,Z6558,Z2176,Z2176⟩,Z3038,Z5081⟩,⟨⟨(R Z1222 u8 8),(R (R Z5866 u60 60) u124 124),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u109 Z2421 109),(R (R Z6778 u64 64) u68 68),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3375,Z5213⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24015 ok24015)
